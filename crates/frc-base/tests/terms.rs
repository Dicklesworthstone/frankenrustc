//! The interner against a plain map, with one worker and with many.

use frc_base::{Base, Flags, Head, Interner, Layer, Term, Terms};
use std::collections::{HashMap, HashSet};
use std::sync::{Arc, Barrier};
use std::thread;

/// SplitMix64, so that a failure can be repeated from its seed.
struct Random(u64);

impl Random {
    fn below(&mut self, limit: usize) -> usize {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        ((z ^ (z >> 31)) % limit as u64) as usize
    }
}

const PARAM: u8 = 0;
const REGION: u8 = 1;
const INFER: u8 = 2;
const PLAIN: u8 = 3;
const BINDER: u8 = 9;

fn head(kind: u8, data: u32) -> Head {
    let (own, depth) = match kind {
        PARAM => (Flags::PARAM, 0),
        REGION => (Flags::REGION, data as u8),
        INFER => (Flags::INFER, 0),
        BINDER => (Flags::BINDS.with(Flags::SIZED), 0),
        _ => (Flags::NONE, 0),
    };
    Head { kind, data, own, depth }
}

/// A term, with its arguments as numbers of earlier ones.
struct Plan {
    head: Head,
    args: Vec<usize>,
    /// The number of the first equal term, found by a map.
    first: usize,
    spreading: Flags,
    depth: u8,
}

/// Terms of all shapes, many of them equal.
fn plans(random: &mut Random, count: usize, infer: bool) -> Vec<Plan> {
    let mut plans: Vec<Plan> = Vec::new();
    let mut known = HashMap::new();
    for n in 0..count {
        let kind = [PARAM, REGION, if infer { INFER } else { PLAIN }, PLAIN, 4, 5, 6, 7, 8, BINDER][random.below(10)];
        let args: Vec<usize> = match kind {
            _ if n == 0 => vec![],
            PARAM | REGION | INFER | PLAIN => vec![],
            BINDER => vec![random.below(n)],
            _ => {
                let len = [1, 2, 2, 3, 4, 5, 17][random.below(7)];
                // Mostly old ones, so that equal terms come up again and again.
                let mut one = || {
                    let limit = [n, n.min(20)][random.below(2)];
                    random.below(limit)
                };
                (0..len).map(|_| one()).collect()
            }
        };
        let kind = if args.is_empty() && kind > PLAIN { PLAIN } else { kind };
        let head = head(kind, random.below(4) as u32);
        let key = (kind, head.data, args.iter().map(|&arg| plans[arg].first).collect::<Vec<_>>());
        let all = [Flags::PARAM, Flags::REGION, Flags::INFER].into_iter();
        let has = |flag| head.own.has_any(flag) || args.iter().any(|&arg| plans[arg].spreading.has_any(flag));
        let spreading = all.filter(|&flag| has(flag)).fold(Flags::NONE, Flags::with);
        let inner = args.iter().map(|&arg| plans[arg].depth).max().unwrap_or(head.depth);
        let depth = if kind == BINDER { inner.saturating_sub(1) } else { inner };
        let first = *known.entry(key).or_insert(n);
        plans.push(Plan { head, args, first, spreading, depth });
    }
    plans
}

fn intern(interner: &mut Interner<'_>, plan: &Plan, done: &[Term]) -> Term {
    let args: Vec<Term> = plan.args.iter().map(|&arg| done[arg]).collect();
    interner.intern(plan.head, &args)
}

/// Interns all plans, each after its arguments and otherwise in an order that depends on `random`.
fn intern_all(interner: &mut Interner<'_>, plans: &[Plan], random: &mut Random) -> Vec<Term> {
    fn visit(interner: &mut Interner<'_>, plans: &[Plan], done: &mut [Option<Term>], n: usize) -> Term {
        if let Some(term) = done[n] {
            return term;
        }
        let args: Vec<Term> = plans[n].args.iter().map(|&arg| visit(interner, plans, done, arg)).collect();
        let term = interner.intern(plans[n].head, &args);
        done[n] = Some(term);
        term
    }
    let mut done = vec![None; plans.len()];
    for _ in 0..plans.len() / 2 {
        visit(interner, plans, &mut done, random.below(plans.len()));
    }
    (0..plans.len()).map(|n| visit(interner, plans, &mut done, n)).collect()
}

fn check(interner: &Interner<'_>, plans: &[Plan], terms: &[Term], context: &str) {
    let different: HashSet<Term> = terms.iter().copied().collect();
    let expected = plans.iter().enumerate().filter(|(n, plan)| plan.first == *n).count();
    assert_eq!(different.len(), expected, "{context}: different handles");
    for (n, plan) in plans.iter().enumerate() {
        assert_eq!(terms[n], terms[plan.first], "{context}: terms {n} and {} are equal", plan.first);
        let view = interner.view(terms[n]);
        assert_eq!((view.kind(), view.data(), view.len()), (plan.head.kind, plan.head.data, plan.args.len()));
        assert!(view.args().eq(plan.args.iter().map(|&arg| terms[arg])), "{context}: the arguments of term {n}");
        assert_eq!(view.arg(plan.args.len()), None);
        assert_eq!(view.flags(), plan.spreading.with(plan.head.own), "{context}: the flags of term {n}");
        assert_eq!(view.depth(), plan.depth, "{context}: the depth of term {n}");
        let in_body = terms[n].layer() == Layer::Body;
        assert_eq!(in_body, plan.spreading.has_any(Flags::INFER), "{context}: the layer of term {n}");
    }
}

#[test]
fn one_worker_agrees_with_a_map() {
    for seed in 0..40 {
        let mut random = Random(seed);
        let session = Terms::new(None);
        for size in [0, 1, 16, Interner::CACHE] {
            // The second one has variables of its own, and both take turns with one cache.
            let mut interner = Interner::with_cache(&session, size);
            let mut other = Interner::with_cache(&session, 0);
            for body in 0..3 {
                interner.next_body();
                other.next_body();
                let (plans, others) = (plans(&mut random, 600, true), plans(&mut random, 600, true));
                let (mut terms, mut other_terms) = (Vec::new(), Vec::new());
                for (plan, other_plan) in plans.iter().zip(&others) {
                    terms.push(intern(&mut interner, plan, &terms));
                    interner.trade_cache(&mut other);
                    other_terms.push(intern(&mut other, other_plan, &other_terms));
                    interner.trade_cache(&mut other);
                }
                let context = format!("seed {seed}, cache {size}, body {body}");
                check(&interner, &plans, &terms, &context);
                check(&other, &others, &other_terms, &context);
            }
        }
    }
}

/// All workers intern the same terms, each in its own order and starting at the same moment. The tables grow meanwhile.
#[test]
fn many_workers_get_the_same_handles() {
    const WORKERS: usize = 8;
    for seed in 0..10 {
        let plans = plans(&mut Random(seed), 20_000, false);
        let session = Terms::new(None);
        let start = Barrier::new(WORKERS);
        let all: Vec<Vec<Term>> = thread::scope(|scope| {
            let worker = |n: usize| {
                let (plans, session, start) = (&plans, &session, &start);
                scope.spawn(move || {
                    let mut interner = Interner::with_cache(session, [0, 64][n % 2]);
                    start.wait();
                    let terms = intern_all(&mut interner, plans, &mut Random(seed * 100 + n as u64));
                    check(&interner, plans, &terms, &format!("seed {seed}, worker {n}"));
                    terms
                })
            };
            let workers: Vec<_> = (0..WORKERS).map(worker).collect();
            workers.into_iter().map(|worker| worker.join().unwrap()).collect()
        });
        assert!(all.iter().all(|terms| *terms == all[0]), "seed {seed}: two workers disagree");
        let expected = plans.iter().enumerate().filter(|(n, plan)| plan.first == *n).count();
        assert_eq!(session.len(), expected, "seed {seed}");
    }
}

#[test]
fn terms_of_the_base_are_not_added_again() {
    let mut random = Random(1);
    let plans = plans(&mut random, 4000, false);
    let (first, _) = plans.split_at(2000);
    let (base, in_base) = Base::build(|terms| intern_all(&mut Interner::new(terms), first, &mut Random(2)));
    let base = Arc::new(base);
    let count = |plans: &[Plan]| plans.iter().enumerate().filter(|(n, plan)| plan.first == *n).count();
    assert_eq!(base.len(), count(first));
    // Two sessions on one base do not know each other.
    for seed in 3..5 {
        let session = Terms::new(Some(Arc::clone(&base)));
        let mut interner = Interner::with_cache(&session, 256);
        let terms = intern_all(&mut interner, &plans, &mut Random(seed));
        check(&interner, &plans, &terms, "on a base");
        assert_eq!(terms[..2000], in_base);
        assert!(plans.iter().zip(&terms).all(|(plan, term)| (term.layer() == Layer::Base) == (plan.first < 2000)));
        assert_eq!(session.len(), count(&plans) - base.len());
        let counts = interner.counts();
        assert_eq!(counts.added as usize, session.len());
        assert!(counts.base > 0 && counts.session > 0 && counts.cache > 0 && counts.body == 0, "{counts:?}");
    }
}

#[test]
fn long_lists_are_kept() {
    let session = Terms::new(None);
    let mut interner = Interner::new(&session);
    let leaves: Vec<Term> = (0..7000).map(|data| interner.intern(head(PLAIN, data), &[])).collect();
    let variable = interner.intern(head(INFER, 0), &[]);
    for len in [0, 1, 2, 3, 4, 5, 255, 1000, 2047, 2048, 2049, 7000] {
        let term = interner.intern(head(4, 1), &leaves[..len]);
        assert!(interner.view(term).args().eq(leaves[..len].iter().copied()), "{len} arguments");
        assert_eq!(interner.intern(head(4, 1), &leaves[..len]), term);
        let mut with_variable = leaves[..len].to_vec();
        with_variable.push(variable);
        let term = interner.intern(head(4, 1), &with_variable);
        assert_eq!(term.layer(), Layer::Body);
        assert!(interner.view(term).args().eq(with_variable), "{len} arguments and a variable");
    }
}

/// Generic parameters become arguments, and variables become what was found out about them.
#[test]
fn leaves_are_replaced() {
    let session = Terms::new(None);
    let mut interner = Interner::new(&session);
    let [t, u] = [0, 1].map(|data| interner.intern(head(PARAM, data), &[]));
    let [a, b] = [0, 1].map(|data| interner.intern(head(INFER, data), &[]));
    let [byte, text] = [0, 1].map(|data| interner.intern(head(PLAIN, data), &[]));
    // The same term with different leaves: one with a list, inside one with two arguments.
    let mut make = |x, y| {
        let inner = interner.intern(head(5, 0), &[x, byte, y, x]);
        interner.intern(head(6, 0), &[inner, y])
    };
    let (generic, open, ground, half) = (make(t, u), make(a, b), make(byte, text), make(byte, b));

    let before = interner.counts();
    let result = interner.replace(generic, Flags::PARAM, &mut |kind, n| {
        assert_eq!(kind, PARAM);
        Some([byte, text][n as usize])
    });
    assert_eq!(result, ground);
    let after = interner.counts();
    assert_eq!(after.cache + after.session - before.cache - before.session, 2, "one lookup for each term made again");

    assert_eq!(interner.replace(open, Flags::INFER, &mut |_, n| [Some(byte), None][n as usize]), half);
    assert_eq!(half.layer(), Layer::Body);
    let result = interner.replace(half, Flags::INFER, &mut |_, n| [None, Some(text)][n as usize]);
    assert_eq!(result, ground, "a term without variables belongs to all bodies");
    assert_eq!(result.layer(), Layer::Session);

    // Nothing to replace, so nothing is visited.
    let untouched = interner.replace(ground, Flags::PARAM.with(Flags::INFER), &mut |_, _| unreachable!());
    assert_eq!(untouched, ground);
}

/// A huge body leaves nothing behind that a later one could find.
#[test]
fn a_body_forgets_the_one_before() {
    let session = Terms::new(None);
    let mut interner = Interner::new(&session);
    for (body, count) in [10, 50_000, 10, 300, 0, 10].into_iter().enumerate() {
        interner.next_body();
        let variables: Vec<Term> = (0..count).map(|n| interner.intern(head(INFER, n), &[])).collect();
        let different: HashSet<Term> = variables.iter().copied().collect();
        assert_eq!(different.len(), count as usize, "body {body}");
        for (n, &variable) in variables.iter().enumerate() {
            assert_eq!(variable.index() as usize, n, "body {body}: a term of an earlier body was found");
            assert_eq!(interner.view(variable).data() as usize, n, "body {body}");
        }
    }
    assert!(session.is_empty());
}
