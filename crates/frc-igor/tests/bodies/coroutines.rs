//! Functions that can stop and go on later. While they wait, somebody may drop them, and what is dropped then depends on
//! where they stand.

#![feature(coroutines, coroutine_trait, stmt_expr_attributes, gen_blocks, yield_expr)]

use std::cell::Cell;
use std::future::Future;
use std::ops::Coroutine;
use std::pin::Pin;

pub struct Loud(pub u32);

impl Drop for Loud {
    fn drop(&mut self) {
        println!("{}", self.0);
    }
}

pub async fn number() -> u32 {
    7
}

pub async fn loud(n: u32) -> Loud {
    Loud(n)
}

pub async fn takes(loud: Loud, (left, _): (Loud, Loud), name: &str) -> usize {
    let sum = loud.0 + left.0 + number().await;
    name.len() + sum as usize
}

/// Something that has to be dropped is alive at each of these, and not always the same.
pub async fn waits_between_variables(first: u32) -> u32 {
    let one = loud(first).await;
    let two = loud(one.0 + number().await).await;
    drop(one);
    let three = Loud(number().await);
    two.0 + three.0
}

/// The value of the first operand waits in a temporary.
pub async fn waits_with_temporaries(text: &str) -> String {
    let all = [text.to_owned(), loud(1).await.0.to_string(), format!("{}{}", number().await, text)];
    all.concat() + &String::from("x")[..number().await as usize % 2]
}

pub async fn waits_in_loops(mut left: u32) -> Option<Loud> {
    let mut last = None;
    'outer: loop {
        let kept = loud(left).await;
        while left > 0 {
            left -= 1;
            let inner = Loud(left);
            if number().await == left {
                continue 'outer;
            }
            if inner.0 == 3 {
                break 'outer;
            }
            last = Some(inner);
        }
        if kept.0 == 0 {
            return last;
        }
    }
    last
}

pub async fn waits_in_matches(input: Result<Loud, String>) -> Result<u32, String> {
    let first = match input {
        Ok(ref loud) if loud.0 > number().await => loud.0,
        Ok(loud) => loud.0 + number().await,
        Err(text) if text.is_empty() => return Err(text),
        Err(text) => text.len() as u32 + number().await,
    };
    let Some(second) = first.checked_sub(number().await) else {
        let _late = loud(2).await;
        return Ok(number().await);
    };
    Ok(second)
}

async fn may_fail(n: u32) -> Result<Loud, String> {
    if n == 0 { Err("zero".into()) } else { Ok(loud(n).await) }
}

pub async fn gives_up(n: u32) -> Result<u32, String> {
    let _guard = Loud(n);
    let sum = may_fail(n).await?.0 + may_fail(n - 1).await?.0;
    Ok(sum)
}

/// The coroutine is a variable here, so dropping it may have to wait as well.
pub async fn drops_what_waits(is_wanted: bool) -> u32 {
    let later = loud(1);
    let boxed: Pin<Box<dyn Future<Output = u32>>> = Box::pin(number());
    if is_wanted {
        return later.await.0;
    }
    boxed.await
}

pub fn captures(name: String, cell: &Cell<u32>) -> impl Future<Output = usize> + '_ {
    let copied = name.len();
    async move {
        cell.set(number().await);
        name.len() + copied
    }
}

pub async fn borrows_what_is_around(mut names: Vec<String>) -> usize {
    let adds = async {
        names.push(number().await.to_string());
        names.len()
    };
    let len = adds.await;
    len + names.len()
}

pub async fn closures(prefix: String) -> usize {
    let measure = async |text: &str| {
        let whole = prefix.clone() + text;
        whole.len() + number().await as usize
    };
    let takes = async move |loud: Loud| loud.0 + number().await;
    measure("one").await + measure("two").await + takes(Loud(1)).await as usize
}

pub struct Service {
    log: Vec<Loud>,
}

impl Service {
    pub async fn call(&mut self, n: u32) -> &Loud {
        self.log.push(loud(n).await);
        let at = number().await as usize % self.log.len();
        &self.log[at]
    }
}

pub trait Handles {
    fn handle(&self, n: u32) -> impl Future<Output = u32> + Send;

    async fn twice(&self, n: u32) -> u32 {
        self.handle(n).await + self.handle(n + 1).await
    }
}

impl Handles for Loud {
    async fn handle(&self, n: u32) -> u32 {
        self.0 * n
    }
}

/// These say themselves where they stop, and they are given something each time.
pub fn yields() -> impl Coroutine<String, Yield = u32, Return = Loud> {
    #[coroutine]
    |first: String| {
        let _kept = Loud(first.len() as u32);
        let second = yield 1;
        let third: String = {
            let _inner = Loud(second.len() as u32);
            yield second.len() as u32
        };
        for n in 0..third.len() as u32 {
            if (yield n).is_empty() {
                return Loud(n);
            }
        }
        Loud(0)
    }
}

/// It keeps a borrow of its own variable while it waits.
pub fn yields_in_place() -> impl Coroutine<Yield = usize, Return = ()> {
    #[coroutine]
    static || {
        let text = String::from("text");
        let borrowed = &text;
        yield borrowed.len();
        yield borrowed.len() + 1;
    }
}

pub gen fn counts(until: u32) -> u32 {
    let _kept = Loud(until);
    for n in 0..until {
        yield n;
    }
}

/// Nothing after it is reached.
pub async fn never_ends() -> u32 {
    let _kept = Loud(1);
    std::future::pending::<std::convert::Infallible>().await;
}

pub async fn panics(loud: Loud) {
    let _second = Loud(number().await);
    if loud.0 == 0 {
        panic!("{}", number().await); // ubs:ignore[rust.ownership.panic-macro]
    }
}

/// `&[1, 2, 3]` lives as long as the program, also in a coroutine.
pub async fn borrows_constants() -> u32 {
    let all: &'static [u32] = &[1, 2, 3];
    let own = &[number().await];
    all[0] + own[0]
}
