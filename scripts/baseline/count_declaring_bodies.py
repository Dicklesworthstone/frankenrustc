#!/usr/bin/env python3
"""How many function bodies might declare something visible outside of them (spike K2, plan sections 9.5 and 26.3).

usage: FRC_SOURCES=<new folder> RUSTC_WRAPPER=<this file> cargo check --locked
       count_declaring_bodies.py [--jobs N] <that folder>

As wrapper it notes the source files of every crate and stores its source again after macro expansion.

A compiler that puts off function bodies has to know which of them can add an impl, an exported macro or a linker symbol to
the crate. The rule of plan section 9.5 decides that from the tokens of the body as written, and from what the macros it
calls can produce. This script applies the rule and then looks into the expanded source for what bodies really declare. A
body that declares something although the rule calls it clear is reported as missed. The two are matched by crate and
function name. A body that an item macro made is not in the written source. The rule applies to it after that expansion.

Macros are looked up by name: in the same crate, then in all others and the standard library. Where several match, one that
may declare is enough. Bodies are weighted by their number of tokens. Bodies for tests are left out, those for other
platforms are not. Functions inside functions belong to the outer one.
"""
import argparse
import collections
import hashlib
import json
import multiprocessing
import os
import re
import subprocess
import sys

COMMENT = r"/\*(?>[^*/]|\*(?!/)|/(?!\*)|/\*(?>[^*]|\*(?!/))*\*/)*\*/"
TOKEN = re.compile(rf"""
    \s+ | //[^\n]* | {COMMENT}
  | (?P<raw>[bc]?r(?P<hashes>\#*)"(?s:.*?)"(?P=hashes))
  | (?P<string>[bc]?"(?:[^"\\]|\\(?s:.))*")
  | (?P<char>b?'(?:[^'\\]|\\(?:u\{{[^}}]*\}}|x..|.))')
  | (?P<lifetime>'\w+)
  | (?P<word>(?:r\#)?[^\W\d]\w*)
  | (?P<number>\d\w*)
  | (?P<sign>.)
""", re.X | re.S)
OPEN, CLOSE = {"(": ")", "[": "]", "{": "}"}, set(")]}")
KEYWORDS = set("as async await box break const continue crate dyn else enum extern false fn for gen if impl in let loop macro "
               "match mod move mut pub ref return safe self Self static struct super trait true type union unsafe use where "
               "while yield".split())
# Words that can start or register something visible outside of a body.
DECLARING = set("impl macro_rules macro_export extern no_mangle export_name link_section used global_allocator panic_handler "
                "lang".split())
# Attributes the compiler knows by one word, though a procedural macro with that name may exist too.
KNOWN = {"test", "bench", "main", "derive", "inline", "must_use", "doc", "allow"}
BUILT_IN_DERIVES = {"Clone", "Copy", "Debug", "Default", "Eq", "Hash", "Ord", "PartialEq", "PartialOrd"}


def tokens(text):
    """The tokens of a file without their spacing. Literals keep only their kind."""
    out = []
    for m in TOKEN.finditer(text):
        kind = m.lastgroup
        if kind in ("word", "sign"):
            out.append(m[0])
        elif kind in ("raw", "string", "hashes"):
            out.append('""')
        elif kind == "char":
            out.append("''")
        elif kind == "number":
            out.append("0")
        elif kind == "lifetime":
            out.append("'a")
    return out


def pairs(t):
    """Where each opening bracket closes."""
    close, stack = {}, []
    for i, token in enumerate(t):
        if token in OPEN:
            stack.append(i)
        elif token in CLOSE:
            if not stack or OPEN[t[stack[-1]]] != token:
                raise ValueError(f"unpaired {token} at token {i}")
            close[stack.pop()] = i
    if stack:
        raise ValueError(f"unpaired {t[stack[-1]]} at token {stack[-1]}")
    return close


def word(token):
    return token[0].isalpha() or token[0] == "_"


def attribute_paths(attribute):
    """The paths of an attribute, also those it only sets under a condition."""
    if attribute[:2] == ["cfg_attr", "("]:
        depth, start, parts = 0, 2, []
        for i in range(2, len(attribute)):
            depth += (attribute[i] in OPEN) - (attribute[i] in CLOSE)
            if depth < 0 or depth == 0 and attribute[i] == ",":
                parts.append(attribute[start:i])
                start = i + 1
        return [path for part in parts[1:] for path in attribute_paths(part)]
    path = []
    for token in attribute:
        if word(token):
            path.append(token)
        elif token != ":":
            break
    return [path]


def for_tests(attribute):
    return attribute == ["test"] or attribute[:2] == ["cfg", "("] and "test" in attribute and "not" not in attribute


class Source:
    """Functions and macros of one file."""

    def __init__(self, text):
        self.functions, self.macros = [], []
        self.t = tokens(text)
        self.close = pairs(self.t)
        self.walk(0, len(self.t), [])

    def walk(self, i, end, outer):
        """Finds items. `outer` holds the attributes of what surrounds them."""
        t, close = self.t, self.close
        attributes = []
        while i < end:
            token = t[i]
            after = t[i + 1] if i + 1 < end else ""
            if token == "#" and after == "[":
                attributes.append(t[i + 2:close[i + 1]])
                i = close[i + 1] + 1
                continue
            if token == "macro_rules" and after == "!" and i + 3 < end and t[i + 3] in OPEN:
                self.macro_rules(t[i + 2], i + 3)
                i, attributes = close[i + 3] + 1, []
                continue
            if token == "macro" and after and word(after) and i + 2 < end and t[i + 2] in "({":
                last = i + 2 if t[i + 2] == "{" else close[i + 2] + 1
                if last in close:
                    self.macros.append((after, t[last + 1:close[last]]))
                    i, attributes = close[last] + 1, []
                    continue
            if token == "fn" and after and word(after):
                body, depth = i + 2, 0
                # Between angle brackets, braces hold a constant.
                while body < end and t[body] != ";" and (t[body] != "{" or depth):
                    depth += (t[body] == "<") - (t[body] == ">" and t[body - 1] != "-")
                    body = close[body] + 1 if t[body] in OPEN else body + 1
                if body < end and t[body] == "{":
                    if not any(map(for_tests, attributes)):
                        self.functions.append((after, t[i:body], t[body + 1:close[body]], outer + attributes))
                    body = close[body]
                i, attributes = body + 1, []
                continue
            if token in OPEN:
                if not any(map(for_tests, attributes)):
                    self.walk(i + 1, close[i], outer + attributes)
                i = close[i]
                if token == "{":
                    attributes = []
            elif token == ";":
                attributes = []
            i += 1

    def macro_rules(self, name, group):
        """Notes the right side of every arm."""
        i, end = group + 1, self.close[group]
        right = []
        while i < end:
            if self.t[i] in OPEN:
                if self.t[i - 1] == ">" and self.t[i - 2] == "=":
                    right += self.t[i + 1:self.close[i]] + [";"]
                i = self.close[i]
            i += 1
        self.macros.append((name, right))


def calls(t):
    """The macros called in a token list: the name, and whether a path to another crate or module stands before it. Nothing
    stands for a name that the caller of a macro chooses."""
    for i in range(1, len(t) - 1):
        if t[i] == "!" and t[i + 1] in OPEN and word(t[i - 1]) and t[i - 1] not in KEYWORDS and t[i - 1] != "macro_rules":
            path = i > 3 and t[i - 2] == ":" and t[i - 4] not in ("std", "core", "alloc", "crate")
            yield None if i > 1 and t[i - 2] == "$" else (t[i - 1].removeprefix("r#"), path)
        elif t[i - 1] == "#" and t[i] == "[":
            attribute = t[i + 1:closing(t, i)]
            for path in attribute_paths(attribute):
                if path == ["derive"]:
                    # Built-in derives add only impls for the type they stand at. Others may add anything.
                    if set(filter(word, attribute[attribute.index("derive") + 1:])) - BUILT_IN_DERIVES:
                        yield "#[derive]", True
                elif path and (len(path) > 1 or path[0] not in KNOWN):
                    yield f"#[{path[-1]}]", True


def closing(t, i):
    depth = 0
    for at in range(i, len(t)):
        depth += (t[at] in OPEN) - (t[at] in CLOSE)
        if not depth:
            return at
    return len(t)


def declaring_words(t):
    """`used` and `lang` are also common names, so they count only as attributes."""
    return {token for i, token in enumerate(t) if token in DECLARING and (token not in ("used", "lang") or t[i - 2:i] == ["#", "["])}


def declares(t):
    """What the tokens of an expanded body declare: nothing, only impls for its "own" types and traits, or something visible
    "outside". Nobody outside can name a type of the body, so nobody can ask for such an impl."""
    own = {t[i + 1] for i in range(len(t) - 1) if t[i] in ("struct", "enum", "union", "trait")}
    found = None
    for i, token in enumerate(t):
        if token in ("macro_export", "no_mangle", "export_name") or token == "extern" and t[i + 1:i + 3] == ['""', "{"]:
            return "outside"
        # In the position of a type, `impl` declares nothing.
        if token == "impl" and (i == 0 or t[i - 1] in ("{", "}", ";", "]", "unsafe", "const")):
            if not own & set(impl_of(t, i + 1)):
                return "outside"
            found = "own"
    return found


def impl_of(t, i):
    """The names of the trait and the type of an impl, without paths and arguments."""
    names, depth = [""], 0
    while i < len(t) and t[i] not in ("{", "where"):
        if t[i] == ">" and t[i - 1] != "-":
            depth -= 1
        elif t[i] == "<":
            depth += 1
        elif not depth and t[i] == "for":
            names.append("")
        elif not depth and word(t[i]):
            names[-1] = t[i]
        i += 1
    return names


def normal(t):
    """The tokens with names replaced by their order of appearance."""
    names = {}
    return [token if not word(token) or token in KEYWORDS else f"${names.setdefault(token, len(names))}" for token in t]


def digest(t):
    return hashlib.blake2b(" ".join(t).encode(), digest_size=12).digest()


def read(path):
    with open(path, encoding="utf-8", errors="replace") as f:
        return Source(f.read())


def crate(record):
    """One crate: name, functions as written, macros, functions after expansion, and files that could not be read."""
    written, macros, unread = [], [], []
    for path in record["files"]:
        try:
            source = read(path)
        except (ValueError, OSError) as why:
            unread.append(f"{path}: {why}")
            continue
        macros += source.macros
        written += [(name, len(signature) + len(body), declaring_words(body), set(calls(body)),
                     {path[-1] for a in attributes for path in attribute_paths(a) if path and (len(path) > 1 or path[0] not in KNOWN)},
                     {path[0] for a in attributes for path in attribute_paths(a) if path}, path)
                    for name, signature, body, attributes in source.functions]
    macros = [(name, bool(declaring_words(right)), set(calls(right)), {b for a, b in zip(right, right[1:]) if a == "fn"})
              for name, right in macros]
    expanded = []
    if record.get("expanded"):
        try:
            expanded = [(name, len(signature) + len(body), declares(body), digest(signature + body), digest(normal(signature + body)))
                        for name, signature, body, _ in read(record["expanded"]).functions]
        except ValueError as why:
            unread.append(f"{record['expanded']}: {why}")
    return record["crate"], written, macros, expanded, unread


class Macros:
    """Which macros can produce a declaration: the least fixed point over their calls."""

    def __init__(self, crates):
        self.of = collections.defaultdict(dict)
        self.anywhere = collections.defaultdict(list)
        self.procedural, self.declaring = set(), set()
        self.attributes = {name for _, written, _, _, _ in crates for name, *_, first, _ in written if "proc_macro_attribute" in first}
        # Names of functions that macros make.
        self.made = set()
        called = {}
        for number, (_, written, macros, _, _) in enumerate(crates):
            for name, direct, names, made in macros:
                self.made |= made
                key = (number, name)
                if key not in called:
                    called[key] = set()
                    self.of[number][name] = key
                    self.anywhere[name].append(key)
                called[key] |= names
                if direct:
                    self.declaring.add(key)
            self.procedural |= {name for name, *_, first, _ in written if "proc_macro" in first}
        changed = True
        while changed:
            changed = False
            for key, names in called.items():
                if key not in self.declaring and any(self.verdict(key[0], name) for name in names):
                    self.declaring.add(key)
                    changed = True

    def verdict(self, crate, call):
        """Nothing if the macro can declare nothing, else why it may."""
        if call is None:
            return "name chosen by the caller"
        name, path = call
        if name == "include":
            return "included file"
        if name.startswith("#"):
            return "procedural macro" if name == "#[derive]" or name[2:-1] in self.attributes else None
        for near in (crate,) if path else (crate, 0):
            if name in self.of[near]:
                return "macro" if self.of[near][name] in self.declaring else None
        if name in self.procedural:
            return "procedural macro"
        if name not in self.anywhere:
            return "unknown macro"
        return "macro" if any(key in self.declaring for key in self.anywhere[name]) else None


def standard_library():
    sysroot = subprocess.run(["rustc", "--print", "sysroot"], capture_output=True, text=True, check=True).stdout.strip()
    root = os.path.join(sysroot, "lib/rustlib/src/rust/library")
    found = [os.path.join(at, name) for part in ("core", "alloc", "std") for at, _, names in os.walk(os.path.join(root, part, "src"))
             for name in names if name.endswith(".rs") and "tests" not in at]
    if not found:
        sys.exit(f"no source of the standard library in {root}. rustup component add rust-src")
    return {"crate": "the standard library", "files": sorted(found)}


class Count:
    """Applies the rule. The first crate is the standard library, whose own bodies do not count."""

    def __init__(self, crates):
        macros = Macros(crates)
        self.bodies = self.size = 0
        self.why, self.why_size = collections.Counter(), collections.Counter()
        self.names, self.missed, self.made_by_macros = collections.Counter(), [], []
        self.after = self.after_size = self.repeats = self.repeats_size = 0
        self.longest = (0, "")
        self.declare, self.declare_size = collections.Counter(), collections.Counter()
        seen, files, built = set(), set(), collections.defaultdict(set)
        for number, (crate_name, written, _, expanded, _) in enumerate(crates):
            if not number:
                continue
            clear, others = set(), set()
            # Cargo builds some crates twice, for the host and for the target. What was there before does not count again.
            before, earlier = set(files), set(built[crate_name])
            for name, size, words, called, attributes, _, path in written:
                again = path in before
                files.add(path)
                self.bodies += not again
                self.size += size * (not again)
                reasons = {macros.verdict(number, macro): macro for macro in sorted(called, key=str)}
                reasons.pop(None, None)
                names = words
                if attributes & macros.attributes:
                    why, names = "input of an attribute macro", ()
                elif words:
                    why = "declaring word"
                elif reasons:
                    why = min(reasons)
                    macro = "$name" if reasons[why] is None else reasons[why][0]
                    names = [macro if macro.startswith("#") else f"{macro}!"]
                else:
                    clear.add(name)
                    continue
                others.add(name)
                if not again:
                    self.names.update(names)
                    self.why[why] += 1
                    self.why_size[why] += size
            for name, size, what, exact, form in expanded:
                if what == "outside" and name in clear and name not in others:
                    (self.made_by_macros if name in macros.made else self.missed).append(f"{crate_name}: {name}")
                built[crate_name].add(exact)
                if exact in earlier:
                    continue
                self.after += 1
                self.after_size += size
                self.longest = max(self.longest, (size, f"{crate_name}: {name}"))
                self.declare[what] += 1
                self.declare_size[what] += size
                if form in seen:
                    self.repeats += 1
                    self.repeats_size += size
                seen.add(form)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("folder")
    ap.add_argument("--jobs", type=int, default=8)
    a = ap.parse_args()
    records = [standard_library()]
    for name in sorted(os.listdir(a.folder)):
        if name.endswith(".json"):
            with open(os.path.join(a.folder, name)) as f:
                records.append(json.load(f))
    if len(records) == 1:
        sys.exit(f"no crates in {a.folder}")
    with multiprocessing.Pool(a.jobs) as pool:
        crates = pool.map(crate, records, chunksize=1)
    c = Count(crates)

    print(f"{len(crates) - 1} crates, {c.bodies} bodies as written, {c.size} tokens")
    for why, number in c.why.most_common():
        print(f"  {number / c.bodies:6.2%} of bodies {c.why_size[why] / c.size:6.2%} of tokens  {why}")
    flagged = sum(n for why, n in c.why.items() if why != "input of an attribute macro")
    size = sum(n for why, n in c.why_size.items() if why != "input of an attribute macro")
    print(f"may declare: {flagged / c.bodies:.2%} of bodies, {size / c.size:.2%} of tokens, attribute macros not included")
    print("  because of " + ", ".join(f"{name} {n}" for name, n in c.names.most_common(12)))
    print(f"after expansion: {c.after} bodies, {c.after_size} tokens")
    for what, label in (("own", "contain impls, but only for their own types"), ("outside", "declare something visible outside")):
        print(f"  {c.declare[what] / c.after:6.2%} of bodies {c.declare_size[what] / c.after_size:6.2%} of tokens  {label}")
    print(f"  {c.repeats / c.after:.1%} of bodies, {c.repeats_size / c.after_size:.1%} of tokens equal an earlier one up to names")
    print(f"  the longest has {c.longest[0]} tokens, {c.longest[0] / c.after_size:.2%} of all: {c.longest[1]}")
    print(f"missed: {len(c.missed)}" + "".join(f"\n  {name}" for name in c.missed[:20]))
    names = collections.Counter(c.made_by_macros).most_common(10)
    print(f"not compared, because a macro makes functions of that name: {len(c.made_by_macros)}" + "".join(f"\n  {n} x {name}" for name, n in names))
    unread = [why for _, _, _, _, unread in crates for why in unread]
    print(f"files not understood: {len(unread)}" + "".join(f"\n  {why}" for why in unread[:10]))
    sys.exit(bool(c.missed))


def wrapper(folder):
    """Compiles as asked, then expands the crate once more and notes its files."""
    rustc, args = sys.argv[1], sys.argv[2:]
    if "--crate-name" not in args or args[args.index("--crate-name") + 1] == "___" or "--out-dir" not in args:
        os.execvp(rustc, [rustc] + args)
    # Python closes other descriptors by default. Cargo passes its jobserver through them.
    code = subprocess.run([rustc] + args, close_fds=False).returncode
    if code:
        sys.exit(code)
    name = args[args.index("--crate-name") + 1]
    options = dict(arg.split("=", 1) for arg in args if arg.startswith(("extra-filename=", "metadata=")))
    extra = options.get("extra-filename", "")
    note = os.path.join(folder, f"{name}-{options['metadata']}")
    with open(os.path.join(args[args.index("--out-dir") + 1], f"{name}{extra}.d")) as f:
        rule = f.read().split("\n", 1)[0].split(": ", 1)[1]
    files = [os.path.abspath(path.replace("\0", " ")) for path in rule.replace("\\ ", "\0").split()]
    quiet = [arg for arg in args if not arg.startswith(("--json", "--error-format"))]
    subprocess.run([rustc] + quiet + ["--cap-lints=allow", "-Zunpretty=expanded", "-o", note + ".rs"], close_fds=False, check=True,
                   stdout=subprocess.DEVNULL)
    with open(note + ".json", "x") as f:
        json.dump({"crate": name, "files": [path for path in files if path.endswith(".rs")], "expanded": note + ".rs"}, f)


if __name__ == "__main__":
    if os.environ.get("FRC_SOURCES"):
        wrapper(os.environ["FRC_SOURCES"])
    else:
        main()
