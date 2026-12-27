#!/usr/bin/env python3
"""How much of the code rustc generates for a project repeats, exactly or for other types (spike K2, plan section 26.3).

usage: count_shared_code.py [--groups N] [--jobs N] <folder with .ll files>

The folder is searched for the unoptimized LLVM IR of all crates, as these flags leave it:

  RUSTFLAGS="--emit=llvm-ir -Cno-prepopulate-passes -Cdebuginfo=0 -Ccodegen-units=1 -Csymbol-mangling-version=v0" \\
      CARGO_PROFILE_RELEASE_LTO=off cargo build --release --target <host triple>

With link-time optimization, the IR of the last crate would hold all others again. With --target, build scripts and
procedural macros do not get the flags and are not counted.

A function counts as an exact repeat if another crate generated it for the same types. It counts as shared if its IR equals
that of another function up to names, and everything it refers to is shared in the same way: callees, vtables and
constants. rustc answered every question about a type before it wrote this IR, so equal answers give equal IR. Different
answers can give equal IR too. So this is an upper bound on what sharing by observation (plan section 15.4) can save.

The last line of the table is the bound for equal code together with one body per generic function that is told size,
alignment and drop code when it runs (section 15.9). It puts all versions of a function together that call the same generic
functions.

Functions are weighted by their number of IR instructions.
"""
import argparse
import collections
import hashlib
import multiprocessing
import os
import re
import sys

NAME = r'"[^"]*"|[-a-zA-Z$._0-9]+'
TOKEN = re.compile(rf'(?P<text>c?"[^"]*")|@(?P<global>{NAME})|%(?P<local>{NAME})|!(?P<meta>\d+)|#(?P<attributes>\d+)')
LABEL = re.compile(rf"^({NAME}):", re.M)
COMMENT = re.compile(r"^;.*\n| +; preds = .*$", re.M)
# Who may refer to a function follows from the crates that use it, not from its code.
LINKAGE = re.compile(r"\b(internal|private|external|available_externally|linkonce(_odr)?|weak(_odr)?|hidden|protected|dso_local) ")
# Constants without a name of their own. Any other global is itself and equals no other.
UNNAMED = re.compile(r"alloc_|vtable\.|anon\.|\d")


class Symbol:
    """Reads a v0 symbol (RFC 2603) far enough to tell where its path ends and which item it names."""

    def __init__(self, text):
        # The space ends the last number.
        self.text, self.at = text + " ", 2

    def split(self):
        """The symbol without the crate that instantiated it, and the item without the types it is made for."""
        item = self.path()
        return self.text[:self.at], item

    def next(self):
        self.at += 1
        return self.text[self.at - 1]

    def number(self):
        start = self.at
        while self.next() != "_":
            pass
        return self.text[start:self.at]

    def optional(self, tag):
        if self.text[self.at] != tag:
            return ""
        self.at += 1
        return tag + self.number()

    def identifier(self):
        which = self.optional("s")
        self.at += self.text[self.at] == "u"
        start = self.at
        while self.text[self.at].isdigit():
            self.at += 1
            if self.text[start] == "0":
                break
        length = int(self.text[start:self.at])
        self.at += self.text[self.at] == "_"
        self.at += length
        return which + self.text[self.at - length:self.at]

    def back(self, read):
        start = self.at
        value = 0
        digits = self.number()[:-1]
        for digit in digits:
            value = value * 62 + "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ".index(digit)
        target = 2 + (value + 1 if digits else 0)
        if target >= start:
            raise ValueError("reference to a later place")
        here, self.at = self.at, target
        found = read()
        self.at = here
        return found

    def path(self):
        tag = self.next()
        if tag == "C":
            return "C" + self.identifier()
        if tag == "N":
            space = self.next()
            return f"{self.path()}::{space}{self.identifier()}"
        if tag in "MX":
            # An impl. Its place says which one; the types only repeat what the arguments are.
            which = self.optional("s")
            item = f"<{self.path()} impl {which}>"
            self.type()
            if tag == "X":
                self.path()
            return item
        if tag == "Y":
            self.type()
            return self.path()
        if tag == "I":
            item = self.path()
            while self.text[self.at] != "E":
                self.argument()
            self.at += 1
            return item
        if tag == "B":
            return self.back(self.path)
        raise ValueError(f"unknown path {tag}")

    def argument(self):
        if self.text[self.at] == "L":
            self.optional("L")
        elif self.text[self.at] == "K":
            self.at += 1
            self.constant()
        else:
            self.type()

    def type(self):
        tag = self.text[self.at]
        if tag in "CNMXYI":
            self.path()
            return
        self.at += 1
        if tag.islower():
            return
        if tag == "A":
            self.type()
            self.constant()
        elif tag in "SPO":
            self.type()
        elif tag in "RQ":
            self.optional("L")
            self.type()
        elif tag == "T":
            while self.text[self.at] != "E":
                self.type()
            self.at += 1
        elif tag == "F":
            self.optional("G")
            self.at += self.text[self.at] == "U"
            if self.text[self.at] == "K":
                self.at += 1
                if self.text[self.at] == "C":
                    self.at += 1
                else:
                    self.identifier()
            while self.text[self.at] != "E":
                self.type()
            self.at += 1
            self.type()
        elif tag == "D":
            self.optional("G")
            while self.text[self.at] != "E":
                self.path()
                while self.text[self.at] == "p":
                    self.at += 1
                    self.identifier()
                    if self.text[self.at] == "K":
                        self.at += 1
                        self.constant()
                    else:
                        self.type()
            self.at += 1
            self.optional("L")
        elif tag == "W":
            self.type()
            self.pattern()
        elif tag == "B":
            self.back(self.type)
        else:
            raise ValueError(f"unknown type {tag}")

    def pattern(self):
        tag = self.next()
        if tag == "R":
            self.constant()
            self.constant()
        elif tag == "O":
            while self.text[self.at] != "E":
                self.pattern()
            self.at += 1
        elif tag != "N":
            raise ValueError(f"unknown pattern {tag}")

    def constant(self):
        tag = self.next()
        if tag == "B":
            self.back(self.constant)
        elif tag in "RQ":
            self.constant()
        elif tag in "AT":
            while self.text[self.at] != "E":
                self.constant()
            self.at += 1
        elif tag == "V":
            kind = self.next()
            self.path()
            if kind == "T":
                while self.text[self.at] != "E":
                    self.constant()
                self.at += 1
            elif kind == "S":
                while self.text[self.at] != "E":
                    self.identifier()
                    self.constant()
                self.at += 1
        elif tag != "p":
            # An integer, bool, char or string: hexadecimal digits up to `_`.
            self.number()


def digest(*parts):
    return hashlib.blake2b("\0".join(parts).encode(), digest_size=12).digest()


def tables(text):
    """Contents of the numbered metadata and attributes of a file."""
    lines = dict(re.findall(r"^!(\d+) = (.*)$", text, re.M))
    attributes = dict(re.findall(r"^attributes #(\d+) = (.*)$", text, re.M))
    known = {}

    def content(number):
        if number not in known:
            # Metadata may contain itself.
            known[number] = "itself"
            known[number] = re.sub(r"!(\d+)", lambda m: content(m[1]), lines.get(number, "?"))
        return known[number]

    return {number: content(number) for number in lines}, attributes


def normal(text, meta, attributes):
    """The text with names replaced by their order of appearance, and the globals it refers to in that order."""
    names, refs = {}, {}

    def replace(m):
        kind = m.lastgroup
        if kind == "global":
            name = m["global"].strip('"')
            if name.startswith("llvm."):
                return m[0]
            return f"@{refs.setdefault(name, len(refs))}"
        if kind == "local":
            return f"%{names.setdefault(m['local'], len(names))}"
        if kind == "meta":
            return meta.get(m["meta"], m[0])
        if kind == "attributes":
            return attributes.get(m["attributes"], m[0])
        return m[0]

    # A label is the name of a local without the `%`.
    text = LABEL.sub(lambda m: f"%{m[1]}:", COMMENT.sub("", text))
    return TOKEN.sub(replace, text), list(refs)


def read(path):
    """Functions and unnamed constants of one crate."""
    with open(path, encoding="utf-8", errors="surrogateescape") as f:
        text = f.read()
    meta, attributes = tables(text)
    functions, constants = [], []
    for m in re.finditer(rf"^((?:;.*\n)*)(define [^@\n]*)@({NAME})(\(.*\{{\n(?:.*\n)*?\}}\n)", text, re.M):
        symbol = m[3].strip('"')
        body, refs = normal(LINKAGE.sub("", m[2]) + m[4], meta, attributes)
        weight = sum(line.startswith("  ") and not line.startswith("   ") for line in m[4].splitlines())
        try:
            identity, item = Symbol(symbol).split() if symbol.startswith("_R") else (symbol, symbol)
        except (ValueError, IndexError) as why:
            raise ValueError(f"{path}: cannot read {symbol}: {why}") from why
        title = next((line[2:] for line in m[1].splitlines() if not line.startswith("; Function Attrs:")), symbol)
        functions.append((identity, item, title, digest(body), refs, weight))
    for m in re.finditer(rf"^@({NAME}) = (.*)$", text, re.M):
        name = m[1].strip('"')
        if UNNAMED.match(name):
            body, refs = normal(m[2], meta, attributes)
            constants.append((name, digest(body), refs))
    defined = text.count("\ndefine ")
    if len(functions) != defined:
        raise ValueError(f"{path}: {defined} functions, but {len(functions)} read")
    return functions, constants


def cycles(refs):
    """The nodes that can reach other nodes and come back, each with one that stands for its cycle (Tarjan's algorithm without recursion)."""
    index, low, on, stack, found = {}, {}, set(), [], {}
    for root in range(len(refs)):
        if root in index:
            continue
        index[root] = low[root] = len(index)
        stack.append(root)
        on.add(root)
        work = [(root, iter(refs[root]))]
        while work:
            node, rest = work[-1]
            for to in rest:
                if to == node:
                    found.setdefault(node, node)
                if to not in index:
                    index[to] = low[to] = len(index)
                    stack.append(to)
                    on.add(to)
                    work.append((to, iter(refs[to])))
                    break
                if to in on:
                    low[node] = min(low[node], index[to])
            else:
                work.pop()
                if work:
                    low[work[-1][0]] = min(low[work[-1][0]], low[node])
                if low[node] == index[node]:
                    part = []
                    while not part or part[-1] != node:
                        part.append(stack.pop())
                        on.discard(part[-1])
                    if len(part) > 1:
                        found.update(dict.fromkeys(part, node))
    return found


def classes(first, refs):
    """Splits classes until all members of each refer to members of the same classes, in the same order."""
    groups = collections.defaultdict(list)
    for node, key in enumerate(first):
        groups[key].append(node)
    now = [0] * len(first)
    count = 0
    for group in groups.values():
        for node in group:
            now[node] = count
        count += 1
    # A class with one member cannot be split.
    open_groups, changed = [group for group in groups.values() if len(group) > 1], True
    while changed:
        changed, after = False, []
        for group in open_groups:
            parts = collections.defaultdict(list)
            for node in group:
                parts[tuple([now[to] for to in refs[node]])].append(node)
            parts = list(parts.values())
            for part in parts[1:]:
                changed = True
                for node in part:
                    now[node] = count
                count += 1
            after += [part for part in parts if len(part) > 1]
        open_groups = after
    return now


class Count:
    """What the crates of a project have in common. Takes one result of `read` per crate."""

    def __init__(self, crates):
        # One node for each function made for certain types, for each constant, and for each name defined elsewhere.
        self.nodes, self.first, self.item, self.title, self.weight = {}, [], [], [], []
        waiting = []
        self.copies = self.copied = self.differing = 0
        for crate, (functions, constants) in enumerate(crates):
            for name, start, refs in constants:
                self.node((crate, name), start, "constant")
                waiting.append((crate, refs))
            for identity, item, title, start, refs, size in functions:
                self.copies += 1
                self.copied += size
                if identity in self.nodes:
                    self.differing += self.first[self.nodes[identity]] != start
                else:
                    self.node(identity, start, item, title, size)
                    waiting.append((crate, refs))
        self.functions = [at for at in range(len(self.weight)) if self.weight[at]]
        if 100 * self.differing > self.copies - len(self.functions):
            raise ValueError(f"{self.differing} of {self.copies - len(self.functions)} exact repeats do not have the IR of the "
                             "first copy, so these files do not come from one build with the flags above")
        self.refs = [[self.find(crate, name) for name in names] for crate, names in waiting]
        self.refs += [[] for _ in range(len(self.nodes) - len(self.refs))]
        self.total = sum(self.weight)
        self.circular = cycles(self.refs)
        every = range(len(self.first))
        self.same_item = classes([(self.first[at], self.item[at]) for at in every], self.refs)
        apart = [(self.first[at], self.item[at], at if at in self.circular else -1) for at in every]
        self.same_item_no_cycles = classes(apart, self.refs)
        self.any_item = classes(self.first, self.refs)
        # One body for many types can take sizes, constants and the code that drops a value from outside, but not other callees.
        drops = [item.endswith("::vdrop_glue") for item in self.item]
        generic = [(self.item[at], self.first[at] if drops[at] or not self.weight[at] else "") for at in every]
        calls = [[to for to in refs if self.item[to] != "constant" and not drops[to]] for refs in self.refs]
        self.one_body = classes(generic, calls)

    def node(self, key, first, item="", title="", weight=0):
        self.nodes[key] = len(self.nodes)
        self.first.append(first)
        self.item.append(item)
        self.title.append(title)
        self.weight.append(weight)
        return self.nodes[key]

    def find(self, crate, name):
        if (crate, name) in self.nodes:
            return self.nodes[crate, name]
        key, item = Symbol(name).split() if name.startswith("_R") else (name, name)
        return self.nodes[key] if key in self.nodes else self.node(key, "defined elsewhere: " + key, item)

    def left(self, *found):
        """Functions and instructions if one member of each class is compiled. More classes apply to what the first ones leave."""
        kept = self.functions
        for of in found:
            largest = {}
            for at in kept:
                if of[at] not in largest or self.weight[at] > self.weight[largest[of[at]]]:
                    largest[of[at]] = at
            kept = list(largest.values())
        return len(kept), sum(self.weight[at] for at in kept)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("folder")
    ap.add_argument("--groups", type=int, default=10, help="how many of the largest groups to list")
    ap.add_argument("--jobs", type=int, default=8)
    a = ap.parse_args()
    paths = sorted(os.path.join(at, name) for at, _, names in os.walk(a.folder) for name in names if name.endswith(".ll"))
    if not paths:
        sys.exit(f"no .ll files in {a.folder}")
    with multiprocessing.Pool(a.jobs) as pool:
        c = Count(pool.imap(read, paths))

    print(f"{len(paths)} crates")
    print(f"generated            {c.copies:>9} functions {c.copied:>10} instructions")
    print(f"for different types  {len(c.functions):>9} functions {c.total:>10} instructions, "
          f"{1 - c.total / c.copied:6.1%} of the instructions were exact repeats")
    if c.differing:
        print(f"  {c.differing} of the repeats do not have the IR of the first copy")
    for label, *found in (("same generic code", c.same_item), ("  outside of cycles", c.same_item_no_cycles),
                          ("any equal code", c.any_item), ("  and one body", c.any_item, c.one_body)):
        functions, left = c.left(*found)
        print(f"{label:<21}{functions:>9} functions {left:>10} instructions, sharing saves {1 - left / c.total:6.1%} more")
    print(f"{sum(c.weight[at] for at in c.circular) / c.total:.1%} of the instructions are in functions that can call themselves")
    size = collections.Counter()
    for at, cycle in c.circular.items():
        size[cycle] += c.weight[at]
    for cycle, instructions in size.most_common(1):
        members = sum(other == cycle for other in c.circular.values())
        print(f"  the largest cycle: {members} functions, {instructions} instructions, with {c.title[cycle][:110]}")
    longest = max(c.functions, key=lambda at: c.weight[at])
    print(f"the longest function: {c.weight[longest]} instructions, {c.title[longest][:110]}")

    groups = collections.defaultdict(list)
    for at in c.functions:
        groups[c.same_item[at]].append(at)
    saved = sorted(groups.values(), key=lambda group: c.weight[group[0]] - sum(c.weight[at] for at in group))
    for group in saved[:a.groups]:
        print(f"  {len(group):>5} x {c.weight[group[0]]:>4}  {c.title[group[0]][:150]}")


if __name__ == "__main__":
    main()
