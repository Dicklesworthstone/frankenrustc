#!/usr/bin/env python3
"""Compares the workspace with the registries (plan section 25). Prints file:line for each violation, and exits with 1 if there is one.

usage: registry_check.py [--write-notice] [root of the workspace]

The rules are those that neither the compiler nor clippy can check:

  lints    A crate forbids unsafe code, or it is a boundary crate with a row in registries/unsafe.toml. Then it has to explain every
           unsafe block, and clippy sees to that.
  deps     A crate from outside the workspace has a row in registries/deps.toml with a reason and an exit. A row for tests only
           does not cover shipped code. What these crates need in turn is in the list `indirect` there, so that nothing new comes in unseen.
  never    Tokio is not in the graph, not even below another crate.
  pin      Everything that names a dated nightly names the one in rust-toolchain.toml, and Igor expects the rustc of that nightly.
  origin   A file that says it was ported, or that names a source file of rustc such as `rustc_lexer/src/lib.rs`, has a row in
           registries/provenance.toml with that origin, and says itself at which commit. A comment that only points somewhere has
           "see" before the name and needs no row.
  licence  What we port from has a licence that we may use.
  notice   NOTICE is what `--write-notice` makes from that registry.
  stale    Every row belongs to something that exists.
"""
import os
import re
import sys
import textwrap
import tomllib

NEVER = re.compile(r"tokio(-.+)?")
# Records of what was, which keep their dates.
HISTORY = {"CHANGELOG.md", "COMPREHENSIVE_PLAN_FOR_FRANKENRUSTC.md", "corpora.toml", "registry_check.py", "test_registry_check.py"}
PROVENANCE = "registries/provenance.toml"
# A project may offer several licences. One of these is enough.
LICENCES = {"MIT", "Apache-2.0"}
UPSTREAM = re.compile(r"\b(?:compiler/)?((?:rustc_\w+|library/\w+)/src/[\w/]+(?:\.rs)?)")
POINTS = re.compile(r"\bsee\b[^()]*$", re.I)
PORTED = re.compile(r"\bported\s+(?:[/!#*]+\s+)?from\b", re.I)


class Tree:
    def __init__(self, root):
        self.root = root
        self.found = []

    def exists(self, path):
        return os.path.exists(os.path.join(self.root, path))

    def text(self, path):
        with open(os.path.join(self.root, path), encoding="utf-8") as f:
            return f.read()

    def toml(self, path):
        return tomllib.loads(self.text(path)) if self.exists(path) else {}

    def files(self, top, endings):
        """The paths of our files below a folder, without records and without what a build made."""
        found = []
        for folder, folders, files in os.walk(os.path.join(self.root, top)):
            folders[:] = [name for name in folders if not name.startswith((".", "target", "__"))]
            found += [os.path.relpath(os.path.join(folder, name), self.root) for name in files if name not in HISTORY and name.endswith(endings)]
        return sorted(found)

    def violation(self, rule, path, text, needle=None):
        """Notes a violation at the first line that contains `needle`."""
        lines = self.text(path).split("\n") if needle else []
        line = next((n for n, content in enumerate(lines, 1) if needle in content), 1)
        self.found.append(f"{path}:{line}: {rule}: {text}")

    def manifests(self):
        """The manifests of all crates, by the name of the crate."""
        found = {}
        for folder in sorted(os.listdir(os.path.join(self.root, "crates"))):
            path = f"crates/{folder}/Cargo.toml"
            if self.exists(path):
                manifest = self.toml(path)
                found[manifest["package"]["name"]] = path, manifest
        return found


def check_lints(tree, manifests):
    workspace = tree.toml("Cargo.toml").get("workspace", {}).get("lints", {})
    rows = {row["name"]: row for row in tree.toml("registries/unsafe.toml").get("crate", [])}
    for name, (path, manifest) in manifests.items():
        lints = manifest.get("lints", {})
        lints = workspace if lints.get("workspace") else lints
        if lints.get("rust", {}).get("unsafe_code") == "forbid":
            if name in rows:
                tree.violation("stale", "registries/unsafe.toml", f"{name} forbids unsafe code and needs no row", f'"{name}"')
            continue
        if name not in rows:
            tree.violation("lints", path, f"{name} does not forbid unsafe code and has no row in registries/unsafe.toml", "unsafe_code")
        for tool, lint in (("rust", "unsafe_op_in_unsafe_fn"), ("clippy", "undocumented_unsafe_blocks")):
            if lints.get(tool, {}).get(lint) not in ("deny", "forbid"):
                tree.violation("lints", path, f"a boundary crate denies {lint}", "[lints")
    for name in rows.keys() - manifests.keys():
        tree.violation("stale", "registries/unsafe.toml", f"there is no crate {name}", f'"{name}"')
    check_rows(tree, "registries/unsafe.toml", rows, ("why", "substitute"))


def check_rows(tree, path, rows, wanted):
    for name, row in rows.items():
        for key in wanted:
            if not row.get(key):
                tree.violation("rows", path, f"the row of {name} does not say `{key}`", f'"{name}"')


def outside(manifest):
    """The crates from outside that a manifest names, and whether they are for tests only."""
    parts = [manifest, *manifest.get("target", {}).values()]
    for part in parts:
        for section, tests in (("dependencies", False), ("build-dependencies", False), ("dev-dependencies", True)):
            for name, wanted in part.get(section, {}).items():
                wanted = wanted if isinstance(wanted, dict) else {}
                if "path" not in wanted:
                    yield wanted.get("package", name), tests


def check_deps(tree, manifests):
    registry = tree.toml("registries/deps.toml")
    rows, indirect = {row["name"]: row for row in registry.get("crate", [])}, set(registry.get("indirect", []))
    used, locked = set(), set()
    for path, manifest in manifests.values():
        for name, tests in outside(manifest):
            used.add(name)
            if name not in rows:
                tree.violation("deps", path, f"{name} has no row in registries/deps.toml", name)
            elif rows[name].get("tests_only") and not tests:
                tree.violation("deps", path, f"{name} is registered for tests only", name)
    for name in rows.keys() - used:
        tree.violation("stale", "registries/deps.toml", f"no crate uses {name}", f'"{name}"')
    check_rows(tree, "registries/deps.toml", rows, ("why", "exit"))
    for lock in ["Cargo.lock"] + [os.path.dirname(path) + "/Cargo.lock" for path, _ in manifests.values()]:
        packages = tree.toml(lock).get("package", [])
        for package in packages:
            name = package["name"]
            if "source" in package and name not in locked:
                locked.add(name)
                if name not in rows and name not in indirect and name not in used:
                    users = [other["name"] for other in packages if name in (one.split()[0] for one in other.get("dependencies", []))]
                    tree.violation("deps", lock, f"{name} is new in the graph, through {' and '.join(users)}. If that is fine, add it to `indirect`",
                                   f'name = "{name}"')
            if NEVER.fullmatch(package["name"]):
                tree.violation("never", lock, f"{name} is in the graph", f'name = "{name}"')
    for name in sorted(indirect - locked):
        tree.violation("stale", "registries/deps.toml", f"{name} is not in the graph", f'"{name}"')


def check_pin(tree):
    pin = tree.toml("rust-toolchain.toml")["toolchain"]["channel"]
    if not re.fullmatch(r"nightly-\d{4}-\d\d-\d\d", pin):
        return tree.violation("pin", "rust-toolchain.toml", f"{pin} is not one dated nightly", "channel")
    for path in tree.files("", (".rs", ".py", ".sh", ".toml", ".md")):
        for other in sorted(set(re.findall(r"nightly-\d{4}-\d\d-\d\d", tree.text(path))) - {pin}):
            tree.violation("pin", path, f"{other}, but the pin is {pin}", other)
    # rust-toolchain.toml says in a comment which rustc the nightly has.
    said = re.search(re.escape(pin) + r" is rustc (\S+) \((\w+) ", tree.text("rust-toolchain.toml"))
    igor = "crates/frc-igor/src/main.rs"
    expected = re.search(r'const PIN: &str = "(\S+) \((\w+)\)"', tree.text(igor)) if tree.exists(igor) else None
    if not said:
        tree.violation("pin", "rust-toolchain.toml", f"no comment says which rustc {pin} is", "channel")
    elif expected and not (said[1] == expected[1] and expected[2].startswith(said[2])):
        tree.violation("pin", igor, f"Igor expects {expected[1]} ({expected[2][:9]}), and {pin} is {said[1]} ({said[2]})", "const PIN")


def check_origin(tree):
    registry = tree.toml(PROVENANCE)
    sources, ports = {row["name"]: row for row in registry.get("source", [])}, registry.get("port", [])
    for file in tree.files("crates", (".rs",)) + tree.files("scripts", (".py", ".sh")):
        text, rows = tree.text(file), [row for row in ports if row["file"] == file]
        known = {path.removeprefix("compiler/") for row in rows for path in row.get("paths", [])}
        named = [match[1] for line in text.split("\n") for match in UPSTREAM.finditer(line) if not POINTS.search(line[:match.start()])]
        for path in dict.fromkeys(path for path in named if path not in known):
            tree.violation("origin", file, f"no row in {PROVENANCE} says what comes from {path}", path)
        ported = PORTED.search(text)
        if ported and not rows and not named:
            tree.violation("origin", file, f"it was ported, and has no row in {PROVENANCE}", ported[0].split("\n")[0])
    for row in ports:
        file, name, needle = row["file"], row["from"], f'file = "{row["file"]}"'
        for key in ("commit", "paths", "changes"):
            if not row.get(key):
                tree.violation("rows", PROVENANCE, f"the row of {file} does not say `{key}`", needle)
        if name not in sources:
            tree.violation("rows", PROVENANCE, f"{file} comes from {name}, which is no source here", needle)
        if not tree.exists(file):
            tree.violation("stale", PROVENANCE, f"there is no file {file}", needle)
            continue
        text = tree.text(file)
        # Files of other projects than rustc look like any path, so there the name of the project has to do.
        said = [path.removeprefix("compiler/") for path in row.get("paths", []) if UPSTREAM.fullmatch(path)] or [name]
        for one in said:
            if one not in text:
                tree.violation("stale", PROVENANCE, f"{file} does not mention {one}", needle)
        at = row.get("version") or row.get("commit", "")[:7]
        if at not in text:
            tree.violation("origin", file, f"it does not say that it follows {name} at {at}", said[0])
    for name, row in sources.items():
        if not LICENCES & set(row.get("licence", "").split(" OR ")):
            tree.violation("licence", PROVENANCE, f"{name} has the licence {row.get('licence')}, and we may use {' and '.join(sorted(LICENCES))}", f'"{name}"')
        if name not in {row["from"] for row in ports}:
            tree.violation("stale", PROVENANCE, f"nothing comes from {name}", f'"{name}"')
    check_rows(tree, PROVENANCE, sources, ("url", "licence", "notice"))
    if (tree.text("NOTICE") if tree.exists("NOTICE") else "") != notice(registry):
        tree.violation("notice", PROVENANCE, "NOTICE does not agree. Run: python3 scripts/registry_check.py --write-notice")


def notice(registry):
    """The text of NOTICE: which files have parts from other projects, and the notices of these projects."""
    if not registry.get("port"):
        return ""
    parts = [textwrap.fill("The licence of frankenrustc is in the file LICENSE. The files below have parts that were ported from other "
                           "projects, or that follow their code closely. Those parts keep the licence and the notice of the project that "
                           "they come from.", 100),
             "Made from registries/provenance.toml by: python3 scripts/registry_check.py --write-notice"]
    for source in registry.get("source", []):
        parts.append(f"{'=' * 100}\n{source['name']}, {source.get('url')}\nLicence: {source.get('licence')}")
        for row in sorted((row for row in registry["port"] if row["from"] == source["name"]), key=lambda row: row["file"]):
            lines = [f"from {path}" for path in row.get("paths", [])] + [f"at commit {row.get('commit')}"]
            parts.append("\n    ".join([row["file"], *lines, *textwrap.wrap(row.get("changes", ""), 96)]))
        parts.append(source.get("notice", "").strip("\n"))
    return "\n\n".join(parts) + "\n"


def check(root):
    tree = Tree(root)
    manifests = tree.manifests()
    check_lints(tree, manifests)
    check_deps(tree, manifests)
    check_pin(tree)
    check_origin(tree)
    return tree.found, len(manifests)


def main():
    args = [arg for arg in sys.argv[1:] if arg != "--write-notice"]
    root = args[0] if args else os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    if "--write-notice" in sys.argv:
        with open(os.path.join(root, "NOTICE"), "w", encoding="utf-8") as f:
            f.write(notice(Tree(root).toml(PROVENANCE)))
    found, crates = check(root)
    print("\n".join(found) or f"{crates} crates agree with the registries")
    sys.exit(bool(found))


if __name__ == "__main__":
    main()
