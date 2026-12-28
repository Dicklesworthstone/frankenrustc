"""Tests of registry_check.py. Run: python3 -m unittest discover scripts"""
import os
import subprocess
import sys
import tempfile
import tomllib
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from registry_check import check, notice  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PIN = "nightly-2030-01-02"
COMMIT = "0123abcd" * 5
PROVENANCE = "registries/provenance.toml"
GOOD = {
    "Cargo.toml": '[workspace]\nmembers = ["crates/*"]\n[workspace.lints.rust]\nunsafe_code = "forbid"\n',
    "Cargo.lock": '[[package]]\nname = "asupersync"\nsource = "registry"\ndependencies = [\n "bytes 1.0",\n]\n\n[[package]]\nname = "bytes"\nsource = "registry"\n\n'
                  '[[package]]\nname = "safe"\n',
    "rust-toolchain.toml": f'# {PIN} is rustc 1.200.0-nightly (0123abcd 2030-01-01).\n[toolchain]\nchannel = "{PIN}"\n',
    "crates/safe/Cargo.toml": '[package]\nname = "safe"\n\n[dependencies]\nasupersync = "1"\nedge = { path = "../edge" }\n\n[lints]\nworkspace = true\n',
    "crates/edge/Cargo.toml": '[package]\nname = "edge"\n\n[lints.rust]\nunsafe_code = "allow"\nunsafe_op_in_unsafe_fn = "deny"\n\n'
                              '[lints.clippy]\nundocumented_unsafe_blocks = "deny"\n',
    "crates/frc-igor/src/main.rs": 'const PIN: &str = "1.200.0-nightly (0123abcd4567)";\n',
    "crates/safe/src/lib.rs": "//! Splits text as `rustc_lexer/src/lib.rs` does at 0123abcd0, and escapes as version 0.8 of `escaper`.\n\n"
                              "/// For names, see `rustc_ast/src/token.rs`.\npub fn split() {}\n",
    "crates/safe/src/own.rs": "//! All our own.\n",
    "registries/unsafe.toml": '[[crate]]\nname = "edge"\nwhy = "pages"\nsubstitute = "a vector"\n',
    "registries/deps.toml": 'indirect = ["bytes"]\n[[crate]]\nname = "asupersync"\nwhy = "sessions"\nexit = "none"\n',
    PROVENANCE: '[[source]]\nname = "rustc"\nurl = "https://rust"\nlicence = "MIT OR Apache-2.0"\nnotice = "Copyright Rust"\n'
                '[[source]]\nname = "escaper"\nurl = "https://escaper"\nlicence = "MIT"\nnotice = "Copyright Escaper"\n'
                f'[[port]]\nfile = "crates/safe/src/lib.rs"\nfrom = "rustc"\ncommit = "{COMMIT}"\npaths = ["compiler/rustc_lexer/src/lib.rs"]\nchanges = "faster"\n'
                f'[[port]]\nfile = "crates/safe/src/lib.rs"\nfrom = "escaper"\nversion = "0.8"\ncommit = "{COMMIT}"\npaths = ["src/lib.rs"]\nchanges = "less"\n',
}


def write(root, files):
    for name, text in files.items():
        os.makedirs(os.path.dirname(os.path.join(root, name)), exist_ok=True)
        with open(os.path.join(root, name), "w") as f:
            f.write(text)


class Registries(unittest.TestCase):
    def seeded(self, path, old, new):
        """What the check says about the good tree after one replacement in one file. NOTICE is made anew."""
        self.assertIn(old, GOOD[path])
        files = GOOD | {path: GOOD[path].replace(old, new)}
        with tempfile.TemporaryDirectory() as root:
            write(root, files | {"NOTICE": notice(tomllib.loads(files[PROVENANCE]))})
            return check(root)[0]

    def test_this_workspace(self):
        self.assertEqual(check(ROOT)[0], [])

    def test_a_good_tree(self):
        self.assertEqual(self.seeded("Cargo.toml", "forbid", "forbid"), [])

    def test_one_defect_per_rule(self):
        for path, old, new, expected in [
            ("registries/unsafe.toml", '"edge"', '"other"', [
                "crates/edge/Cargo.toml:5: lints: edge does not forbid unsafe code and has no row in registries/unsafe.toml",
                "registries/unsafe.toml:2: stale: there is no crate other"]),
            ("crates/edge/Cargo.toml", 'undocumented_unsafe_blocks = "deny"', "", ["crates/edge/Cargo.toml:4: lints: a boundary crate denies undocumented_unsafe_blocks"]),
            ("crates/edge/Cargo.toml", '"allow"', '"forbid"', ["registries/unsafe.toml:2: stale: edge forbids unsafe code and needs no row"]),
            ("registries/unsafe.toml", '"a vector"', '""', ["registries/unsafe.toml:2: rows: the row of edge does not say `substitute`"]),
            ("crates/safe/Cargo.toml", 'asupersync = "1"', 'asupersync = "1"\nserde = "1"', ["crates/safe/Cargo.toml:6: deps: serde has no row in registries/deps.toml"]),
            ("registries/deps.toml", 'exit =', 'tests_only = true\nexit =', ["crates/safe/Cargo.toml:5: deps: asupersync is registered for tests only"]),
            ("crates/safe/Cargo.toml", 'asupersync = "1"', "", ["registries/deps.toml:3: stale: no crate uses asupersync"]),
            ("Cargo.lock", 'name = "safe"', 'name = "tokio-util"', ["Cargo.lock:13: never: tokio-util is in the graph"]),
            ("registries/deps.toml", '"bytes"', "", [
                "Cargo.lock:9: deps: bytes is new in the graph, through asupersync. If that is fine, add it to `indirect`"]),
            ("registries/deps.toml", '"bytes"', '"bytes", "gone"', ["registries/deps.toml:1: stale: gone is not in the graph"]),
            ("rust-toolchain.toml", f'"{PIN}"', '"nightly"', ["rust-toolchain.toml:3: pin: nightly is not one dated nightly"]),
            ("crates/frc-igor/src/main.rs", "0123abcd", "9999abcd", [
                "crates/frc-igor/src/main.rs:1: pin: Igor expects 1.200.0-nightly (9999abcd4), and " + PIN + " is 1.200.0-nightly (0123abcd)"]),
            ("crates/safe/Cargo.toml", "[package]", "# for nightly-2029-01-01\n[package]", [
                "crates/safe/Cargo.toml:1: pin: nightly-2029-01-01, but the pin is " + PIN]),
            # A ported file without a row, by either sign.
            ("crates/safe/src/own.rs", "All our own.", "The order is that of\n//! `item` in `compiler/rustc_parse/src/parser/item.rs` at 0123abcd0.", [
                f"crates/safe/src/own.rs:2: origin: no row in {PROVENANCE} says what comes from rustc_parse/src/parser/item.rs"]),
            ("crates/safe/src/own.rs", "All our own.", "Fast. Ported\n//! from ftlc.", [f"crates/safe/src/own.rs:1: origin: it was ported, and has no row in {PROVENANCE}"]),
            ("crates/safe/src/lib.rs", "For names, see", "For names, as in", [
                f"crates/safe/src/lib.rs:3: origin: no row in {PROVENANCE} says what comes from rustc_ast/src/token.rs"]),
            ("crates/safe/src/lib.rs", "0123abcd0", "the pin", ["crates/safe/src/lib.rs:1: origin: it does not say that it follows rustc at 0123abc"]),
            ("crates/safe/src/lib.rs", "0.8", "0.7", ["crates/safe/src/lib.rs:1: origin: it does not say that it follows escaper at 0.8"]),
            # A row without a file, or for something that the file does not say.
            (PROVENANCE, 'src/lib.rs"\nfrom = "escaper"', 'src/gone.rs"\nfrom = "escaper"', [f"{PROVENANCE}:18: stale: there is no file crates/safe/src/gone.rs"]),
            ("crates/safe/src/lib.rs", "`escaper`", "somebody", [f"{PROVENANCE}:12: stale: crates/safe/src/lib.rs does not mention escaper"]),
            (PROVENANCE, 'rustc_lexer/src/lib.rs"', 'rustc_lexer/src/lib.rs", "compiler/rustc_lexer/src/cursor.rs"', [
                f"{PROVENANCE}:12: stale: crates/safe/src/lib.rs does not mention rustc_lexer/src/cursor.rs"]),
            (PROVENANCE, 'changes = "less"', "", [f"{PROVENANCE}:12: rows: the row of crates/safe/src/lib.rs does not say `changes`"]),
            (PROVENANCE, 'notice = "Copyright Rust"', "", [f"{PROVENANCE}:2: rows: the row of rustc does not say `notice`"]),
            (PROVENANCE, 'name = "escaper"', 'name = "other"', [
                f"{PROVENANCE}:12: rows: crates/safe/src/lib.rs comes from escaper, which is no source here", f"{PROVENANCE}:7: stale: nothing comes from other"]),
            # Licences: one that we may not use, and one that comes on top of a good one.
            (PROVENANCE, 'licence = "MIT"', 'licence = "GPL-3.0-only"', [
                f"{PROVENANCE}:7: licence: escaper has the licence GPL-3.0-only, and we may use Apache-2.0 and MIT"]),
            (PROVENANCE, 'licence = "MIT"', 'licence = "MIT AND OpenSSL"', [
                f"{PROVENANCE}:7: licence: escaper has the licence MIT AND OpenSSL, and we may use Apache-2.0 and MIT"]),
        ]:
            with self.subTest(path=path, new=new):
                self.assertEqual(self.seeded(path, old, new), expected)

    def test_the_notice(self):
        script = os.path.join(ROOT, "scripts", "registry_check.py")
        wrong = f"{PROVENANCE}:1: notice: NOTICE does not agree. Run: python3 scripts/registry_check.py --write-notice"
        with tempfile.TemporaryDirectory() as root:
            write(root, GOOD)
            self.assertEqual(check(root)[0], [wrong])
            run = subprocess.run([sys.executable, "-B", script, "--write-notice", root], capture_output=True, text=True, timeout=60)
            self.assertEqual((run.returncode, run.stdout, run.stderr), (0, "2 crates agree with the registries\n", ""))
            with open(os.path.join(root, "NOTICE")) as f:
                text = f.read()
            for part in ("Copyright Rust\n", "Copyright Escaper\n", f"crates/safe/src/lib.rs\n    from compiler/rustc_lexer/src/lib.rs\n    at commit {COMMIT}\n    faster\n"):
                self.assertIn(part, text)
            write(root, {"NOTICE": text.replace("faster", "slower")})
            self.assertEqual(check(root)[0], [wrong])


if __name__ == "__main__":
    unittest.main()
