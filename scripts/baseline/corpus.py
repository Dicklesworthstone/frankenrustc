#!/usr/bin/env python3
"""The projects frc is measured on, as fixed in registries/corpora.toml (plan section 23.2).

usage: corpus.py check                  the manifest is complete, and nothing left it without a reason
       corpus.py fetch DIR [NAME...]    clone missing projects at their commit into DIR/NAME, then verify
       corpus.py verify DIR [NAME...]   commit, tracked files and lock file are as recorded

NAME is a project or a corpus: S, M or L. The default is everything. Exit code 1 means that something differs.
"""
import hashlib
import os
import re
import subprocess
import sys
import tomllib

REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
MANIFEST = "registries/corpora.toml"
HOSTS = ("aarch64-apple-darwin", "x86_64-unknown-linux-gnu")
FIELDS = {"name": str, "corpus": str, "url": str, "commit": str, "lock": str, "suite": bool, "packages": int,
          "lines": int, "needs": list, "builds": dict}


def git(folder, *args):
    return subprocess.run(["git", "-C", folder, *args], capture_output=True, text=True, check=True).stdout


def rules(manifest, earlier=()):
    """What is wrong with a manifest. `earlier` holds the names it once had."""
    wrong, names = [], set()
    for project in manifest.get("project", []):
        name = project.get("name", "?")
        for field, kind in FIELDS.items():
            if not isinstance(project.get(field), kind):
                wrong.append(f"{name}: no {field}")
        wrong += [f"{name}: unknown field {field}" for field in project if field not in FIELDS]
        if project.get("corpus") not in ("S", "M", "L"):
            wrong.append(f"{name}: corpus is not S, M or L")
        for field, digits in (("commit", 40), ("lock", 64)):
            if not re.fullmatch(f"[0-9a-f]{{{digits}}}", str(project.get(field))):
                wrong.append(f"{name}: {field} is not a full digest")
        wrong += [f"{name}: builds says nothing about {host}" for host in HOSTS if not project.get("builds", {}).get(host)]
        if name in names:
            wrong.append(f"{name}: listed twice")
        names.add(name)
    removed = {one.get("name"): one.get("reason") for one in manifest.get("removed", [])}
    wrong += [f"{name}: removed without a reason" for name, reason in removed.items() if not reason]
    wrong += [f"{name}: gone from the manifest, and not under [[removed]]" for name in sorted(set(earlier) - names - set(removed))]
    outside = sum(not project.get("suite") for project in manifest.get("project", []))
    if 3 * outside < len(names):
        wrong.append(f"only {outside} of {len(names)} projects come from outside the suite")
    return wrong


def differences(project, folder):
    """How a checkout differs from its entry."""
    wrong = []
    commit = git(folder, "rev-parse", "HEAD").strip()
    if commit != project["commit"]:
        wrong.append(f"commit is {commit}")
    with open(os.path.join(folder, "Cargo.lock"), "rb") as f:
        lock = hashlib.sha256(f.read()).hexdigest()
    if lock != project["lock"]:
        wrong.append(f"Cargo.lock has digest {lock}")
    # .rch says on which host Cargo runs. A clone that is measured has to change it, and rustc never sees it.
    changed = git(folder, "status", "--porcelain", "--untracked-files=no", "--", ".", ":!.rch").splitlines()
    wrong += [f"changed: {line[3:]}" for line in changed]
    return [f"{project['name']}: {what}" for what in wrong]


def load():
    with open(os.path.join(REPO, MANIFEST), "rb") as f:
        return tomllib.load(f)


def entry(name):
    """The entry of a project, or nothing."""
    return next((project for project in load()["project"] if project["name"] == name), None)


def earlier_names():
    names = set()
    for commit in git(REPO, "log", "--format=%H", "--", MANIFEST).split():
        names |= {project["name"] for project in tomllib.loads(git(REPO, "show", f"{commit}:{MANIFEST}"))["project"]}
    return names


def main():
    if len(sys.argv) < 2 or sys.argv[1] not in ("check", "fetch", "verify"):
        sys.exit(__doc__)
    manifest = load()
    wrong = rules(manifest, earlier_names() if sys.argv[1] == "check" else ())
    if sys.argv[1] != "check":
        folder, wanted = sys.argv[2], set(sys.argv[3:])
        known = {key for project in manifest["project"] for key in (project["name"], project["corpus"])}
        wrong += [f"{name}: not in the manifest" for name in sorted(wanted - known)]
        for project in manifest["project"]:
            if wanted and not wanted & {project["name"], project["corpus"]}:
                continue
            place = os.path.join(folder, project["name"])
            if sys.argv[1] == "fetch" and not os.path.exists(place):
                subprocess.run(["git", "clone", "-q", "--filter=blob:none", "--no-checkout", project["url"], place], check=True)
                git(place, "checkout", "-q", project["commit"])
            wrong += differences(project, place) if os.path.exists(place) else [f"{project['name']}: not in {folder}"]
            print(f"{project['name']} {project['commit'][:10]} lock {project['lock'][:10]}")
    print("\n".join(wrong) or "ok")
    sys.exit(bool(wrong))


if __name__ == "__main__":
    main()
