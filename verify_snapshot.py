"""Check the release inventory and report coverage without rebuilding proofs."""
from hashlib import sha256
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def main():
    inventory = {}
    for line in (ROOT / "SHA256SUMS").read_text().splitlines():
        digest, name = line.split("  ", 1)
        require(name not in inventory, f"duplicate digest for {name}")
        path = ROOT / name
        require(path.resolve().is_relative_to(ROOT), f"path outside release: {name}")
        require(sha256(path.read_bytes()).hexdigest() == digest, f"changed file: {name}")
        inventory[name] = digest
    if (ROOT / ".git").exists():
        files = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT).decode()
        delta = set(files.rstrip("\0").split("\0")) ^ (inventory.keys() | {"SHA256SUMS"})
        require(not delta, f"manifest differs from tracked files: {sorted(delta)}")

    links = 0
    for name in inventory:
        if not name.endswith(".md"):
            continue
        path = ROOT / name
        for url in re.findall(r"\]\(([^)]+)\)", path.read_text()):
            target = url.split("#")[0]
            if not target or ":" in target:
                continue
            dest = (path.parent / target).resolve().relative_to(ROOT)
            require(dest.as_posix() in inventory or str(dest) == "SHA256SUMS",
                    f"unlisted link in {name}: {target}")
            links += 1

    papers = {name for name in inventory if name.endswith(".pdf") and name.startswith("claims/")}
    index = (ROOT / "PAPERS.md").read_text()
    for name in papers:
        require(name[:-4] + ".tex" in inventory, f"missing source for {name}")
        require(f"]({name}) |" in index, f"paper absent from index: {name}")

    roots = {r for name in inventory if name.endswith(".roots")
             for r in (ROOT / name).read_text().split()}
    replay = (ROOT / "lean-report.txt").read_text().splitlines()
    require([s[5:] for s in replay if s.startswith("PASS ")] == sorted(roots),
            "combined Lean report does not match selected statements")
    tests = sorted(n for n in inventory if n.startswith("check_") and n.endswith(".py"))
    report = (ROOT / "python-report.txt").read_text().splitlines()
    require([s[3:] for s in report if s.startswith("## check_")] == tests,
            "combined Python report does not match control scripts")
    print(f"PASS {len(inventory)} digests, {links} relative links, {len(papers)} papers,"
          f" {len(roots)} Lean statements, {len(tests)} Python suites")


if __name__ == "__main__":
    main()
