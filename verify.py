"""Build the Lean sources from scratch and replay all selected theorems.

Run after lake exe cache get. Python 3.10 or newer, standard library only.
"""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def output(*cmd):
    return subprocess.check_output(cmd, cwd=HERE, text=True).strip()


def build(tmp, jobs):
    path = output("lake", "env", "printenv", "LEAN_PATH")
    prefix = output("lean", "--print-prefix")
    lean = str(Path(prefix) / "bin" / "lean")
    env = dict(os.environ, LEAN_SYSROOT=prefix, LEAN_PATH=str(tmp) + os.pathsep + path)
    manifest = json.loads((HERE / "lake-manifest.json").read_text())
    for pkg in manifest["packages"]:
        rev = output("git", "-C", ".lake/packages/" + pkg["name"], "rev-parse", "HEAD")
        if rev != pkg["rev"]:
            raise RuntimeError("unexpected revision of " + pkg["name"])
    print(output(lean, "--version"), flush=True)
    print(output("git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD"), flush=True)
    src = {p.stem: p for p in HERE.glob("*.lean") if p.name != "Replay.lean"}
    deps = {m: {line.split()[1] for line in f.read_text().splitlines()
                if line.startswith("import ")} & src.keys() for m, f in src.items()}
    graph = TopologicalSorter(deps)
    graph.prepare()

    def compile_one(m):
        proc = subprocess.run(
            [lean, "-j2", "-o", str(tmp / (m + ".olean")), m + ".lean"],
            cwd=HERE, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if proc.stdout:
            print(proc.stdout, file=sys.stderr, end="")
        proc.check_returncode()

    count = 0
    pending = {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while graph.is_active():
            for m in sorted(graph.get_ready()):
                pending[pool.submit(compile_one, m)] = m
            done, _ = wait(pending, return_when=FIRST_COMPLETED)
            for job in done:
                job.result()
                graph.done(pending.pop(job))
                count += 1
                if count % 20 == 0:
                    print(f"Compiled {count} / {len(src)}", file=sys.stderr, flush=True)
    leaves = sorted(src.keys() - set().union(*deps.values()))
    (tmp / "AuditAll.lean").write_text("".join(f"import {m}\n" for m in leaves))
    subprocess.run([lean, "-j2", "-o", "AuditAll.olean", "AuditAll.lean"], cwd=tmp, env=env, check=True)
    roots = sorted({n for p in HERE.glob("*.roots") for n in p.read_text().split()})
    print(f"Compiled {count} source modules, selected {len(roots)} theorems", flush=True)
    proc = subprocess.run([lean, "-j2", "--run", "Replay.lean", "AuditAll", *roots],
                          cwd=HERE, env=env, stdout=subprocess.PIPE, text=True)
    print(proc.stdout, end="")
    proc.check_returncode()
    if [s[5:] for s in proc.stdout.splitlines() if s.startswith("PASS ")] != roots:
        raise RuntimeError("The replay output differs from the requested theorem list.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-j", type=int, default=2, help="number of parallel compiler processes")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="langlands-") as directory:
        build(Path(directory).resolve(), args.j)
