"""Rebuild the Lean project, inspect signatures and replay proofs. Python >= 3.10."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
env = os.environ.copy()
# Use the Lake package search path, independent of an interactive local setup.
env.pop("LEAN_PATH", None)
env.pop("LEAN_SRC_PATH", None)
env.setdefault("LEAN_NUM_THREADS", "4")
env["NO_COLOR"] = "1"


def run(*cmd, quiet=False):
    print("$", " ".join(cmd), flush=True)
    p = subprocess.run(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    output = p.stdout.decode("utf-8").replace("\r\n", "\n")
    if not quiet or p.returncode:
        print(output, end="", flush=True)
    if p.returncode:
        raise SystemExit(p.returncode)
    return output


def require(ok, why):
    if not ok:
        raise SystemExit(why)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--fetch", action="store_true", help="get pinned Mathlib module caches")
    ap.add_argument("--record", action="store_true", help="write verification/*.txt on success")
    args = ap.parse_args()
    modules = [Path("Unicyclic.lean"), *sorted(Path("Unicyclic").rglob("*.lean"))]
    files = modules + list(map(Path, ["Check.lean", "Replay.lean", "lake-manifest.json",
                                      "lakefile.toml", "lean-toolchain", "check.py"]))
    snapshot = {p: p.read_bytes() for p in files}
    source = "\n".join(snapshot[p].decode("utf8") for p in modules)
    bad = re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|partial|implemented_by|"
                    r"ofReduceBool|ofReduceNat|sorryAx|run_tac|skipKernelTC)\b", source)
    require(not bad, f"Forbidden source token: {bad}")
    deps = sorted(set(re.findall(r"^import (Mathlib[\w.]*)", source, re.M)))
    lean = run("lean", "--version")
    lake = run("lake", "--version")
    require("version 4.19.0," in lean, "Run with the pinned Lean version.")
    if args.fetch:
        run("lake", "exe", "cache", "get", *deps)
    build = run("lake", "build")
    require("warning:" not in build and "error:" not in build, "Inspect build diagnostics.")
    revs = []
    for pkg in json.loads(Path("lake-manifest.json").read_text(encoding="utf8"))["packages"]:
        path = Path(".lake/packages") / pkg["name"]
        rev = run("git", "-C", str(path), "rev-parse", "HEAD", quiet=True).strip()
        require(rev == pkg["rev"], f"Dependency revision mismatch: {path}")
        revs.append(f"{pkg['name']} {rev}")
    statements = run("lake", "env", "lean", "Check.lean", quiet=True)
    require("warning:" not in statements and "error:" not in statements, "Check diagnostics.")
    num = Path("Check.lean").read_text(encoding="utf8").count("#print axioms ")
    require(statements.count("depends on axioms:") +
            statements.count("does not depend on any axioms") == num, "Missing axiom reports.")
    replay = run("lake", "env", "lean", "--run", "Replay.lean", quiet=True)
    loaded = set(re.findall(r"^Module ([\w.]+) \(", replay, re.M))
    expected = {".".join(p.with_suffix("").parts) for p in modules}
    require(loaded == expected, f"Mismatch between sources and replay: {loaded ^ expected}")
    require(replay.splitlines()[-1].startswith("PASS: "), "No kernel replay result")
    require(all(p.read_bytes() == data for p, data in snapshot.items()), "Inputs changed during run.")
    print(f"{num} signature/axiom checks.")
    print("\n".join(replay.splitlines()[-2:]))
    if args.record:
        out = Path("verification")
        out.mkdir(exist_ok=True)
        transcript = (lean + lake + "\nPinned dependency revisions checked\n" + "\n".join(revs)
                      + "\n\n$ lake build\n" + build
                      + "\n$ lake env lean Check.lean\n"
                      + f"Exit 0. {num} individual axiom reports in statements.txt\n"
                      + "\n$ lake env lean --run Replay.lean\n"
                      + "Exit 0. See replay.txt for all modules and theorem dependencies.\n"
                      + "\n".join(replay.splitlines()[-2:]) + "\n")
        sums = "".join(f"{hashlib.sha256(data).hexdigest()}  {p.as_posix()}\n"
                       for p, data in sorted(snapshot.items(), key=lambda x: x[0].as_posix()))
        for filename, text in [("build.txt", transcript), ("statements.txt", statements),
                               ("replay.txt", replay), ("inputs.sha256", sums)]:
            (out / filename).write_bytes(text.encode("utf8"))


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    main()
