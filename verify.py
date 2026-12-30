#!/usr/bin/env python3
"""Check the combined distribution. The default run is offline and reads saved Lean reports."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
LEAN = ROOT / "lean"
LAYERS = LEAN / "layers"
PRODUCTS = LEAN / "products"
TRANSLATED = LEAN / "translated"
PY = (sys.executable, "-B")


def need(ok, message):
    if not ok:
        raise SystemExit(message)


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def checksums(directory):
    rows = (directory / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
    files = set()
    for row in rows:
        sha, name = row.split("  ", 1)
        file = directory / name
        need(name not in files and file.is_file() and digest(file) == sha, "Checksum error in " + name)
        files.add(name)
    print("PASS", len(rows), "file hashes in", directory.name, flush=True)
    return files


def check_sources(files):
    count = 0
    for project, total, version, rev in (
            (LAYERS, 431, "4.29.0", "8a178386ffc0f5fef0b77738bb5449d50efeea95"),
            (TRANSLATED, 166, "4.29.0", "8a178386ffc0f5fef0b77738bb5449d50efeea95"),
            (PRODUCTS, 20, "4.34.1", "d13f23b723b8a846827a245b89c10fc7d3f11612")):
        need((project/"lean-toolchain").read_text().strip() == "leanprover/lean4:v" + version,
             "Unexpected toolchain in " + project.name)
        lake = (project/"lakefile.toml").read_text()
        need('rev = "' + rev + '"' in lake, "Unexpected revision in " + project.name)
        lock = project/"lake-manifest.json"
        if lock.exists():
            packages = json.loads(lock.read_text())["packages"]
            need(any(p["name"] == "mathlib" and p["rev"] == rev for p in packages), "Unexpected mathlib lock")
        sources = [p for p in project.rglob("*.lean") if ".lake" not in p.parts and ".git" not in p.parts]
        need(len(sources) == total, "Unexpected source count in " + project.name)
        if project != TRANSLATED:
            roots = json.loads(lake.split("roots = ", 1)[1])
            need(len(roots) == total and set(roots) == {p.stem for p in sources}, "Unexpected Lake roots")
        for src in sources:
            need(src.relative_to(ROOT).as_posix() in files, "Unlisted source " + str(src))
        count += total
    print("PASS", count, "Lean sources and toolchain pins", flush=True)


def check_layers():
    spec = importlib.util.spec_from_file_location("layer_checks", LAYERS/"verify.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    mod.check_hashes()
    names = mod.modules()
    for name in names:
        mod.scan(name)
    reports = (LAYERS/"verification.txt").read_text() + "\n" + (LAYERS/"extension.txt").read_text()
    expected = {m: digest(LAYERS/(m+".lean")) for m in names}
    got = re.findall(r"^PASS (\w+) ([0-9a-f]{64})$", reports, re.M)
    need(len(got) == len(names) and dict(got) == expected, "Layer source hashes differ from recorded checks")
    for name in mod.REPORTS:
        block = reports.split("\n" + name + ".lean\n", 1)[1]
        block = re.split(r"\n(?:Audit|DependencyReport|ExtensionAudit|OrdinaryAudit)\.lean\n", block)[0]
        print(mod.audit(name, block), flush=True)
    print("PASS", len(names), "layer source hashes and certificate structure", flush=True)


def check_records():
    files = checksums(ROOT)
    check_sources(files)
    check_layers()
    checksums(TRANSLATED)
    txt = subprocess.check_output([*PY, "check_draft.py", "--logs-only"], cwd=TRANSLATED, text=True)
    reports = [int(n) for n in re.findall(r"\((\d+) axiom reports?\)", txt)]
    need(len(reports) == 43, "Incomplete translated-sum reports")
    print("PASS", len(reports), "translated-sum logs with", sum(reports), "axiom reports", flush=True)
    subprocess.run([*PY, "check_paper.py", "--log", "verification.txt"], cwd=PRODUCTS, check=True)
    print("PASS saved Lean reports. The offline check does not compile Lean.", flush=True)


def testing(folder, *args):
    result = subprocess.run([*PY, *args], cwd=folder, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    if result.returncode:
        raise SystemExit(result.stdout + "\nFailed " + " ".join(args))
    print("PASS", folder.name + "/" + " ".join(args), flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--grid", action="store_true", help="also run the full integer grid and the independent Arb checks")
    ap.add_argument("--rebuild", action="store_true", help="also recompile all Lean proofs with installed dependencies")
    args = ap.parse_args()
    check_records()
    for test in ("verify.py", "check_cutoff.py", "ranks.py", "examples.py"):
        testing(ROOT/"checks", test)
    testing(PRODUCTS, "check_constants.py")
    if args.grid:
        for script in ("integer_grid.py", "large.py", "analytic_bounds.py", "certify.py", "grid_data.py", "grid_bounds.py"):
            testing(LAYERS, script)
    else:
        testing(LAYERS, "integer_grid.py", "--test")
    if args.rebuild:
        for project, command in [
            (PRODUCTS, ["lake", "env", *PY, "check_paper.py"]),
            (TRANSLATED, ["lake", "env", *PY, "check_draft.py", "--jobs", "1"]),
            (LAYERS, [*PY, "verify.py", "--jobs", "1"])]:
            subprocess.run(command, cwd=project, check=True)
        print("PASS fresh build of all three Lean projects")
    print("All requested checks passed.")


if __name__ == "__main__":
    main()
