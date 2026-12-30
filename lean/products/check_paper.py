"""Check the current Lean files against a fresh build or a saved verify.py log."""
from pathlib import Path
import argparse
import hashlib
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
PAPER = {"KPrim.Paper." + n for n in ("theorem1", "corollary2", "lemma3", "lemma4")}


PAPER |= {"KPrim.shifted_" + n for n in ("cutoff", "required", "ordinary_iff", "strong_iff", "one_fails")}


def hashes(log):
    return {name: h for h, name in
            re.findall(r"^([0-9a-f]{64}) (\w+\.lean)$", log, re.M)}


def check(log):
    if "Lean (version 4.34.1," not in log:
        raise ValueError("Expected Lean 4.34.1")
    sources = {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
               for p in ROOT.glob("*.lean")}
    released = hashes((ROOT / "release-verification.txt").read_text())
    if len(released) != 16 or set(sources) != set(released) | {"PaperAudit.lean", "ShiftedBase.lean", "ShiftedLower.lean", "ShiftedAudit.lean"}:
        raise ValueError("Unexpected list of Lean files")
    if any(sources[n] != h for n, h in released.items()):
        raise ValueError("A source differs from the v1.0.0 verification record")
    if hashes(log) != sources:
        raise ValueError("Source hashes in the verification log differ from the files")
    replay = set(re.findall(r"^replaying (\w+)$", log, re.M))
    if replay != {Path(n).stem for n in sources} or not log.rstrip().endswith(
            "All 20 modules passed compilation and kernel replay."):
        raise ValueError("Incomplete kernel replay")
    reports = re.findall(r"'([\w.]+)' depends on axioms:\s*\[([^\]]*)\]", log)
    for name, names in reports:
        extra = {s.strip() for s in names.split(",")} - STANDARD
        if extra:
            raise ValueError(f"Unexpected axioms in {name}: {extra}")
    missing = PAPER - {n for n, _ in reports}
    if missing:
        raise ValueError(f"Missing axiom reports: {missing}")
    print("PASS   16 original Lean sources match the release record.")
    print("PASS   20 source hashes and kernel replay entries match the project.")
    print(f"PASS   All nine audited results appear in the {len(reports)} axiom reports.")
    print("PASS   Only propext, Classical.choice and Quot.sound occur.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--log", type=Path, help="inspect a saved log without rebuilding")
    args = parser.parse_args()
    if args.log:
        check(args.log.read_text())
    else:
        with subprocess.Popen([sys.executable, "verify.py"], cwd=ROOT,
                              stdout=subprocess.PIPE, text=True) as proc:
            lines = []
            for line in proc.stdout:
                print(line, end="", flush=True)
                lines.append(line)
            if proc.wait():
                raise SystemExit(proc.returncode)
        check("".join(lines))
