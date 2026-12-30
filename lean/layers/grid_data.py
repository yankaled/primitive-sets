"""Reproduce GridData.lean, including the check against each Arb enclosure."""
from pathlib import Path
from certify import R, Series, J, K, bands, rank_series, check
import argparse

SCALE = 10**46
OUT = Path(__file__).with_name("GridData.lean")

def generate():
    targets = {m: [u for pair in bands(m) for u in pair] for m in (3,5,7)}
    sums = {m: [Series([0]) for _ in row] for m,row in targets.items()}
    lg = {p: R(p).log() for p in (2, 3, 5)}
    for i in range(-420*K, 6*K+1):
        x = R(i)/K
        t = x.exp()
        a = rank_series(x, t)
        for p, m in zip((2, 3, 5), (3, 5, 7)):
            a *= Series([1, -(-lg[p]*(1+t)).exp()])
            for k, h in enumerate(targets[m]):
                sums[m][k] += a * ((-h*t).exp() * t/K)
    header = """import Layers

/-! Nearest integers to the scaled finite grid estimates for Lemma 6.
The script grid_data.py checks the enclosures with Arb. -/
namespace Whole.Grid

def scale : ℕ := 10^46
def row : ℕ → List ℕ"""
    lines = [header]
    for k,y in enumerate(y for vs in sums.values() for y in vs):
        row = []
        for j in range(J+1):
            v = y[j]*SCALE
            c = int((v.mid()+R(1)/2).floor().unique_fmpz())
            check(0 <= c <= 2*SCALE and abs(v-c) < 1, "bad enclosure",k,j,v,c)
            row.append(str(c))
        lines.append(f"  | {k} =>\n    [" + ",\n     ".join(", ".join(row[i:i+3])
                     for i in range(0,J+1,3)) + "]")
    lines += ["  | _ => []", "", "def center (k j : ℕ) := (row k)[j]?.getD 0", "", "end Whole.Grid", ""]
    return "\n".join(lines)

if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true",help="regenerate instead of verifying the existing table")
    args=p.parse_args()
    source=generate()
    if args.write:
        OUT.write_text(source)
    check(OUT.read_text()==source, "GridData.lean differs from recomputation")
    print("PASS 22 shifts x 129 ranks, scaled absolute error below 1 at scale 10^46.")

