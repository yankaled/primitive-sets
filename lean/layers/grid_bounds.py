"""Check Whole.Grid.Arithmetic with Arb, independently of certify.py.

Use zeta directly at every node, including points near the pole.
Remove primes before exponentiation. The only proposed data read from
disk are the integer centers in GridData.lean.
"""
from pathlib import Path
import re
from flint import arb as R, arb_series as Series, ctx
ctx.prec = 384
ctx.cap = 129
scale = 10**46
err = R(3)/2**224
zero = R(0)

def mu(i):
    d, value = 2, 1
    while d*d <= i:
        if i%d == 0:
            i //= d
            if i%d == 0:
                return 0
            value *= -1
        d += 1
    return value if i == 1 else -value

terms = [()] + [[(j*i,mu(i),i) for i in range(1,224//j+1) if mu(i)] for j in range(1,129)]
heights = [u for v in (165,165,153,141,129,117,107,97,73) for u in (v,v+69)] + [255,360,310,465]

def centers():
    text = Path(__file__).with_name("GridData.lean").read_text()
    rows = re.findall(r"\| (\d+) =>\s*\[([\d,\s]+)\]",text)
    if len(rows)!=22 or [int(k) for k,_ in rows]!=list(range(22)):
        raise ValueError("unexpected table structure")
    table = [[int(x) for x in row.split(",")] for _,row in rows]
    if any(len(r)!=129 for r in table):
        raise ValueError("wrong ranks")
    return table

def bounds():
    sums = [Series([0]) for _ in heights]
    for i in range(-5880,85):
        t = (R(i)/14).exp()
        ctx.prec = 1024
        near = (1+t).zeta().log()
        ctx.prec = 384
        v = 1+t
        logs = [zero,near] + [(d*v).zeta().log() for d in range(2,225)]
        q = [zero] + [sum((logs[d]*m/i0 for d,m,i0 in col),zero) for col in terms[1:]]
        for p,ks in ((2,range(18)),(3,range(18,20)),(5,range(20,22))):
            r = (-v*R(p).log()).exp()
            rj = R(1)
            coefs = [zero]
            for j in range(1,129):
                rj *= r
                q[j] -= rj
                # Enclose both clipped powers max(0, q_j ± err) in one ball.
                coefs.append((q[j]+R(0,err)).max(zero)/j)
            poly = Series(coefs).exp()
            for k in ks:
                sums[k] += poly*(t/14 * (-R(heights[k])*t/100).exp())
    table = centers()
    gaps = []
    for k,y in enumerate(sums):
        for j in range(129):
            gap = abs(y[j]*scale - table[k][j])
            if not gap < 1:
                raise ArithmeticError(k,j,gap)
            gaps.append(gap)
    print("PASS 5965 nodes, 22 shifts, 2838 interval enclosures.")
    print("Maximum scaled deviation below",max(float(g.upper()) for g in gaps)+1e-12)
    print("All entries are within 10^(-46) of the listed centers.")

if __name__=="__main__":
    bounds()
