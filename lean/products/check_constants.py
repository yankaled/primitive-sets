"""Check the strict rational estimates in the paper's small-prime table."""
from fractions import Fraction as F

s = b = F(0)
for p, u, v in [(2, 794, 794), (3, 694, 1753), (5, 585, 2702), (7, 523, 3626)]:
    assert p * u**3 > 1000**3
    b = F(p, p-1)*b + s/p
    s += F(u, 1000)
    assert s+b <= F(v, 1000)
    assert v**3 < p**2 * 1000**3
    print(f"p={p}  F(p) < {s+b} <= {v}/1000 < p^(2/3)")
