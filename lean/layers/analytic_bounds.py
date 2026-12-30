"""Rational checks for the constants in the analytic estimate of Lemma 6.
The analytic identities and Cauchy's integral formula are mathematical inputs.
"""
from fractions import Fraction as F
from large import check, log_bounds

rho = F(14, 5)
min_h, max_h = F(73, 100), F(465, 100)
sqrt2_hi = F(283, 200)
check(sqrt2_hi**2 > 2)
check(1 / (1 - rho / 3) == 15)
check(F(1, 2) + F(1, 3) + F(1, 5) < F(104, 100))

# The n=3 term is summed exactly. For n>=4 we use 1/a <= 1/2 and
# sum 1/n^2 <= 1/3. The unscaled double sum is at most 1/2.
double = log_bounds(15)[1] - rho / 3 + rho**2 / (6 * (1 - rho / 4))
check(double < F(62, 10))
logG = rho * (log_bounds(2)[1] + F(104, 100) + F(1, 2)) + double
check(logG < log_bounds(10**6)[0])

# Z=1+t-t(1+t)I. The integrals bounding |I|, |I'|, |I''| are 1, 1, 2.
Z1 = 1 + 3 + 2
Z2 = 2 + 2*3 + 2*2
# Each of the at most three excluded prime terms contributes at most one.
L1 = max_h + rho * (Z1 + 3) + 15 * rho**2 * sqrt2_hi + 2 * rho * 2
L2 = rho * (Z2 + Z1**2 + 3) + 2 * 15**2 * rho**2 * 3 * sqrt2_hi + 2 * 2**2 * rho * 3 * 2
check(L1 < 400 and L2 < 20000)
check(10**6 * (L1**2 + L2) < 2 * 10**11)

# For t>=1 use sum_{n>=3} n^{-2} <= 1/2.
check(rho / (2 * (1 - rho / 9)) < log_bounds(10)[0])
# Small-t remainder, large-t integral, and the two removable differences.
circle = (10**11 / (3 - rho) + 10 / min_h
          + 2 * 10**6 / (rho - 1) + 2 * 400 * 10**6 / (rho - 2))
check(circle < 10**13)

# G(2,0) >= (4/15)^2. The remaining product has log bounded by
# sum_{n>=3} 1/(n(n-2)) = 3/4. In particular G(2,0)<3 at m=3.
check(F(4, 15)**2 > F(1, 20))
check(F(3, 4) < log_bounds(3)[0])
print("Lemma 6 rational bounds passed for the analytic remainder and pole constants.")
