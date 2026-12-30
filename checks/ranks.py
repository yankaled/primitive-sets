"""Certify the signs for H_j(s) = sum_{Omega(n)=j} n^(-s), j=1,2,3.

Run with Python 3. No external libraries. All decisions use rationals or
integers. The only floating-point calculation seeds an integer inequality.
Here Omega counts prime factors with multiplicity. The restricted calculation
retains just primes >= 5. The brackets use the separately proved monotonicity
of H_(j+1)/H_j. This file certifies endpoint signs, not monotonicity.
"""
from fractions import Fraction as F
from functools import lru_cache

N, M, SCALE = 32, 14, 10**12


@lru_cache(None)
def power(n, s):
    """Enclose n^(-s) by an exact check after raising to the denominator."""
    a, b = s.numerator, s.denominator
    q = int(SCALE * n**(-float(s)))
    if not q**b * n**a <= SCALE**b <= (q+1)**b * n**a:
        raise ArithmeticError('power estimate failed')
    return F(q, SCALE), F(q+1, SCALE)


def log_bounds(x):
    # Reduce x >= 1 to [1,2]. For y = (x-1)/(x+1) bound the remainder
    # of 2*atanh(y) by a geometric series beginning at degree 25.
    if x < 1:
        raise ArithmeticError('invalid log argument')
    if x > 2:
        a, b = log_bounds(F(2))
        c, d = log_bounds(x/2)
        return a+c, b+d
    y = (x-1)/(x+1)
    lo = 2*sum(y**i/i for i in range(1, 25, 2))
    return lo, lo + 2*y**25/(25*(1-y*y))


def log_zeta(s, j):
    # r = sj > 1. On each unit interval the trapezoid excess for f=x^-r
    # is integral_{0..1} u(1-u) f''(n+u)/2 du. From N to infinity the
    # excess lies between 0 and -f'(N)/8. Round outwards before taking log.
    r = s*j
    vals = [power(n, s) for n in range(2, N+1)]
    def approx(i):
        z = 1 + sum(pair[i]**j for pair in vals[:-1])
        return z + vals[-1][i]**j*(F(1,2) + N/(r-1) + i*r/(8*N))
    lo = F((SCALE*approx(0))//1, SCALE)
    hi = F((SCALE*approx(1))//1 + 1, SCALE)
    a = log_bounds(lo)[0]
    b = log_bounds(hi)[1]
    return F((SCALE*a)//1, SCALE), F((SCALE*b)//1 + 1, SCALE)


def mu(n):
    if n == 1:
        return 1
    d = next(d for d in range(2, n+1) if n % d == 0)
    return 0 if (n//d) % d == 0 else -mu(n//d)


def prime_sum(s, j, restricted):
    # Mobius inversion of the absolutely convergent log Euler product.
    # For m>M and r=sj>1, log zeta(mr) <= zeta(mr)-1 <= 3*2^(-m)
    # by the integral test from 2. Thus the tail is <= 3/(2^M*(M+1)).
    hi = F(3, 2**M*(M+1))
    lo = -hi
    for m in range(1, M+1):
        c = F(mu(m), m)
        if c:
            a, b = log_zeta(s, j*m)
            lo += min(c*a, c*b)
            hi += max(c*a, c*b)
    if restricted:
        for n in (2, 3):
            a, b = power(n, s)
            lo -= b**j
            hi -= a**j
    if lo <= 0:
        raise ArithmeticError('expected a positive prime sum')
    return lo, hi


def check(s, j, lower, upper, restricted=False):
    # The target is H_(j+1)-H_j. The stated bounds are in millionths.
    u = prime_sum(s, 1, restricted)
    v = prime_sum(s, 2, restricted)
    w = prime_sum(s, 3, restricted) if j == 2 else (0, 0)
    def ranks(i):
        a, b, c = u[i], v[i], w[i]
        return [1, a, (a*a+b)/2, (a**3+3*a*b+2*c)/6]
    lo, hi = ranks(0), ranks(1)
    if not (lower < 10**6*(lo[j+1]-hi[j]) <= 10**6*(hi[j+1]-lo[j]) < upper):
        raise ArithmeticError(f'failed at {s}, j={j}')
    domain = 'primes >= 5' if restricted else 'all primes'
    print(f'{domain}, s={s}: {lower} < 10^6*(H_{j+1}-H_{j}) < {upper}')


if __name__ == '__main__':
    check(F('1.053'), 1, -66000, -64000, restricted=True)
    check(F('1.053'), 2, 16000, 18000)
    check(F('1.06'), 2, -109000, -106000)
    check(F('1.14'), 1, 1500, 2200)
    check(F('1.141'), 1, -3700, -3000)
