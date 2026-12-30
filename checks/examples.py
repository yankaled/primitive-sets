"""Certify sample crossings for the prime and semiprime sums. Python 3 only.

For w(n)=n^(-s)/(log n+h), h>0, the number enclosed is
    h*(sum_{Omega(n)=2} w(n) - sum_p w(p)).
The rank reduction and uniqueness of a crossing are proved separately.
Every interval below is outward rounded. Calculations use integers in units
of 1/S, except when using Python Decimal's correctly rounded exp and ln.
"""
from decimal import Decimal as D, Context, ROUND_FLOOR, ROUND_CEILING, getcontext
from functools import lru_cache

S = 10**18
N = 32                      # start of Euler--Maclaurin tails
J = 24                      # largest multiple of s used for zeta
K, T = 20, 22               # Simpson step 1/K, truncate at T
getcontext().prec = 40
down = Context(prec=40, rounding=ROUND_FLOOR)
up = Context(prec=40, rounding=ROUND_CEILING)


def ceildiv(a, b):
    return -((-a)//b)


def decay(a, b, n=None):
    """Enclose n^(-a/b), with n omitted meaning exp(-a/b)."""
    x = down.divide(D(a), D(b))
    y = up.divide(D(a), D(b))
    if n is not None:
        z = D(n).ln()
        x = down.multiply(x, z.next_minus())
        y = up.multiply(y, z.next_plus())
    # Decimal exp and ln use nearest rounding. Widen by a neighbour.
    lo = y.copy_negate().exp().next_minus()
    hi = x.copy_negate().exp().next_plus()
    return int(down.multiply(lo, S)), int(up.multiply(hi, S))+1


def mul(x, y):
    """Nonnegative interval multiplication."""
    return x[0]*y[0]//S, ceildiv(x[1]*y[1], S)


def log_zeta(vals, a, b):
    # r=a/b. vals contains n^(-r), 2 <= n <= N. Euler--Maclaurin
    # through B4 gives tail from N equal to N^(-r) times
    #   C - E + R, C=N/(r-1)+1/2+r/(12N), E=r(r+1)(r+2)/(720 N^3).
    # |R| <= E since |B4({x})| <= 1/30 and the integral of the fourth
    # derivative of x^(-r) from N is r(r+1)(r+2)N^(-r-3).
    # Sum through N and use C-1 for its remaining coefficient.
    den = 12*N*b*(a-b)
    num = 12*N*N*b*b - den//2 + a*(a-b)
    loss = ceildiv(S*a*(a+b)*(a+2*b), 360*(N*b)**3)
    left, right = S*num//den - loss, ceildiv(S*num, den)
    left = max(0, left)  # all terms in the remaining tail are positive
    lo = S + sum(v[0] for v in vals) + vals[-1][0]*left//S
    hi = S + sum(v[1] for v in vals) + ceildiv(vals[-1][1]*right, S)
    # log has derivative <= 1 on [1,infinity).
    u = down.divide(D(lo), D(S))
    if up.divide(D(lo), D(S)) != u:
        raise ArithmeticError('inexact log argument')
    t = D(u).ln()
    return int(down.multiply(t.next_minus(), S)), int(up.multiply(t.next_plus(), S))+1+hi-lo


@lru_cache(None)
def mu(n):
    if n == 1:
        return 1
    p = next(p for p in range(2, n+1) if n % p == 0)
    return 0 if n % (p*p) == 0 else -mu(n//p)


def prime_sum(logs, j):
    # Mobius inversion P(jr)=sum_m mu(m)/m log zeta(mjr), r>1.
    # log zeta(mjr) <= 3*2^(-mj) for mj>J by the integral test.
    mmax = J//j
    hi = ceildiv(3*S, (mmax+1)*(2**j-1)*2**(mmax*j))
    lo = -hi
    for m in range(1, mmax+1):
        if mu(m):
            l, u = logs[j*m]
            if mu(m) < 0:
                l, u = -u, -l
            lo += l//m
            hi += ceildiv(u, m)
    if lo < 0:
        raise ArithmeticError('prime sum not separated from zero')
    return lo, hi


def difference(bases, a, b):
    # H_2(r) = (P(r)^2+P(2r))/2, r=a/b.
    logs = {}
    vals = bases
    for j in range(1, J+1):
        if j > 1:
            vals = [mul(x, y) for x, y in zip(vals, bases)]
        if mu(j) or (j % 2 == 0 and mu(j//2)):
            logs[j] = log_zeta(vals, a*j, b)
    p = prime_sum(logs, 1)
    q = prime_sum(logs, 2)
    sq = mul(p, p)
    return (sq[0]+q[0])//2-p[1], ceildiv(sq[1]+q[1], 2)-p[0]


def certify(s, h):
    """Arguments s and h are given in hundredths."""
    if s <= 100 or h <= 0:
        raise ValueError('need s>1 and h>0')
    # Integrate exp(-u)*(H_2-H_1)(s+u/h) by Simpson on [0,T].
    bases = [decay(s, 100, n) for n in range(2, N+1)]
    steps = [decay(100, K*h, n) for n in range(2, N+1)]
    wt, step = (S, S), decay(1, K)
    lo = hi = 0
    for i in range(K*T+1):
        a, b = s*K*h+10000*i, 100*K*h
        x, y = difference(bases, a, b)
        c = 1 if i in (0, K*T) else 4 if i % 2 else 2
        lo += c*min(wt[0]*x, wt[1]*x)
        hi += c*max(wt[0]*y, wt[1]*y)
        bases = [mul(x, y) for x, y in zip(bases, steps)]
        wt = mul(wt, step)
    lo, hi = lo//(3*K*S), ceildiv(hi, 3*K*S)

    # In this explanation s,h use their actual values, not hundredths.
    # A single exponential exp(-alpha*u), alpha=1+log(n)/h, has Simpson
    # relative excess x*(2+cosh x)/(3*sinh x)-1 with x=alpha/K on every
    # pair of intervals. It lies in [0,x^4/180]. Indeed x*(2+cosh x)
    # -3*sinh x has coefficients (2j-2)/(2j+1)! at x^(2j+1), j>=2,
    # bounded termwise by those of x^4*sinh(x)/60.
    # Hence total absolute error <= sum_{n>=2} n^(-s)*alpha^3/(180*K^4)
    # since the two ranks are disjoint. For sh>=3 this summand decreases,
    # so use the integral from 1. Also bound the discarded integral from T
    # by exp(-T)/(s-1).
    if s*h < 30000 or (K*T) % 2:
        raise ArithmeticError('invalid quadrature conditions')
    d = s-100
    z = h*d
    moment = z**3 + 3*10000*z*z + 6*10000**2*z + 6*10000**3
    error = ceildiv(100*S*moment, d*z**3*180*K**4) + ceildiv(100*decay(T,1)[1], d)
    return lo-error, hi+error


if __name__ == '__main__':
    for s, left in [(106,649), (108,1042), (110,1837), (113,8944)]:
        for h in (left, left+1):
            lo, hi = certify(s,h)
            if not (lo <= hi and (hi < 0 if h == left else lo > 0)):
                raise ArithmeticError((s, h, lo, hi))
            print(f's={D(s)/100}, h={D(h)/100}: '
                  f'{lo} <= 10^18*h*(semiprimes-primes) <= {hi}')
