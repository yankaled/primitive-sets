"""Rough rank certificates. Requires python-flint 0.9.0."""

from flint import arb as R, arb_series as Series, ctx
from math import isqrt
from functools import cache

J, B, K = 128, 224, 14
ctx.prec, ctx.cap = 384, J + 1


def check(b, *detail):
    if not b:
        raise ArithmeticError(detail)


@cache
def mu(n):
    if n == 1:
        return 1
    p = next(j for j in range(2, n + 1) if n % j == 0)
    return 0 if n % (p * p) == 0 else -mu(n // p)


def sym(b):
    return R(0, b)


def bands(m):
    """Shifts in Lemma 6, indexed by ell until the last common bracket."""
    if m == 3:
        return [
            (R(u) / 100, R(u + 69) / 100)
            for u in (165, 165, 153, 141, 129, 117, 107, 97, 73)
        ]
    if m == 5:
        return [(R("2.55"), R("3.6"))]
    if m == 7:
        return [(R("3.10"), R("4.65"))]


@cache
def at_pole():
    """Enclose log zeta(j*(1+t)) for 0<t<exp(-120), j>=2."""
    eta = R(-120).exp()
    return [R(0), R(0)] + [
        R(j).zeta().log() + sym(3 * j * eta) for j in range(2, B + 1)
    ]


def rank_series(x, t):
    """Form the all-prime Euler product to degree J, with t=exp(x)."""
    if x < -120:
        logs = at_pole().copy()
        logs[1] = -x + sym(t)
    else:
        logs = [R(0)] + [(j * (1 + t)).zeta().log() for j in range(1, B + 1)]
    powers = [R(0)]
    for j in range(1, J + 1):
        # The sum of absolute errors from omitted multiples is <= 3*2^(-B).
        val = sym(R(3) / 2**B)
        for i in range(1, B // j + 1):
            a = mu(i)
            if a:
                val += logs[i * j] * a / i
        powers.append(val / j)
    return Series(powers).exp()


def integrate(ms):
    """Enclose all the grid sums simultaneously and check strict inequalities."""
    check(ms == [3, 5, 7], "cutoffs must be in prime order")
    targets = {m: [u for pair in bands(m) for u in pair] for m in ms}
    sums = {m: [Series([0]) for h in targets[m]] for m in ms}
    lg = {p: R(p).log() for p in (2, 3, 5)}
    for i in range(-420 * K, 6 * K + 1):
        x = R(i) / K
        t = x.exp()
        a = rank_series(x, t)
        for p, m in zip((2, 3, 5), ms):
            # Remove exactly the Euler factor at p to pass to the next cutoff.
            a *= Series([1, -(-lg[p] * (1 + t)).exp()])
            for k, h in enumerate(targets[m]):
                sums[m][k] += a * ((-h * t).exp() * t / K)
    # Infinite grid relative error, then the two absolute tail errors.
    check(12 / (R(2) * R.pi() * R("1.4") * K).expm1() < R("1e-52"))
    check(2 ** (J + 2) * R(-210).exp() < R("1e-52"))
    check(3 * (-R(".73") * R(6).exp()).exp() < R("1e-52"))
    for m in ms:
        U = []
        for y in sums[m]:
            # Widen finite sum Y using |Y-U| <= 1e-52 U + 2e-52.
            U.append([y[j] + sym(R("1e-51") * (1 + abs(y[j]))) for j in range(J + 1)])
        for i, (l, u) in enumerate(bands(m)):
            low, high = U[2 * i : 2 * i + 2]
            if m == 3 and i < 8:
                check(low[i + 1] > R(".5") + R("1e-30"), m, i, "lower limit")
                check(high[i] < R(".5") - R("1e-30"), m, i, "upper limit")
                for j in range(i + 2, J + 1):
                    check(low[i + 1] > low[j], m, i, j, "low")
                for j in range(i + 1, J + 1):
                    check(high[i] < high[j], m, i, j, "high")
            else:
                for j in range(i + 1, J + 1):
                    check(low[j] < low[j - 1], m, i, j, "dec", low[j] - low[j - 1])
                    check(high[j] > high[j - 1], m, i, j, "inc", high[j] - high[j - 1])
        print(f"m={m}: finite layer tests passed through rank {J}.", flush=True)


def tail_checks():
    # Enclose the three coefficients X_m via a direct sum and integral test.
    N = 10000
    primes = [p for p in range(2, N + 1) if all(p % i for i in range(2, isqrt(p) + 1))]
    for m, lo, hi in [(3, 81, 84), (5, 300, 304), (7, 407, 411)]:
        v = R.const_euler() + sum(R(p).log() / (p - 1) for p in primes if p < m)
        v -= sum(R(p).log() / ((p - 1) * (p - 2)) for p in primes if p >= m)
        tail = 2 * (1 + R(N).log()) / N
        check(2 * (v - tail) > R(lo) / 100 and 2 * v < R(hi) / 100, m, "tail")
        l, h = bands(m)[-1]
        check(2 * (v - tail) - l > R(".07") and h - 2 * v > R(".07"))
        for l, h in bands(m):
            r = {3: 2, 5: 3, 7: 5}[m]
            check(0 < l and l < h and h - l < R(r).log())
    rho = R("2.8")
    check(10**13 * (1 + rho) * rho ** (-129) < R(".07") / 20 * R(2) ** (-130))
    print("All three coefficient bounds and shift widths passed.")


if __name__ == "__main__":
    tail_checks()
    integrate([3, 5, 7])
