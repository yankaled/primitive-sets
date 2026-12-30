"""Exact rational checks for the uniform rough-layer bounds. Run with Python 3."""

from fractions import Fraction as F
from math import isqrt


def check(ok):
    if not ok:
        raise ArithmeticError("failed inequality")


def base_log(x):
    """Bounds log x for rational x in [1,2]."""
    check(1 <= x <= 2)
    a = (x - 1) / (x + 1)
    lo = 2 * sum(a**i / i for i in range(1, 24, 2))
    return lo, lo + 2 * a**25 / (25 * (1 - a * a))


def log_bounds(n):
    k = n.bit_length() - 1
    a, b = base_log(F(2))
    c, d = base_log(F(n, 2**k))
    return k * a + c, k * b + d


def main():
    N = 317
    primes = [n for n in range(2, N + 1) if all(n % d for d in range(2, isqrt(n) + 1))]
    lo = {p: log_bounds(p)[0] for p in primes}
    hi = {p: log_bounds(p)[1] for p in primes}
    U, V, K, b = F(".104"), F(".105"), F("2.32"), F("1.465")
    T = lo[N]
    check(1 / T**2 < U)
    check((2 * (1 + F(".15") / 2) ** 2) < K < 11)
    check((2 * (1 + F(".15")) - b) * T < T - hi[2])
    for r, m in zip(primes, primes[1:]):
        if m < 11:
            continue
        d = F(".138") if m == 11 else F(".15")
        check((2 * (1 + d) - b) * hi[m] < lo[r])
        lower = upper = F(0)
        for p in primes:
            if p < m:
                continue
            # Left limit at log p, followed by the value at log p.
            check(lower + (1 + d) * lo[m] >= hi[p])
            lower += lo[p] / p
            upper += hi[p] / p
            check(upper + (1 - U) * hi[m] <= lo[p])
        # Partial summation beyond 317.
        check(lower + (1 + d) * lo[m] >= hi[N] + 1 / T)
        check(upper + (1 - U) * hi[m] <= T - 1 / T)

    repeats = sum(K * hi[p] / (p * (p - K)) for p in primes if p >= 11)
    repeats += K * (1 + 1 / T) / (N - K)
    check(repeats < V * lo[11])

    def gap(x, e):
        return (1 - b / 2) * (x + 1) * (x + 1 + b) - (
            b * b / 12 + e * (x + 1 + b / 2)
        ) * (x + b)

    check(gap(0, U) > 0)
    # Coefficients of the quadratic in x-1.
    check(gap(1, U + V) > 0)
    check(gap(2, U + V) > gap(0, U + V))
    check(1 - b / 2 - U - V > 0)
    print("Uniform rough-layer bounds verified for prime m >= 11.")


if __name__ == "__main__":
    main()
