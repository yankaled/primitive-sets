"""Check Whole.Grid.Elementary and Whole.Grid.Arithmetic using integers.

Run python3 integer_grid.py for the full certificate, or pass --test to run
just the unit tests.  Only the standard library and GridData.lean are read.
No floating point operations, special-function libraries or stored node values
are used.  This is an external checker, not a proof term.

There are three binary scales.  Exponential weights need the highest precision
because exp(-420) multiplies high-rank coefficients as large as 10^120.  The
Euler transform needs >400 bits near s=1.  Once log zeta has been evaluated we
can reduce precision. Every change of scale rounds outwards. The final products
and sums are exact integers with denominator W*R.
"""

import argparse
from math import comb
from operator import mul
from pathlib import Path
import re


WB, ZB, RB = 896, 480, 272
W, Z, R = 1 << WB, 1 << ZB, 1 << RB
N, D, J = 400, 224, 128
ERR = 3 << (RB - 224)
SCALE = 10**46
FIRST, LAST, POLE = -5880, 84, -120 * 14
# Whole.Small.initial, then the long brackets for m = 3, 5, 7, in hundredths.
HEIGHTS = tuple(h for a in (165, 165, 153, 141, 129, 117, 107, 97)
                for h in (a, a + 69)) + (73, 142, 255, 360, 310, 465)
GROUPS = ((2, range(18)), (3, range(18, 20)), (5, range(20, 22)))


def check(ok, *args):
    if not ok:
        raise ArithmeticError(*args)


def ceildiv(a, b):
    return -((-a) // b)


def read_centers():
    text = Path(__file__).with_name("GridData.lean").read_text(encoding="utf8")
    header = "def scale : ℕ := 10^46\ndef row : ℕ → List ℕ"
    footer = "| _ => []\n\ndef center (k j : ℕ) := (row k)[j]?.getD 0"
    check(text.count(header) == text.count(footer) == 1, "GridData layout")
    body = text.split(header)[1].split(footer)[0]
    pat = re.compile(r"\s*\| (\d+) =>\s*\[([\d,\s]+)\]")
    table = []
    pos = 0
    for k in range(len(HEIGHTS)):
        row = pat.match(body, pos)
        check(row is not None and row[1] == str(k), "row label", k)
        data = [int(s) for s in row[2].split(",")]
        check(len(data) == J + 1, "row length", k)
        table.append(data)
        pos = row.end()
    check(not body[pos:].strip(), "trailing table data")
    return table


def exp_minus(lo, hi, b):
    """exp(-x) at scale S=2^b for lo <= S*x <= hi.  b=480 or 896.

    Form u=floor(lo/2^28)/S <= 2^-16, then evaluate the alternating
    Taylor polynomial in Horner form using floor after each multiplication
    and division. Its truncation error is <1 unit for degree b//16.
    Each floor costs <1 unit, attenuated by at most 2^-16 per further
    stage. Thus the initial total error is <3 units, including the tail.
    Squaring on [0,1] costs at most twice the preceding error plus 1 unit.
    The rounded argument expands back with error <2^28 units. Combining
    these gives a bound of 5*2^28 units since exp(-x) is 1-Lipschitz on
    x>=0. The other endpoint costs at most hi-lo additional units.
    """
    S = 1 << b
    check(0 <= lo <= hi and lo <= 4096 * S, "exp argument outside domain")
    if not hi:
        return S, S
    if lo >= b * S:  # exp(-b) <= 2^-b
        return 0, 1
    u = lo >> 28
    f = S
    if u:
        for k in range(b // 16, 0, -1):
            f = S - ((f * u) >> b) // k
        for _ in range(28):
            f = (f * f) >> b
    error = 5 << 28
    return max(0, f - error - (hi - lo)), min(S, f + error)


def node_time(i):
    """t=exp(i/14), enclosed at the weight scale."""
    n = abs(i) * W
    a, b = exp_minus(n // 14, ceildiv(n, 14), WB)
    if i > 0:
        return W * W // b, ceildiv(W * W, a)
    return a, b


def element(tlo, thi, h):
    """Whole.Grid.elem, with h in hundredths."""
    a, b = exp_minus(tlo * h // 100, ceildiv(thi * h, 100), WB)
    return tlo * a // (14 * W), ceildiv(thi * b, 14 * W)


def log_unit(a):
    """log(a/Z), Z<=a<=2Z. Use 2*atanh(z), z=(a-Z)/(a+Z)<=1/3.

    The downward errors for z and z^2 are <1 and <2 fixed-point units.
    Every odd power has downward error <=3 by induction, since
    3/9 + 2/3 + 1 <= 3. Division by the odd index costs <1 more.
    On reaching a zero power the exact tail before doubling is bounded
    by 3/(1-1/9)<4 units. This proves the upper bound below.
    """
    check(Z <= a <= 2 * Z, "log normalization")
    u = (a - Z) * Z // (a + Z)
    v = (u * u) >> ZB
    n = total = 0
    while u:
        total += u // (2 * n + 1)
        n += 1
        u = (u * v) >> ZB
    return 2 * total, 2 * total + 8 * (n + 1)


LN2 = log_unit(2 * Z)


def log_interval(lo, hi):
    """log([lo,hi]/Z). Use log(1+y)<=y twice.

    Normalizing lo to [1,2) loses less than one unit of log. Increasing
    the input from lo to hi increases log by at most (hi-lo)/lo.
    """
    check(0 < lo <= hi, "log domain")
    if lo < Z:
        # 1-1/x <= log x <= x-1. Do not clamp at 1. The lower Euler
        # endpoint for large s can lie below 1 even though zeta(s)>=1.
        return (Z * (lo - Z)) // lo, hi - Z
    k = lo.bit_length() - ZB - 1
    l, u = log_unit(lo >> k)
    return l + k * LN2[0], u + k * LN2[1] + 1 + ceildiv(Z * (hi - lo), lo)


# The Euler transform of the alternating Dirichlet series for eta(s) is
# sum_{j>=0} 2^(-1-j) sum_{r<=j} (-1)^r C(j,r) (r+1)^(-s).
# Integrating exp(-u)*(1-exp(-u))^j against u^(s-1)/Gamma(s) shows that
# each inner sum lies in [0,1], hence the tail after N terms is <=2^-N.
# Summing first over j<N gives exactly the signed numerators below.
def euler_data():
    rows, omitted = [], [0] * (D + 1)
    c = 1 << N
    for n in range(1, N + 1):
        c -= comb(N, n - 1)
        # n^(-d*v) <= 2^-240 for every omitted term, since v>=1.
        stop, power = 1, n
        while stop <= D and power < 1 << 240:
            stop += 1
            power *= n
        for d in range(stop, D + 1):
            omitted[d] += 1
        logs = log_interval(n * Z, n * Z)
        rows.append((n, c if n & 1 else -c, stop, logs))
    return rows, [(Z >> N) + count * (Z >> 240) for count in omitted]


EULER, ETA_TAIL = euler_data()


def log_zeta(tlo, thi, integers=False):
    """Enclose both Euler log endpoints at scale Z for 1<=d<=224.

    The inputs for t use scale W. The special integer evaluation skips
    d=1. The Euler-transform numerators are accumulated exactly, using a
    single rounded approximation to each power. Starting with a lower
    bound a/Z of width e units, repeated multiplication and flooring
    incurs at most d*(e+1) units at exponent d (all factors lie in [0,1]).
    All signed coefficients have magnitude <=1. The sum of these errors
    therefore bounds both sides, without any assumption about cancellation.
    """
    check(not integers or tlo == thi == 0, "integer mode")
    v0, v1 = W + tlo, W + thi
    sums = [0] + [EULER[0][1] * Z] * D
    errors = 0
    for n, coefficient, stop, (l, u) in EULER[1:]:
        if integers:
            a, b = Z // n, ceildiv(Z, n)
        else:
            a, b = exp_minus(v0 * l // W, ceildiv(v1 * u, W), ZB)
        if n == 2:
            two = (a, b)
        errors += b - a + 1
        p = a
        for d in range(1, stop):
            sums[d] += coefficient * p
            p = (p * a) >> ZB
    x = y = Z
    out = [(0, 0)] * (D + 1)
    for d in range(1, D + 1):
        # Denominator of zeta is 1-2*(2^(-v))^d.
        x = (x * two[0]) >> ZB
        y = ceildiv(y * two[1], Z)
        if d == 1 and integers:
            continue
        err = d * errors + ETA_TAIL[d]
        a = (sums[d] >> N) - err
        b = ceildiv(sums[d], 1 << N) + err
        check(a > 0 and Z > 2 * y, "zeta denominator", d)
        lo = a * Z // (Z - 2 * x)
        hi = ceildiv(b * Z, Z - 2 * y)
        out[d] = log_interval(lo, hi)
    return out


def moebius():
    """Invert the constant sequence 1 under divisor convolution."""
    mu = [0, 1] + [0] * (D - 1)
    for i in range(1, D + 1):
        for j in range(2 * i, D + 1, i):
            mu[j] -= mu[i]
    check(set(mu) <= {-1, 0, 1}, "Moebius sieve")
    return mu


MU = moebius()
TERMS = [None] + [[(d, d // j, MU[d // j]) for d in range(j, D + 1, j)
                   if MU[d // j]] for j in range(1, J + 1)]


def widen(logs, pole_upper=0):
    """Include one additional full log interval width on each side.

    If [a,b] encloses lowerLog and lowerLog+logGap in Elementary.lean,
    then [a-(b-a),b+(b-a)] includes lowerLog +/- logGap. Applying
    the signed Moebius sum to these intervals automatically charges
    the width with absolute coefficients, as in mobRadius.

    At x<=-120 the k>=2 entries use the integer log and an extra
    3*k*exp(-120) on both sides, as in Whole.Grid.poleRadius. The pole
    (k=1) is inserted separately in the first clipped power.
    """
    out = [(0, 0)]
    for d in range(1, D + 1):
        a, b = logs[d]
        allowance = b - a + (3 * d * pole_upper if d >= 2 else 0)
        out.append((a - allowance, b + allowance))
    return out


def mobius(logs):
    """Whole.Grid.mobSum, reducing the log intervals from Z to R."""
    lo, hi = [0], [0]
    for col in TERMS[1:]:
        l = u = 0
        for d, k, sign in col:
            a, b = logs[d]
            if sign < 0:
                a, b = -b, -a
            l += a // k
            u += ceildiv(b, k)
        lo.append(l // (Z // R))
        hi.append(ceildiv(u, Z // R))
    return lo, hi


def excluded(q, tlo, thi):
    """Subtract 2, then 3, then 5 before clipping. Never use a clipped
    power sum for the next cutoff. Inputs tlo,thi use the weight scale.
    """
    lo, hi = q
    for p, indices in GROUPS:
        ll, uu = EULER[p - 1][3]
        a, b = exp_minus((W + tlo) * ll // W, ceildiv((W + thi) * uu, W), ZB)
        a, b = a // (Z // R), ceildiv(b, Z // R)
        x = y = R
        for j in range(1, J + 1):
            x = (x * a) >> RB
            y = ceildiv(y * b, R)
            lo[j] -= y
            hi[j] -= x
        yield indices, lo[1:], hi[1:]


def pole_groups():
    """A common enclosure for all nodes x<=-120, except the linear -x.

    Uniformly allow 0<=t<=exp(-120) for excluded prime powers. At d=1
    use -x +/- t, with exp(-120) as a uniform upper endpoint for t.
    The additive -x is inserted later, before applying the cutoff.
    """
    bound = node_time(POLE)[1]
    logs = widen(log_zeta(0, 0, True), ceildiv(bound, W // Z))
    e = ceildiv(bound, W // Z)
    logs[1] = -e, e
    return list(excluded(mobius(logs), 0, bound))


DIVISORS = tuple(j * R for j in range(1, J + 1))


def series(q, upper):
    """Whole.Grid.series by its defining recurrence.

    q[a] is clipped and nonnegative. All products are exact, and the
    accumulated numerator is rounded just once per rank. Monotonicity
    gives a lower or upper bound by induction, including rank zero.
    """
    y = [R]
    for divisor in DIVISORS:
        num = sum(map(mul, q, reversed(y)))
        y.append((num + divisor - 1) // divisor if upper else num // divisor)
    return y


def clipped(i, base):
    if i <= POLE:
        groups = base
    else:
        tlo, thi = node_time(i)
        groups = excluded(mobius(widen(log_zeta(tlo, thi))), tlo, thi)
    for indices, l, u in groups:
        if i <= POLE:
            l, u = l.copy(), u.copy()
            l[0] += (-i * R) // 14
            u[0] += ceildiv(-i * R, 14)
        # max(0,q-radius) and max(0,q+radius) use separate endpoints.
        yield indices, [max(0, x - ERR) for x in l], [max(0, x + ERR) for x in u]


def accumulate(first, last, base, report=False):
    lower = [[0] * (J + 1) for _ in HEIGHTS]
    upper = [[0] * (J + 1) for _ in HEIGHTS]
    for i in range(first, last + 1):
        if report and (i - first) % 500 == 0:
            print("Evaluating node", i, flush=True)
        tlo, thi = node_time(i)
        for indices, l, u in clipped(i, base):
            low, high = series(l, False), series(u, True)
            for k in indices:
                el, eu = element(tlo, thi, HEIGHTS[k])
                a, b = lower[k], upper[k]
                for j in range(J + 1):
                    a[j] += el * low[j]
                    b[j] += eu * high[j]
    return lower, upper


def verify(table, lower, upper):
    """Cross-multiply both inequalities of Grid.Within and Grid.Certified."""
    den = W * R
    worst = (0, 0, 0)
    widest = (0, 0, 0)
    for k, row in enumerate(table):
        for j, c in enumerate(row):
            a, b = SCALE * lower[k][j], SCALE * upper[k][j]
            check((c - 1) * den <= a <= b <= (c + 1) * den,
                  "failed enclosure", k, j, (a - c * den) // den, (b - c * den) // den)
            worst = max(worst, (max(c * den - a, b - c * den), k, j))
            widest = max(widest, (b - a, k, j))
    return worst, widest


def selftest():
    check(len(read_centers()) == 22, "row count")
    check(node_time(0) == (W, W), "exp(0)")
    l, h = exp_minus(*LN2, ZB)
    check(l <= Z // 2 <= h and h - l < 1 << 40, "exp(-log(2))")
    for i in (1, 14, LAST):
        a, b = node_time(i)
        c, d = node_time(-i)
        check(a * c <= W * W <= b * d, "inverse time", i)
    for n in (1, 2, 3, 7, 37, 400):
        log = log_interval(n * Z, n * Z)
        l, h = exp_minus(*log, ZB)
        check(n * l <= Z <= n * h, "integer reciprocals", n)
    for n, (_, c, _, _) in enumerate(EULER):
        exact = sum(comb(j, n) << (N - 1 - j) for j in range(n, N))
        check(c == (-1)**n * exact, "Euler transform", n)
    check(MU[:11] == [0, 1, -1, -1, 0, -1, 1, -1, 0, 0, 1], "Moebius values")
    for ul in (False, True):
        check(series([2 * R] * J, ul) == [(j + 1) * R for j in range(J + 1)],
              "generating function (1-z)^(-2)")
    # Integral test for zeta at small integers, independent of Euler transform.
    integer = log_zeta(0, 0, True)
    # At s > 401 the first omitted Euler mass dominates eta's denominator
    # correction. The log of the lower Euler endpoint must be allowed < 0.
    large = log_zeta(420 * W, 420 * W)[1]
    check(large[0] < 0 < large[1], "unclipped Euler interval at s=421")
    for d in (2, 3, 4, 7, 10):
        a = sum(Z // n**d for n in range(1, 101))
        b = a + 100 + ceildiv(Z, (d - 1) * 100**(d - 1))
        l, h = log_interval(a, b)
        check(l <= integer[d][0] <= integer[d][1] <= h, "integer zeta", d)
    pole = pole_groups()
    exact = excluded(mobius(log_zeta(*node_time(POLE))), *node_time(POLE))
    for (ix, lo, hi), (iy, x, y) in zip(clipped(POLE, pole), exact, strict=True):
        check(ix == iy, "group order")
        for j in range(J):
            check(lo[j] <= max(0, x[j] - ERR) <= max(0, y[j] + ERR) <= hi[j],
                  "pole boundary", j)
    for i in (FIRST, POLE + 1, 0, LAST):
        for _, l, u in clipped(i, pole):
            check(all(0 <= a <= b for a, b in zip(l, u, strict=True)), "clipping", i)
    print("PASS integer kernel tests", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--test", action="store_true", help="run only unit tests")
    parser.add_argument("--progress", action="store_true", help="show periodic node counts")
    args = parser.parse_args()
    selftest()
    if args.test:
        return
    table = read_centers()
    lower, upper = accumulate(FIRST, LAST, pole_groups(), args.progress)
    worst, widest = verify(table, lower, upper)
    print("PASS Whole.Grid.Elementary and Whole.Grid.Arithmetic:", LAST - FIRST + 1, "nodes,",
          len(HEIGHTS), "shifts,", len(HEIGHTS) * (J + 1), "pairs of clipped endpoint bounds.")
    for label, (num, row, rank) in (("Maximum scaled deviation", worst),
                                  ("Maximum scaled interval width", widest)):
        units = ceildiv(num * 10**15, W * R)
        print(label, "<=", f"{units // 10**15}.{units % 10**15:015d}",
              "at row", row, "rank", rank)


if __name__ == "__main__":
    main()
