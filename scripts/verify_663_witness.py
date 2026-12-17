#!/usr/bin/env python3
"""Finite checks for the growing-window counterexample to Erdős #663.

The accompanying note proves limsup = infinity even for C = 30, and liminf = 0.
The code checks instances and numerical premises, not limits or the fixed-k problem.
Run with Python >= 3.9. JSON goes to stdout only after every check succeeds.
"""

import json
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from itertools import count
from math import ceil, factorial, isqrt, prod


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def enclosure(value):
    """Enclose a correctly rounded Decimal.ln or Decimal.exp by its neighbours."""
    return F(value.next_minus()), F(value.next_plus())


def log_bounds(value):
    return enclosure(D(value).ln())


def floor_between(lo, hi):
    check(0 <= lo <= hi and int(lo) == int(hi), "floor unresolved")
    return int(lo)


def witness_length(log_lo, log_hi):
    # The input endpoints are Decimals bracketing log n, for n >= 3.
    den_lo = log_bounds(log_lo)[0]
    den_hi = log_bounds(log_hi)[1]
    check(0 < den_lo <= den_hi, "log log n")
    return max(2, floor_between(30 * F(log_lo) / den_hi, 30 * F(log_hi) / den_lo))


def prime(p):
    return p >= 2 and all(p % j for j in range(2, isqrt(p) + 1))


def window(n, k):
    return prod(range(n + 1, n + k + 1))


def missing(n, k):
    product = window(n, k)
    return next(p for p in count(2) if prime(p) and product % p)


def full_set(primes, m):
    """Scan one period of the restricted coordinates, then include every lift."""
    modulus = prod(primes)
    big = [p for p in primes if p > 2 * m]
    period = prod(big)
    residues = [a for a in range(period) if all(1 <= a % p <= m for p in big)]
    check(len(residues) == m ** len(big), "restricted CRT count")
    points = [b + a for b in range(0, modulus, period) for a in residues]
    check(len(points) == prod(p if p <= 2 * m else m for p in primes), "full count")
    check(0 <= points[0] and points[-1] < modulus, "range")
    check(all(a < b for a, b in zip(points, points[1:])), "sorted and distinct")
    return modulus, points


def parity_test(y, m, expected_n, expected_q):
    primes = [p for p in range(2, y + 1) if prime(p)]
    modulus, points = full_set(primes, m)
    length = floor_between(*enclosure((D(y) / 10).exp()))
    size = len(points)
    check(length > m >= 2 and size >= 4 * length, "packing hypotheses")
    blocks = [{}, {}]
    counts = [0, 0]
    for a in points:
        j = a // length
        counts[j % 2] += 1
        blocks[j % 2].setdefault(j, a)
    winner = int(counts[1] > counts[0])
    reps = list(blocks[winner].values())
    t = len(reps)
    check(t >= 2 and 2 * t * length >= size, "parity capacity")
    gaps = [(b - a, a, b) for a, b in zip(reps, reps[1:])]
    check(sum(d for d, _, _ in gaps) == reps[-1] - reps[0] < modulus, "span")
    for d, a, b in gaps:
        check(d > length, "same-parity spacing")
        n = d - m
        for p in primes:
            if p <= 2 * m:
                i = p - n % p
            else:
                u, v = a % p, b % p
                check(1 <= u <= m and 1 <= v <= m, "allowed residues")
                i = (m + u) - v
                check(1 <= i < 2 * m, "shifted index")
            check(1 <= i <= 2 * m and (n + i) % p == 0, "window factor")
        check(window(n, 2 * m) % modulus == 0, "primorial coverage")

    d, a, b = min(gaps)
    check((t - 1) * d < modulus and d * size < 4 * length * modulus, "upper gap")
    n = d - m
    q = missing(n, 2 * m)
    check((n, q) == (expected_n, expected_q) and q > y, "least missing prime")
    log_n = D(n).ln()
    k = witness_length(log_n.next_minus(), log_n.next_plus())
    q30 = missing(n, k)
    check(k >= 2 * m and q30 >= q and q30 > 5 * F(log_n.next_plus()), "window transfer")
    above = q > 5 * F(log_n.next_plus())
    check(above or q < 5 * F(log_n.next_minus()), "strict comparison")
    return dict(y=y, m=m, M_y=modulus, A_size=size, L=length, parity_counts=counts,
                parity=winner, t=t, gaps_checked=len(gaps), pair=[a, b], d=d,
                n=n, k=2 * m, q=q, q_gt_5_log_n=above, k30=k, q_at_k30=q30)


def obstruction():
    # Keep n = p * 2^p symbolic. log n has only one addition and one
    # multiplication, both exact on the 70-digit endpoints at precision 100.
    p = 2**31 - 1
    check(prime(p) and (p * pow(2, p, p)) % p == 0, "prime dividing n")
    with localcontext() as ctx:
        ctx.prec = 70
        a, b = D(p).ln(), D(2).ln()
        low = a.next_minus(), b.next_minus()
        high = a.next_plus(), b.next_plus()
        ctx.prec = 100
        lo, hi = low[0] + p * low[1], high[0] + p * high[1]
        k = witness_length(lo, hi)
        check(2 <= k < p, "p misses all n+i")
        check(F(p) / F(lo) < 1 / F(high[1]), "q/log n <= p/log n < 1/log 2")
    return dict(n="p * 2^p", p=p, k30=k, q_upper=p, ratio_upper="1/log(2)")


def constants():
    # All comparisons below are exact rational operations on outward bounds.
    lo, hi = log_bounds(2)
    check(F(2, 3) < lo < hi < F(3, 4), "log 2")
    check(20 * lo > 2 and 20 * hi / 1024 < F(1, 64), "Chebyshev cutoff")
    check(lo - F(4, 64) > F(1, 2) and F(1, 64) + 4 * hi < 4, "prime bounds")
    taylor = sum(F(162, 25)**j / factorial(j) for j in range(15))
    check(taylor > 650 > 648, "Taylor certificate for log 648")
    check(log_bounds(648)[0] > 1, "decreasing loss from 324")
    f323 = 4 * log_bounds(646)[0] / 323
    f324 = 4 * log_bounds(648)[1] / 324
    check(f323 > F(8, 100) > f324, "323 must fail and 324 must pass")

    # Uniform slack, valid already at y0 <= exp(324). The note supplies
    # monotonicity and the analytic estimates to which these constants apply.
    y0 = 2**20
    check(20 * hi < 324 and F(y0, 324) > 2, "starting scale")
    loss, block, lower, upper = map(F, ("0.08", "0.10", "0.09", "0.20"))
    density = F(1, 2) - loss
    check((density - block) * y0 > 2 * hi, "4 exp(.10y) < exp(.42y)")
    check((block - lower) * (1 + lower * y0) > 2, "floor loss for L")
    check((upper - block - loss) * y0 > 2 * hi, "log 4 < .02y")
    check((30 * lower - 2) * 2 > 1 and 5 * upper == 1, "transfer for z > 2")
    check(f323 > F("0.08013") and f324 < F("0.07993"), "reported endpoint bounds")
    return dict(chebyshev_cutoff=y0, taylor_sum_gt_650=True,
                f323_lower="0.08013", f324_upper="0.07993")


def scale(x):
    """y=exp(x). Bound floor(exp(y/10)) symbolically, never materialize it."""
    with localcontext() as ctx:
        ctx.prec = x // 2 + 80
        yl, yh = enclosure(D(x).exp())
        zl, zh = yl / x, yh / x
        m = floor_between(zl, zh)
        check(yl > 2**20 and m >= 2 and 2 * m <= yl and yh <= 2 * x * m, "width")
        loss = 4 * log_bounds(2 * x)[1] / x
        log_four = log_bounds(4)[1]
        check(loss < F(8, 100), "CRT loss")
        check((F(1, 2) - loss - F(1, 10)) * yl > log_four, "4L < |A|")

        # E = exp(.10y), F0 = exp(.09y). L >= E-1 and E-F0 >= .01y F0.
        lower = 9 * yl / 100
        check(yl * (1 + lower) / 100 > m + 1, "L-m >= F0")
        upper = log_four + yh / 10 + loss * yh
        check(1 < lower < upper and 5 * upper < yl, "5 log n < y < q")
        log5_lo, log5_hi = log_bounds(5)
        check(0 < x - log5_hi < x - log5_lo < x, "log(.20y)")
        k_floor = floor_between(30 * lower / (x - log5_lo),
                                30 * 9 * yh / (100 * (x - log5_hi)))
        check(k_floor > 2 * zh >= 2 * m, "floor of witness lower bound")
        return dict(x=x, precision=ctx.prec, m=m, k_lower=k_floor,
                    loss_upper_millionths=ceil(loss * 10**6),
                    log_n_upper_millionths_of_y=ceil(upper * 10**6 / yl))


def limsup_scale(s):
    """Sample x=s^2 for the second choice of width and block length."""
    x = s * s
    with localcontext() as ctx:
        ctx.prec = x // 2 + 80
        yl, yh = enclosure(D(x).exp())
        m = floor_between(yl / x**2, yh / x**2)
        check(m >= 2 and 2 * m <= yl and yh <= 2 * x**2 * m, "second width")
        loss = 4 * log_bounds(2 * x**2)[1] / x
        log_four = log_bounds(4)[1]
        check((F(1, 2) - loss - F(1, s)) * yl > log_four, "second packing")
        lower = yl / (2 * s)
        # exp(2t) - exp(t) >= t(1+t) at t = y/(2s).
        check(lower * (1 + lower) > m + 1, "second floor loss")
        upper = log_four + yh / s + loss * yh
        check(1 < lower < upper < yl, "second log bounds")
        check(30 * lower / x >= 2 * m, "second transfer")
        return dict(x=x, log_n_upper_millionths_of_y=ceil(upper * 10**6 / yl))


def controls():
    q = missing(150, 6)
    check(q == 23 and q < 5 * log_bounds(150)[0], "150 fails factor five")
    # With m=3, d=153 would need d congruent to v-u modulo 13.
    allowed = {(v - u) % 13 for u in range(1, 4) for v in range(1, 4)}
    check((150 + 3) % 13 not in allowed, "150 fails the CRT pair condition")
    other = missing(152, 6)
    check(other == 19 and window(152, 6) % 19 != 0, "152 fails coverage")
    return {"f323_lt_0.08": False, "q(150,6)": q, "150_beats_factor_five": False,
            "150_admits_pair_mod_13": False, "q(152,6)": other}


def main():
    with localcontext() as ctx:
        ctx.prec = 100
        return {
            "scope": "Finite checks only. The note proves limsup infinity and liminf zero for C=30.",
            "constants": constants(),
            "negative_controls": controls(),
            "full_CRT": [parity_test(*case) for case in
                         [(17, 2, 439, 19), (19, 3, 151, 23), (23, 4, 202, 31)]],
            "p_times_two_to_p": obstruction(),
            "scale_checks": [scale(x) for x in (324, 325, 400, 500, 1000, 2000)],
            "limsup_samples": [limsup_scale(s) for s in (18, 30, 50)],
            "large_L": "floor(exp(y/10)) bounded via exp(y/10)-1 <= L <= exp(y/10)",
            "status": "ALL_CHECKS_PASSED",
        }


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
