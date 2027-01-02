"""Check the three counts and the transition in Section 25 of Paper 2.

The finite check uses fractions and labelled partitions. Run with python3 -IB edge_profile.py.
The numerical check uses mpmath for real roots and compares two precisions. None of these tests
establishes a probability estimate at any particular matrix size.
"""
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial, perm, prod
from pathlib import Path
from runpy import run_path


if not __debug__:
    raise RuntimeError("Enable assertions")


def coefficients(weights, count, degree):
    """Raise a finite series to a power, retaining low-degree terms."""
    result = [Q(1)] + [Q(0)] * degree
    for _ in range(count):
        result = [
            sum(left * weights[j] for j, left in enumerate(reversed(result[:i + 1])))
            for i in range(degree + 1)
        ]
    return result


def finite_check():
    # Reuse the generator of all labelled partitions, independently of the
    # coefficient computation. Its keys list the block sizes in sorted order.
    sizes = run_path(str(Path(__file__).with_name("pattern_moments.py")))["sizes"]
    cases = prescribed = two_lines = 0
    for m in range(2, 10):
        for n in (m, m + 5):
            for weights in ((5, 4), (7, 6, 1), (12, 10, 1, 1), (500, 499, 1, 0)):
                law = tuple(Q(w, sum(weights)) for w in weights)
                p, q, *_ = law

                @cache
                def ordinary(j):
                    return sum(x ** (j + 1) for x in law) ** n

                @cache
                def shared(j):
                    # The central row is fixed to letter 1. Off it use either
                    # identity or reflection, restricting nonsingletons to the
                    # two leading letters. Record how many blocks mix.
                    if not j:
                        return Q(1), Q(0)
                    masses = [
                        (p ** (j + 1 - h) * q ** h + q ** (j + 1 - h) * p ** h) ** n
                        for h in range(j + 1)
                    ]
                    return masses[0], sum(comb(j, h) * masses[h] for h in range(1, j + 1))

                for k in range(1, m):
                    f = m - k
                    dispersed = varying = fixed = Q(0)
                    seen = 0
                    for profile, mult in sizes(m).items():
                        if len(profile) != f:
                            continue
                        seen += mult
                        cost = mult * prod(ordinary(g - 1) for g in profile)
                        if 2 * (profile[-1] - 1) <= k:
                            dispersed += cost
                            continue
                        varying += cost
                        base = mult * p ** (n * profile[-1])
                        arms = [shared(g - 1) for g in profile[:-1]]
                        fixed += base * prod(a + b for a, b in arms)
                        if sum(b > 0 for _, b in arms) >= 2:
                            two_lines += mult
                        prescribed += mult

                    unit = comb(m, k + 1) * p ** (n * (k + 1))
                    # W with exact moment factors, omitting the bias tilt.
                    w = [ordinary(j) / (p ** (n * j) * factorial(j + 1))
                         for j in range(k + 1)]
                    mixed = [sum(shared(j)) / (p ** (n * j) * factorial(j + 1))
                             for j in range(k + 1)]
                    assert all(y <= 2 ** j * w[j] for j, y in enumerate(mixed))
                    cutoff = k // 2 + 1
                    left = coefficients(w[:cutoff] + [Q(0)] * (k + 1 - cutoff), f, k)
                    right = coefficients(w, f - 1, k)
                    extra = coefficients(mixed, f - 1, k)
                    charge = [perm(k + 1, r) for r in range((k + 1) // 2)]
                    assert dispersed == unit * factorial(k + 1) * left[k] / (f * p ** n)
                    assert varying == unit * sum(
                        z * right[r] * ordinary(k - r) / p ** (n * (k - r + 1))
                        for r, z in enumerate(charge)
                    )
                    assert fixed == unit * sum(z * extra[r] for r, z in enumerate(charge))
                    assert seen
                    cases += seen
    assert two_lines
    print(f"Compared all three counts on {cases:,} labelled partitions")
    print(f"{prescribed:,} distinguished classes, {two_lines:,} supporting two mixed groups")


def numerical_check(digits, precision):
    """Compute at n=10**digits without subtracting expanded logits.

    The full formula is needed for this comparison. At high rank neither
    the two-term series nor binary floats locate adjacent window positions.
    """
    from mpmath import mp
    ctx = mp.clone()
    ctx.dps = digits + precision
    log, exp, expm1, log1p = ctx.log, ctx.exp, ctx.expm1, ctx.log1p
    n, one, b = ctx.mpf(10) ** digits, ctx.mpf(1), log(2)

    def mean(v):
        return v / (-expm1(-v)) - 1

    def log_w(v):
        return log(expm1(v) / v)

    def state(h, gap, z, v0, r1, r2):
        # v0 solves M(v0)=s. Solve for v_i/(2 i s d) to keep both
        # stationary equations on order one even for large h.
        k = n / h
        f = n - k - gap
        s, d = k / f, exp(-b * h)
        alpha = log(f) + (h - 1) * b + z
        c = log(2 * s / v0) - 1 + log_w(v0) / s
        v1, v2 = 2 * s * d * r1, 4 * s * d * r2
        u1, u2 = mean(v1) / s, mean(v2) / s
        arg = exp(-2 * alpha * (1 - u1) / h)
        jac = 2 * alpha * arg / (1 + arg)
        j1 = h * log1p(arg)
        p1 = -u1 - log1p(-u1) + j1 - u1 * jac + log_w(v1) / s
        p2 = -u2 - log1p(-u2) + log_w(v2) / s
        return (
            z + p1 - c, mean(v0) - s,
            r1 - (1 - u1) * exp(jac - z), r2 - (1 - u2) * exp(-z),
            (p2 - p1) / d,
        )

    def phi(h):
        return 2 * log(n) / h - h * b + log(4 / h)

    first = ctx.findroot(phi, ctx.sqrt(2 * log(n) / b))
    start = (one / (6 * first), 2 / (first - 1), one, one)
    root = ctx.findroot(lambda h, *u: state(h, 0, *u), (first, *start))
    h_star, *initial = root
    k_star = n / h_star
    d_star = exp(-b * h_star)
    width = one / (2 * b * h_star * d_star)
    second = h_star ** 2 * (phi(h_star) - (2 * b + one / 6) / h_star)
    assert all(abs(u) < ctx.eps ** ctx.mpf('0.6') for u in state(h_star, 0, *initial))

    def odds(k, gap):
        h = n / k
        d = exp(-b * h)
        sol = ctx.findroot(lambda *u: state(h, gap, *u)[:4], initial)
        z, v0, r1, r2 = sol
        f = n - k - gap
        s = k / f
        alpha = log(f) + (h - 1) * b + z
        values = []
        for i, ri in enumerate((r1, r2), 1):
            v = 2 * i * s * d * ri
            u = mean(v) / s
            assert 0 < u < 20 * d
            # Check the original formula at the maximum, separately
            # from the objective with the stationary derivative removed.
            t = f * exp(-alpha) / 2
            val = -u - (1 - u) * log1p(-u) + u * log(2 * i * s * t / v) + log_w(v) / s
            if i == 1:
                val += h * log1p(exp(-2 * alpha * (1 - u) / h))
            values.append(val)
        res = (values[1] - values[0]) * k
        assert abs(res - state(h, gap, *sol)[-1] * d * k) < ctx.mpf(10) ** (-precision + 8)
        return res

    gap = ctx.nint(h_star ** 2 / d_star)
    points = [odds(ctx.nint(k_star + x * width), 0) for x in (-2, 0, 2)]
    decrement = points[1] - odds(ctx.nint(k_star), gap)
    assert points[0] < points[1] < points[2] and decrement > 0

    def rare_shift(rare, terms):
        # Keep the pair weight fixed while varying the mass of letter 3.
        # This is the shift in the common-row log gain and the dispersed
        # correction d L, using the first terms of the convergent series.
        ctx.dps = 2 * digits + precision  # the rare mass is of order n⁻² times H²/d
        z, v0, r1, _ = initial
        f = n - k_star
        s = k_star / f
        alpha = log(f) + (h_star - 1) * b + z
        t = rare / (k_star ** 2 * d_star)
        p = ctx.findroot(
            lambda p: (p**2 + (1 - t - p)**2 + t**2) / p - exp(-alpha / n),
            one / 2,
        )
        delta = log(p / (1 - t - p))
        assert p > 1 - p - t > t >= 0
        r = ctx.nint(k_star * mean(2 * s * d_star * r1) / s)
        shift = n * log1p(exp(-(k_star - r + 1) * delta) + (t / p) ** (k_star - r + 1))

        def moment(j):
            # Avoid cancellation when log cosh is far below 1/n.
            a = log1p(-t) + log1p(2 * ctx.sinh((j + 1) * delta / 4)**2)
            a -= log1p(2 * ctx.sinh(delta / 4)**2)
            return a + log1p(t * (t/p) ** j * exp(j * delta / 2 - a))

        base = moment(1)
        correction = ctx.fsum(
            expm1(n * (moment(j) - j * base)) * v0**j / factorial(j + 1)
            for j in range(2, terms + 1)
        )
        dispersed = log((k_star + 1)/f) - n * log(2 * p) + f * log1p(correction * v0 / expm1(v0))
        return shift, d_star * dispersed

    simple = rare_shift(0, 36)
    third = rare_shift(1, 36)
    assert all(abs(u - v) < ctx.mpf('1e-14') for u, v in zip(third, rare_shift(1, 24), strict=True))
    gain, slots = (new - old for new, old in zip(third, simple, strict=True))
    return tuple(ctx.nstr(v, 13) for v in (h_star, width, second, *points, decrement, gain, slots))


def main():
    finite_check()
    print("log10(n) H* width second D(-2) D(0) D(+2) rectangle row slots")
    for digits in (32, 70, 140, 240, 500, 1000):
        result = numerical_check(digits, 42)
        assert result == numerical_check(digits, 72)
        print(digits, *result)
        h, width, second, left, middle, right, rect, row, slots = map(float, result)
        assert abs(middle) <= 2 / width
        # Regression tolerances for these six settings only.
        assert abs(second - 16/9) < 4/h
        assert abs(left + 2) < 6/h and abs(right - 2) < 6/h
        assert abs(rect - 13/6) < 2/h
        assert abs(row - 2) < 0.4/h and abs(slots - 2/3) < 0.3/h
    print("PASS")


if __name__ == "__main__":
    main()
