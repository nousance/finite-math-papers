"""Enclose the worked first split in §4, independently of group_law.

All inputs and combinatorial factors are integers. For positive expressions,
evaluate numerator and denominator separately with outward rounding. Powers
use only products. Decimal.ln and Decimal.sqrt use nearest rounding, so take
one adjacent representable number on the indicated side. None of the bounds
here concern the error between a graph probability and its proposed sum.
"""
from decimal import Decimal as D, localcontext, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction
from math import comb, factorial


def pi_bounds():
    """Machin's identity and alternating remainders, using exact fractions."""
    def arc(q, n):
        return sum(Fraction((-1)**i, (2*i+1) * q**(2*i+1)) for i in range(n))

    return (16*arc(5, 44)-4*arc(239, 45), 16*arc(5, 45)-4*arc(239, 44))


PI = pi_bounds()


def power(x, m):
    """Positive integer power, with directed rounding at every step."""
    out = D(1)
    while m:
        if m % 2:
            out *= x
        m //= 2
        if m:
            x *= x
    return out


def round_out(up, x):
    return x.next_plus() if up else x.next_minus()


def positive_terms(n, d, up, digits):
    """Bound each positive term from the same side, before taking ratios."""
    N = n-d
    with localcontext(prec=digits, rounding=ROUND_CEILING if up else ROUND_FLOOR):
        def exterior(x, r):
            return power(1 + D(1)/(1 << (x+1)), r)

        def moment(parity, two, degree):
            # y = k/2. Remove 2^(-parity/4) in the two-group theta sum
            # or 2^(-parity/8) in the one-coordinate variance.
            total = D(0)
            # For a rigorous reciprocal take a bound on sqrt(2) separately.
            root = D(1)/round_out(not up, D(2).sqrt())
            for k in range(-40+parity, 41, 2):
                num = k*k-parity
                q, r = divmod(num, 4 if two else 8)
                assert r in (0, 4)
                weight = (root if r else D(1))/(1 << q)
                total += (D(k**degree)/(1 << degree))*weight
            # For |k| >= 41 and degrees 0,2,4 the first omitted term
            # is below 2^-192 and successive ratios are below 1/2
            # even allowing unit spacing. Bound both tails together.
            return total + (D("1e-50") if up else D(0))

        parity = d % 2
        gamma2 = D(factorial(d//2+1)**2)
        if parity:
            r = (d+3)//2
            pi = D(PI[up].numerator)/PI[up].denominator
            gamma2 = pi*factorial(2*r)**2/((4**r*factorial(r))**2)
        # Exact summands after cancelling (d+1)! into the binomial factor.
        mass = sum(
            D(comb(d+2, x+1) << (x*(d-x))) * exterior(x, N-2) * exterior(d-x, N-2)
            for x in range(1, d)
        )
        common = D(N-1)*power(D(2)/3, N-2)/2
        theta, second, fourth = (moment(parity, True, i) for i in (0, 2, 4))
        return dict(
            exact=common*mass, den=(d+2)*exterior(d, N-1),
            base=common*(factorial(d+1) << (d*d//4))*theta, gamma=gamma2,
            theta=theta, second=second, fourth=fourth,
            v0=moment(0, False, 2), z0=moment(0, False, 0),
            v1=moment(parity, False, 2), z1=moment(parity, False, 0),
        )


def enclosure(n, d, digits):
    assert n > d+2 and d >= 3
    terms = [positive_terms(n, d, up, digits) for up in (False, True)]
    for key in terms[0]:
        assert 0 < terms[0][key] <= terms[1][key]
    result = []
    for up in (False, True):
        x, y = terms[up], terms[not up]
        with localcontext(prec=digits, rounding=ROUND_FLOOR if up else ROUND_CEILING):
            nu_opposite = y["second"]/x["theta"]
            negative = (2*d-6)*nu_opposite + 2*nu_opposite*nu_opposite
            v_opposite = 2*y["v1"]/x["z1"]/d
        with localcontext(prec=digits, rounding=ROUND_CEILING if up else ROUND_FLOOR):
            ratio = x["exact"]/y["den"]
            # Use a monotone form x/(1+x), with denominator rounded
            # oppositely while holding the endpoint x fixed.
            with localcontext(rounding=ROUND_FLOOR if up else ROUND_CEILING):
                den = 1+ratio
            direct = round_out(up, ratio.ln())
            base = round_out(up, (x["base"]/y["gamma"]).ln())
            coarse = base + x["v0"]/y["z0"]/(2*d) - v_opposite
            # Both the mean term and the squared-mean term have
            # negative coefficients after collecting powers of d.
            refined = base + (2*x["fourth"]/y["theta"] - negative)/(d*d)
            result.append((direct, coarse, refined, ratio/den))
    return list(zip(*result, strict=True))


def main():
    targets = [
        (239, "-84.130319", "-84.133447", "-84.130316"),
        (240, "-0.033551", "-0.036666", "-0.033549"),
        (241, "84.409809", "84.406708", "84.409812"),
    ]
    for d, *rounded in targets:
        intervals = enclosure(25277, d, 48)
        tighter = enclosure(25277, d, 62)
        for (lo, hi), (a, b) in zip(intervals, tighter, strict=True):
            assert lo <= a <= b <= hi and hi-lo < D("1e-38")
        for ref, (lo, hi) in zip(rounded, intervals[:3], strict=True):
            assert D(ref)-D("5e-7") < lo <= hi < D(ref)+D("5e-7")
        (a, b), _, (c, e), (l, r) = intervals
        assert 0 < c-b <= e-a < D("2.3e-6")
        if d == 240:
            assert D(".4916125") < l <= r < D(".4916135")
        print(f"d = {d}, direct {a:.12f}, refined {c:.12f}, "
              f"difference {(e-a):.12f}, share [{l}, {r}]")


if __name__ == "__main__":
    main()
