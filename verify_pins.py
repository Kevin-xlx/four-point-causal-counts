"""Compute the gcd of all pinned inversion polynomials directly through n=7.

Python 3.9+, standard library only. Polynomials use integer coefficients
in ascending order. The empty tuple represents the zero polynomial.
"""

from functools import cache
from itertools import combinations, permutations
from math import comb, factorial, gcd


def trim(coeffs):
    while coeffs and coeffs[-1] == 0:
        coeffs.pop()
    return tuple(coeffs)


def multiply(a, b):
    result = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i + j] += x * y
    return tuple(result)


def divide_exact(a, b):
    """Divide by a monic polynomial, rejecting any nonzero remainder."""
    if b[-1] != 1 or len(a) < len(b):
        raise ArithmeticError("expected a monic divisor")
    q = [0] * (len(a) - len(b) + 1)
    r = list(a)
    for shift in reversed(range(len(q))):
        q[shift] = c = r[shift + len(b) - 1]
        for j, y in enumerate(b):
            r[shift + j] -= c * y
    if any(r):
        raise ArithmeticError("inexact division")
    return tuple(q)


def primitive(a):
    if not a:
        return ()
    c = gcd(*a)
    if a[-1] < 0:
        c = -c
    return tuple(x // c for x in a)


def polynomial_gcd(a, b):
    """Primitive gcd over Q via integer pseudo-remainders."""
    a, b = primitive(a), primitive(b)
    while b:
        if b == (1,):
            return b
        r = list(a)
        while len(r) >= len(b):
            shift = len(r) - len(b)
            lead = r[-1]
            if b[-1] != 1:
                r = [x * b[-1] for x in r]
            for j, y in enumerate(b):
                r[shift + j] -= lead * y
            while r and r[-1] == 0:
                r.pop()
        a, b = b, primitive(r)
    return a


@cache
def cyclotomic(d):
    # [d]_q is the product over divisors e > 1 of d of Phi_e.
    result = (1,) * d
    for e in range(2, d):
        if d % e == 0:
            result = divide_exact(result, cyclotomic(e))
    return result


def predicted(n, r):
    result = (1,)
    for d in range(2, n + 1):
        exponent = max(0, (n - (d - 1) * r) // d)
        for _ in range(exponent):
            result = multiply(result, cyclotomic(d))
    return result


def observed(n, r, samples):
    """Group all permutations by the images of each set of pinned positions."""
    common = ()
    seen = 0
    for places in combinations(range(n), r):
        counts = {}
        for perm, inv in samples:
            images = tuple(perm[i] for i in places)
            if images not in counts:
                counts[images] = [0] * (comb(n, 2) + 1)
            counts[images][inv] += 1
        for coeffs in counts.values():
            if sum(coeffs) != factorial(n - r):
                raise ArithmeticError("incorrect number of completions")
            if common != (1,):
                common = polynomial_gcd(common, trim(coeffs))
        seen += len(counts)
    if seen != comb(n, r) ** 2 * factorial(r):
        raise ArithmeticError("missing pinnings")
    return common, seen


def check():
    total = 0
    for n in range(1, 8):
        pairs = tuple(combinations(range(n), 2))
        samples = [
            (p, sum(p[i] > p[j] for i, j in pairs))
            for p in permutations(range(n))
        ]
        for r in range(n + 1):
            actual, count = observed(n, r, samples)
            if actual != predicted(n, r):
                raise ArithmeticError(f"gcd mismatch at n={n}, r={r}")
            total += count
    print(f"Verified every gcd through n=7 using {total:,} pinnings.")


if __name__ == "__main__":
    check()
