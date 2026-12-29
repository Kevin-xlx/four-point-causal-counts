"""Independent regression test for the simultaneous certificate.

Compare all coefficient matrices modulo a prime using direct enumeration,
the inverse rank convention and ordinary powers. No numerical packages needed.
"""

from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from math import factorial

import verify_simultaneous as certificate


P = 1_000_003


def reduce_fraction(x):
    return x.numerator * pow(x.denominator, -1, P) % P


@cache
def legendre(d):
    """Use the three-term recurrence independently of the binomial formula."""
    if d == 0:
        return (1,)
    if d == 1:
        return (-1, 2)
    w = [0]*(d+1)
    for j, x in enumerate(legendre(d-1)):
        w[j] -= (2*d-1)*x
        w[j+1] += 2*(2*d-1)*x
    for j, x in enumerate(legendre(d-2)):
        w[j] -= (d-1)*x
    assert all(x % d == 0 for x in w)
    return tuple(x//d for x in w)


@cache
def ratio(start, stop, power):
    return factorial(start+power)*pow(factorial(stop+power), -1, P) % P


@cache
def monomials(n, sites):
    """n! times the simplex integrals, grouping runs of equal prefix degree."""
    def integrate(powers):
        degree = 0
        value = factorial(n)//factorial(sites[0])
        for i, start in enumerate(sites):
            degree += powers[i]
            stop = sites[i+1] if i+1 < len(sites) else n
            value = value * ratio(start, stop, degree) % P
        return value

    return {e: integrate(e) for e in product(range(11), repeat=len(sites))}


def mean(n, sites, degrees):
    pairs = sorted(zip(sites, degrees))
    return combine(n, tuple(i for i, d in pairs), tuple(d for i, d in pairs))


@cache
def combine(n, sites, degrees):
    table = monomials(n, sites)
    polynomials = [tuple(enumerate(legendre(d))) for d in degrees]
    if len(sites) == 1:
        return sum(x*table[i,] for i, x in polynomials[0]) % P
    if len(sites) == 2:
        return sum(x*y*table[i, j] for (i, x), (j, y) in product(*polynomials)) % P
    assert len(sites) == 3
    return sum(x*y*z*table[i, j, k] for (i, x), (j, y), (k, z)
               in product(*polynomials)) % P


def matrix(n, counts, extra=None):
    """Sum over ordered pairs of odd slots, then divide by two.

    The source order is v and its image is u. Both orders of the pair
    occur, so this directly produces the symmetric coefficient matrix.
    """
    tail_u = () if extra is None else (extra[0],)
    tail_v = () if extra is None else (extra[1],)

    def vectors(degrees, tail):
        return {s: [mean(n, s, pair+tail) for pair in product(degrees, repeat=2)]
                for s in counts}

    u = vectors(range(2, 11, 2), tail_u)
    v = vectors(range(1, 10, 2), tail_v)
    table = [[0]*25 for _ in range(25)]
    for s, targets in counts.items():
        left = [0]*25
        for t, c in targets.items():
            if c:
                for i, z in enumerate(u[t]):
                    left[i] += c*z
        for i, x in enumerate(left):
            for j, y in enumerate(v[s]):
                table[i][j] += x*y
    half = pow(2, -1, P)
    return [[table[(i//5)*5 + j//5][(i % 5)*5 + j % 5]*half % P
             for j in range(25)] for i in range(25)]


def reduced(M):
    return [list(map(reduce_fraction, row)) for row in M]


def audit(n, rows):
    pairs = list(combinations(range(n), 2))
    all_perms = [(q, sum(q[i] > q[j] for i, j in pairs))
                 for q in permutations(range(n))]
    ordinary = list(certificate.ordinary(n))
    assert len(ordinary) == rows
    for k, (L, H) in enumerate(ordinary):
        bucket = [q for q, j in all_perms if j == k]
        for (a, b), coefficient in zip(certificate.EVEN, L):
            value = sum(mean(n, (q[i],), (a,))*mean(n, (i,), (b,))
                        for i in range(n) for q in bucket)
            assert value % P == reduce_fraction(coefficient)
        counts = {(i, j): Counter((q[i], q[j]) for q in bucket)
                  for i, j in permutations(range(n), 2)}
        assert matrix(n, counts) == reduced(H), (n, k)
    print("Checked all ordinary entries at size", n)
    if n < 7:
        return

    signs = [(q, (1, 0, -1)[k % 3]) for q, k in all_perms]
    for size in range(3):
        for s in combinations(range(n), size):
            totals = Counter()
            for q, sign in signs:
                totals[tuple(q[i] for i in s)] += sign
            assert all(v == 0 for v in totals.values())
    counts = {}
    for i, j, k in permutations(range(n), 3):
        totals = Counter()
        for q, sign in signs:
            totals[q[i], q[j], q[k]] += sign
        counts[i, j, k] = totals
    A, B = certificate.cubic(n)
    first = matrix(n, counts, (2, 4))
    second = matrix(n, counts, (4, 2))
    assert all((first[i][j]-second[i][j]) % P == reduce_fraction(A[i][j])
               for i, j in product(range(25), repeat=2))
    assert matrix(n, counts, (2, 8)) == reduced(B)
    print("Checked cancellations and both cubic matrices at size", n)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required. Run without -O.")
    for n, rows in enumerate((1, 1, 3, 4, 6, 8), 3):
        audit(n, rows)
    print("All coefficient comparisons passed modulo", P)
