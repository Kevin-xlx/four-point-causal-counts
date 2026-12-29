"""Independent regression test for the eight- and nine-point certificates.

Compare all coefficient matrices modulo a prime using direct enumeration,
the inverse rank convention and ordinary powers. No numerical packages needed.
"""

from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from math import factorial

import verify_nine
import verify_simultaneous


P = 1_000_003
U = tuple(range(2, 13, 2))
V = tuple(range(1, 12, 2))
MODES = tuple(product(U, V))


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

    return {e: integrate(e) for e in product(range(13), repeat=len(sites))}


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

    u = vectors(U, tail_u)
    v = vectors(V, tail_v)
    table = [[0]*36 for _ in range(36)]
    for s, targets in counts.items():
        left = [0]*36
        for t, c in targets.items():
            if c:
                for i, z in enumerate(u[t]):
                    left[i] += c*z
        for i, x in enumerate(left):
            for j, y in enumerate(v[s]):
                table[i][j] += x*y
    half = pow(2, -1, P)
    return [[table[(i//6)*6 + j//6][(i % 6)*6 + j % 6]*half % P
             for j in range(36)] for i in range(36)]


def reduced(M):
    return [list(map(reduce_fraction, row)) for row in M]


def enumerate_counts(n, rows):
    """Enumerate permutations once, keeping only low buckets and residue counts.

    Triple histograms have three slices, one for each residue, with image
    triples (a, b, c) indexed by their base-n expansion.
    """
    low = [[] for _ in range(rows)]
    pairs = tuple(combinations(range(n), 2))
    size = n**3
    hist = [(i, j, k, [0]*(3*size)) for i, j, k in combinations(range(n), 3)
            if n >= 7]
    for q in permutations(range(n)):
        inv = sum(q[i] > q[j] for i, j in pairs)
        if inv < rows:
            low[inv].append(q)
        base = (inv % 3)*size
        for i, j, k, table in hist:
            table[base + (q[i]*n + q[j])*n + q[k]] += 1

    counts = {}
    for i, j, k, table in hist:
        totals = {}
        pair_totals = Counter()
        for a, b, c in permutations(range(n), 3):
            index = (a*n+b)*n+c
            x, y, z = table[index::size]
            assert x + y + z == factorial(n-3)
            if n == 9:
                assert x == y == z
            elif x != z:
                totals[a, b, c] = x-z
            # Sum over each omitted image to check every pair of pins.
            # Fewer pins follow by summing over the remaining images.
            if n < 9:
                for pair, images in enumerate(((a, b), (a, c), (b, c))):
                    pair_totals[pair, images, 0] += x-z
                    pair_totals[pair, images, 1] += y-z
        assert not any(pair_totals.values())
        if n < 9:
            for u, v, w in permutations(range(3)):
                src = (i, j, k)
                counts[src[u], src[v], src[w]] = {
                    (t[u], t[v], t[w]): c for t, c in totals.items()
                }
    return low, counts


def audit(n, rows):
    certificates = [verify_nine]
    if n <= 8:
        certificates.append(verify_simultaneous)
    buckets, counts = enumerate_counts(n, rows)
    linear = []
    matrices = []
    for bucket in buckets:
        singles = [Counter(q[i] for q in bucket) for i in range(n)]
        linear.append({
            (a, b): sum(c*mean(n, (j,), (a,))*mean(n, (i,), (b,))
                        for i in range(n) for j, c in singles[i].items()) % P
            for a, b in product(U[:4], repeat=2)
        })
        pairs = {(i, j): Counter((q[i], q[j]) for q in bucket)
                 for i, j in permutations(range(n), 2)}
        matrices.append(matrix(n, pairs))

    @cache
    def cubic_term(a, b):
        return matrix(n, counts, (a, b))

    for cert in certificates:
        ix = [MODES.index(m) for m in cert.ODD]
        ordinary = list(cert.ordinary(n))
        assert len(ordinary) == rows
        for k, (L, H) in enumerate(ordinary):
            assert [linear[k][m] for m in cert.EVEN] == list(map(reduce_fraction, L))
            assert [[matrices[k][i][j] for j in ix] for i in ix] == reduced(H), (n, k)
        if n in (7, 8):
            cubic = list(cert.cubic(n))
            assert len(cubic) == len(cert.SPECIAL) == 2
            for direction, M in zip(cert.SPECIAL, cubic):
                terms = [(w, cubic_term(a, b)) for a, b, w in direction]
                actual = [[sum(w*A[i][j] for w, A in terms) % P
                           for j in ix] for i in ix]
                assert actual == reduced(M), (n, direction)
    print("Checked all ordinary entries at size", n)
    if n in (7, 8):
        print("Checked residue cancellations and all cubic matrices at size", n)
    if n == 9:
        print("Checked cancellation for every pinning of up to three slots.")
    monomials.cache_clear()
    combine.cache_clear()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required. Run without -O.")
    for n, rows in enumerate((1, 1, 3, 4, 6, 8, 12), 3):
        audit(n, rows)
    print("All coefficient comparisons passed modulo", P)
