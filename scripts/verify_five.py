"""Check the five-point construction's Taylor coefficients exactly."""

from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations, product
from math import comb, factorial

from verify import integrate_ordered


N = 5
MODES = ((0, 0), (2, 2), (2, 4), (4, 4), (6, 1), (6, 3))
PAIRS = tuple(combinations(range(N), 2))
PERMUTATIONS = [
    (p, sum(p[i] > p[j] for i, j in PAIRS)) for p in permutations(range(N))
]


@cache
def moment(degrees):
    polynomials = [
        [(-1) ** (d - k) * comb(d, k) * comb(d + k, k) for k in range(d + 1)]
        for d in degrees
    ]
    return integrate_ordered(polynomials)


def coefficients():
    """Compute terms up to total degree two, grouped by inversion count."""
    result = defaultdict(lambda: [Q(0)] * (len(PAIRS) + 1))
    for assignment in product(range(len(MODES)), repeat=N):
        powers = tuple(assignment.count(i) for i in range(1, len(MODES)))
        if sum(powers) > 2:
            continue
        left, right = zip(*(MODES[i] for i in assignment))
        u_integral = factorial(N) * moment(left)
        if not u_integral:
            continue
        for permutation, count in PERMUTATIONS:
            # Using the inverse permutation gives the same inversion buckets.
            v_integral = moment(tuple(right[i] for i in permutation))
            result[powers][count] += u_integral * v_integral
    return result


def det3(rows):
    value = Q(0)
    for permutation in permutations(range(3)):
        inversions = sum(
            permutation[i] > permutation[j] for i, j in combinations(range(3), 2)
        )
        a, b, c = (rows[i][j] for i, j in enumerate(permutation))
        value += (-1) ** inversions * a * b * c
    return value


def check():
    terms = coefficients()
    zero = (0, 0, 0, 0, 0)
    assert terms[zero] == [
        Q(n, 120) for n in (1, 4, 9, 15, 20, 22, 20, 15, 9, 4, 1)
    ]
    for powers, probabilities in terms.items():
        assert probabilities == probabilities[::-1]
        assert sum(probabilities[::2]) == (Q(1, 2) if powers == zero else 0)
        assert sum(probabilities[1::2]) == (Q(1, 2) if powers == zero else 0)
        if (powers[3] + powers[4]) % 2:
            assert not any(probabilities)

    def linear_form(p):
        return p[1] - p[2] + p[3]

    linear = [terms[tuple(int(j == i) for j in range(5))] for i in range(5)]
    assert not any(linear[3]) and not any(linear[4])
    assert [linear_form(p) for p in linear] == [0] * 5
    matrix = [[p[k] for p in linear[:3]] for k in (0, 1, 4)]
    assert matrix == [
        [Q(1, 420), Q(0), Q(1, 27216)],
        [Q(3, 490), -Q(1, 10584), Q(1, 63504)],
        [-Q(2, 245), -Q(1, 10584), Q(5, 95256)],
    ]
    assert det3(matrix) == -Q(1, 17283248640)
    obstruction = [
        linear_form(terms[p])
        for p in ((0, 0, 0, 2, 0), (0, 0, 0, 1, 1), (0, 0, 0, 0, 2))
    ]
    assert obstruction == [Q(67 * v, 134774640) for v in (-44, -33, 36)]
    print("Verified five-point flat counts and Taylor coefficients.")
    print("Determinant of the three linear directions:", det3(matrix))
    print("Coefficients of the quadratic constraint:", obstruction)


if __name__ == "__main__":
    check()
