"""Check the four-point probability identities using exact rational arithmetic."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import factorial


# Coefficients in increasing order of power, through shifted Legendre degree 4.
LEGENDRE = (
    (1,),
    (-1, 2),
    (1, -6, 6),
    (-1, 12, -30, 20),
    (1, -20, 90, -140, 70),
)
DENSITY_MODES = ((0, 0), (2, 2), (4, 1), (4, 3))
FOUR_POINT_EVENT = frozenset(
    ("1234", "1432", "2143", "2341", "3214", "3412", "4123", "4321")
)


def integrate_ordered(polynomials):
    """Integrate a product of one-variable polynomials over ordered coordinates."""
    total = Fraction(0)
    for monomials in product(*(enumerate(p) for p in polynomials)):
        prefix_degree = 0
        numerator = 1
        denominator = 1
        for position, (power, coefficient) in enumerate(monomials, start=1):
            prefix_degree += power
            numerator *= coefficient
            denominator *= prefix_degree + position
        total += Fraction(numerator, denominator)
    return total


def permutation_probabilities():
    """Return a coefficient map in (s, t, h) for each of the 24 permutations."""
    assignments = tuple(product(range(len(DENSITY_MODES)), repeat=4))
    moments = [
        {
            assignment: integrate_ordered(
                [LEGENDRE[DENSITY_MODES[mode][axis]] for mode in assignment]
            )
            for assignment in assignments
        }
        for axis in (0, 1)
    ]
    for permutation in permutations(range(4)):
        # In v order, the sample at rank r has u index inverse[r].
        inverse = tuple(permutation.index(rank) for rank in range(4))
        polynomial = defaultdict(Fraction)
        for assignment in assignments:
            powers = tuple(assignment.count(mode) for mode in (1, 2, 3))
            reordered = tuple(assignment[index] for index in inverse)
            polynomial[powers] += (
                factorial(4) * moments[0][assignment] * moments[1][reordered]
            )
        yield permutation, polynomial


def poset_signature(permutation):
    """Canonicalize the directed comparability relation under all relabellings."""
    edges = [
        (i, j)
        for i, j in combinations(range(4), 2)
        if permutation[i] < permutation[j]
    ]
    return min(
        tuple(sorted((labels[i], labels[j]) for i, j in edges))
        for labels in permutations(range(4))
    )


def check():
    by_count = [defaultdict(Fraction) for _ in range(7)]
    event = defaultdict(Fraction)
    event_types = set()
    other_types = set()

    for permutation, polynomial in permutation_probabilities():
        inversions = sum(
            permutation[i] > permutation[j] for i, j in combinations(range(4), 2)
        )
        name = "".join(str(rank + 1) for rank in permutation)
        included = name in FOUR_POINT_EVENT
        types = event_types if included else other_types
        types.add(poset_signature(permutation))
        for powers, coefficient in polynomial.items():
            by_count[inversions][powers] += coefficient
            if included:
                event[powers] += coefficient

    assert len(event_types) == 7
    assert event_types.isdisjoint(other_types)

    zero = (0, 0, 0)
    flat_counts = (1, 3, 5, 6, 5, 3, 1)
    assert tuple(p[zero] for p in by_count) == tuple(
        Fraction(n, 24) for n in flat_counts
    )
    for powers in by_count[0]:
        coefficients = [p[powers] for p in by_count]
        assert coefficients == coefficients[::-1]
        assert sum(coefficients[::2]) == sum(coefficients[1::2])
        assert sum(coefficients) == (1 if powers == zero else 0)
        if (powers[1] + powers[2]) % 2:
            assert all(c == 0 for c in coefficients)

    expected = {
        zero: (Fraction(1, 24), Fraction(1, 8)),
        (1, 0, 0): (Fraction(1, 150), Fraction(1, 150)),
        (0, 1, 0): (Fraction(0), Fraction(0)),
        (0, 0, 1): (Fraction(0), Fraction(0)),
        (0, 2, 0): (Fraction(1, 6930), Fraction(1, 6930)),
        (0, 1, 1): (-Fraction(1, 13860), Fraction(2, 24255)),
        (0, 0, 2): (Fraction(1, 41580), -Fraction(2, 72765)),
    }
    for powers, pair in expected.items():
        assert tuple(p[powers] for p in by_count[:2]) == pair

    ds0, ds1 = expected[(1, 0, 0)]
    dt20, dt21 = expected[(0, 2, 0)]
    dth0, dth1 = expected[(0, 1, 1)]
    a0 = -dt20 / ds0
    determinant = ds0 * dth1 - ds1 * dth0
    assert a0 == -Fraction(5, 231)
    assert ds1 * a0 + dt21 == 0
    assert determinant == Fraction(1, 150 * 6468)

    assert event[zero] == Fraction(1, 3)
    assert event[(1, 0, 0)] == 0
    assert event[(0, 2, 0)] == Fraction(2, 3465)
    for powers, coefficient in event.items():
        if (powers[1] + powers[2]) % 2:
            assert coefficient == 0

    print("Verified all four-point coefficients, count identities, and event checks.")
    print("Implicit-function base a(0):", a0)
    print("Jacobian determinant:", determinant)
    print("Leading four-point event difference:", event[(0, 2, 0)])


if __name__ == "__main__":
    check()
