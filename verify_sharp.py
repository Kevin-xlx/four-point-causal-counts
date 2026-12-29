"""Exact regression checks for the two identities in sharp.md.

The graph identity is checked exhaustively. The integral identity is checked
on checkerboard permutons by two independent finite computations. The proof
for arbitrary permutons is in the note.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations, product
from math import factorial, prod


EDGES = tuple(combinations(range(4), 2))
TRIPLES = tuple(combinations(range(4), 3))
PERMUTATIONS = tuple(permutations(range(4)))
PATTERNS = {"1234", "1432", "2143", "2341", "3214", "3412", "4123", "4321"}


def signs(permutation):
    return tuple(1 if permutation[i] < permutation[j] else -1 for i, j in EDGES)


def monochromatic_triples(h):
    graph = dict(zip(EDGES, h))
    return sum(
        len({graph[edge] for edge in combinations(triple, 2)}) == 1
        for triple in TRIPLES
    )


def opposite_products(h):
    # EDGES in reverse order lists the opposite edges.
    return tuple(h[i] * h[5 - i] for i in range(3))


def check_graphs():
    for h in product((-1, 1), repeat=6):
        x, y, z = opposite_products(h)
        star_or_triangle = x == y == z == -1
        nested_count = monochromatic_triples(h) if h.count(1) == 3 else 0
        assert nested_count == int(star_or_triangle)
        assert 4 * (x == y == z) == x * y * z + x + y + z + 8 * nested_count
        assert 4 * (x == y == z) == 1 + x * y + x * z + y * z
    selected = {
        "".join(str(rank + 1) for rank in p)
        for p in PERMUTATIONS
        if len(set(opposite_products(signs(p)))) == 1
    }
    assert selected == PATTERNS


def check_residue_rows():
    """The two residue differences annihilate every quadratic perturbation."""
    for n, expected_groups in ((7, 882), (8, 1568)):
        positions = list(combinations(range(n), 2))
        sums = Counter()
        for permutation in permutations(range(n)):
            inversions = sum(permutation[i] > permutation[j] for i, j in positions)
            weight = (1, 0, -1)[inversions % 3]
            for i, j in positions:
                sums[i, j, permutation[i], permutation[j]] += weight
        assert len(sums) == expected_groups
        assert all(value == 0 for value in sums.values())


def permuton(weights):
    """Normalize a square table with equal row and column sums to cell masses."""
    n = len(weights)
    total = sum(weights[0])
    assert total > 0
    assert all(len(row) == n and min(row) >= 0 for row in weights)
    assert all(sum(row) == total for row in weights)
    assert all(sum(col) == total for col in zip(*weights))
    return [[Q(weight, n * total) for weight in row] for row in weights]


def ordered_cells(n):
    """Weight of the within-cell order restriction for sorted cell indices."""
    for indices in combinations_with_replacement(range(n), 4):
        yield indices, Q(1, prod(factorial(c) for c in Counter(indices).values()))


def pattern_statistics(mass):
    """Integrate each permutation probability by conditioning on the cells."""
    cells = list(ordered_cells(len(mass)))
    total = event = parity = tau = nested = Q(0)
    for p in PERMUTATIONS:
        probability = sum(
            24 * wx * wy * prod(mass[x[i]][y[p[i]]] for i in range(4))
            for x, wx in cells
            for y, wy in cells
        )
        h = signs(p)
        n4 = h.count(1)
        total += probability
        event += probability * ("".join(str(rank + 1) for rank in p) in PATTERNS)
        parity += probability * (-1) ** n4
        tau += probability * (Q(n4, 3) - 1)
        if n4 == 3:
            # Given the rank permutation, the first three labels form a uniform triple.
            nested += probability * monochromatic_triples(h) / 4
    assert total == 1
    assert event == 8 * nested + parity / 4 + 3 * tau**2 / 4
    return event


def centered_grid(mass):
    """The primitive is bilinear on cells, so periodic grid averages are exact."""
    n = len(mass)
    discrepancy = [
        [
            sum(mass[a][b] for a in range(i) for b in range(j)) - Q(i * j, n * n)
            for j in range(n + 1)
        ]
        for i in range(n + 1)
    ]
    row = [sum(values[:-1]) / n for values in discrepancy]
    col = [sum(values[:-1]) / n for values in zip(*discrepancy)]
    average = sum(row[:-1]) / n
    return [
        [discrepancy[i][j] - row[i] - col[j] + average for j in range(n + 1)]
        for i in range(n + 1)
    ]


def square_integral(values):
    """Average a squared multilinear interpolant from its corner values.

    The integrals of products of the two linear basis functions on [0,1]
    are 1/3 on the diagonal and 1/6 off the diagonal.
    """
    dimension = len(values).bit_length() - 1
    assert len(values) == 2**dimension
    return sum(
        x * y * Q(2 ** (dimension - bin(i ^ j).count("1")), 6**dimension)
        for i, x in enumerate(values)
        for j, y in enumerate(values)
    )


def integral_statistics(mass):
    n = len(mass)
    grid = centered_grid(mass)
    area_integral = weighted_integral = increment_integral = Q(0)
    cells = list(product(range(n), repeat=2))
    for i, j in cells:
        corners = [grid[i + a][j + b] for a, b in product((0, 1), repeat=2)]
        average = square_integral(corners)
        area_integral += average / n**2
        weighted_integral += average * mass[i][j]
        for k, l in cells:
            if not mass[i][j] or not mass[k][l]:
                continue
            increments = [
                grid[i + a][j + b] + grid[k + c][l + d]
                - grid[i + a][l + d] - grid[k + c][j + b]
                for a, b, c, d in product((0, 1), repeat=4)
            ]
            increment_integral += square_integral(increments) * mass[i][j] * mass[k][l]
    return 72 * area_integral + 24 * weighted_integral + 12 * increment_integral


def check():
    if not __debug__:
        raise RuntimeError("Run without -O so that the assertions are enabled.")
    check_graphs()
    check_residue_rows()
    examples = (
        [[1]],
        [[1, 4], [4, 1]],
        [[0, 0, 1], [1, 0, 0], [0, 1, 0]],
        [[1, 5, 4], [6, 3, 1], [3, 2, 5]],
        [[1, 5, 0, 1], [2, 2, 3, 0], [0, 0, 3, 4], [4, 0, 1, 2]],
        [[1, 5, 3, 1], [4, 0, 2, 4], [4, 0, 2, 4], [1, 5, 3, 1]],
    )
    for weights in examples:
        mass = permuton(weights)
        assert pattern_statistics(mass) - Q(1, 3) == integral_statistics(mass)
    print("Verified 64 graphs, 24 rank permutations, 2450 residue groups and 6 checkerboards.")


if __name__ == "__main__":
    check()
