"""Rational certificate for nine-point.md. Python 3.9+, standard library."""

from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations, product
from math import lcm

import verify_simultaneous as base
from verify_simultaneous import dot, inverse, matvec, norm, require, residues
from quartic_nine import tensors, evaluate

EVEN = tuple(combinations_with_replacement((2, 4, 6, 8), 2))
ODD = tuple(product(range(2, 13, 2), range(1, 12, 2)))
SPECIAL = (((2, 4, 1), (4, 2, -1)), ((4, 6, 1), (6, 4, -1)))
ROWS = {3: 1, 4: 1, 5: 3, 6: 4, 7: 6, 8: 8, 9: 12}
FIXED = (5, 16, 17, 21, 22, 27, 28, 29, 34, 35)
FREE = tuple(i for i in range(36) if i not in FIXED)
DEN = 10**24
NUM = (
    38022489046110999501803, 75463800210689565263996, -81487579368036236271146,
    -16926978426834314874731, -226097756510118452644846, -100000000000000000000000,
    129240067644992560909473, 132676217611025633326652, 62568064480332985847594,
    220769403971832613955042, -97946411402832267764262, 101695911084491179506547,
    119715858820233294638819, 4363901426639112625063, 11092128331284083579687,
    -7174404061523348889702, -300000000000000000000000, -200000000000000000000000,
    -43162374039444632862701, 64706472000449094548590, 37457969872670883988141,
    -100000000000000000000000, -100000000000000000000000, -117977907138711082180978,
    -3287807364938707299916, -105352458774305254863649, 209054927032153277635777,
    100000000000000000000000, 300000000000000000000000, 300000000000000000000000,
    331315374821016444654728, 45961983772159769015993, 273540209303450197319944,
    46133253928232346181325, -200000000000000000000000, -100000000000000000000000,
)
CENTER = tuple(Q(x, DEN) for x in NUM)
RADIUS = Q(1, 10**14)


def ordinary(n):
    return base.ordinary(n, ROWS, EVEN, 6)


def cubic(n):
    return base.cubic(n, SPECIAL, 6)


def clear_denominators(row):
    d = lcm(*(v.denominator for v in row))
    return [v.numerator*(d//v.denominator) for v in row], d


def quadratic_bound(B, H):
    # Integer dot products keep exact preconditioning inexpensive.
    columns = [clear_denominators([M[i][j] for M in H]) for i in FREE for j in FREE]

    def bound(row):
        integers, d = clear_denominators(row[:-1])
        return sum(Q(abs(dot(integers, col)), d*z) for col, z in columns)

    return 2*RADIUS*max(map(bound, B))


def quartic():
    for r in range(4):
        for src in combinations(range(9), r):
            for dst in permutations(range(9), r):
                counts = residues(9, tuple(zip(src, dst)))
                require(len(set(counts)) == 1, "nine-point cancellation failed")
    U, T, z = tensors()
    require(sum(dot(row, row) for row in U) < z*z, "horizontal norm")
    require(sum(dot(row, row) for row in T) < 4*z*z, "vertical norm")
    require(dot(CENTER, CENTER) < (2-6*RADIUS)**2 and 6*RADIUS < 2, "box norm")
    for j, expected in ((7, Q(-7227286587, 18891467049455)),
                        (8, Q(1579438095723, 6827915947874450))):
        x = [0]*36
        x[0] = x[j] = 1
        require(Q(evaluate(U, T, x)[0], z*z) == expected, "quartic sign example")
    value, grad = evaluate(U, T, NUM)
    return Q(value, z*z*DEN**4), [Q(v, z*z*DEN**3) for v in grad]


def check():
    require(len(CENTER) == len(ODD) == 36 and CENTER[5] == Q(-1, 10), "bad center")
    require(len(FREE)+len(EVEN) == sum(ROWS.values())+1 == 36, "bad dimensions")
    value, grad = quartic()
    L, H = zip(*(row for n in ROWS for row in ordinary(n)))
    gradients = [matvec(M, CENTER) for M in H]
    J = [a + [2*v[i] for i in FREE] for a, v in zip(L, gradients)]
    J.append([Q(0)]*len(EVEN)+[grad[i] for i in FREE])
    B = inverse(J)[len(EVEN):]
    forms = [dot(v, CENTER) for v in gradients] + [value]
    residual = norm(matvec(B, forms))
    quad = quadratic_bound(B, H)
    fourth = 3456*RADIUS*max(abs(row[-1]) for row in B)
    require(residual < Q(1, 10**23), "center moves too far")
    require(quad < Q(1, 10**10), "quadratic derivative variation too large")
    require(fourth < Q(2, 10**5), "quartic derivative variation too large")
    require(residual < RADIUS/2 and quad+fourth < Q(1, 2), "no contraction")
    print("35 ordinary rows and one quartic row: invertible Jacobian at center")
    print("Displacement < 1e-23, derivative variation < 1e-10 + 2e-5")

    C = [list(cubic(n)) for n in (7, 8)]
    A = [[dot(CENTER, matvec(M, CENTER)) for M in row] for row in C]

    def error(M):
        v = matvec(M, CENTER)
        return (2*RADIUS*sum(abs(v[i]) for i in FREE)
                + RADIUS**2*sum(abs(M[i][j]) for i in FREE for j in FREE))

    errors = [sum(map(error, row)) for row in C]
    bound = max(dot(list(map(abs, row)), errors) for row in inverse(A))
    require(bound < Q(1, 10**10), "cubic block may be singular")
    print("Two cubic rows: preconditioned variation < 1e-10")
    print("Regular zero certified for the 38 limiting equations.")


if __name__ == "__main__":
    check()
