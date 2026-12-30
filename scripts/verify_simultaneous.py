"""Rational certificate for simultaneous.md. Python 3.9+, no dependencies."""

from fractions import Fraction as Q
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial

# Row-major order on ODD. Coefficients at the fixed indices stay constant.
EVEN = tuple(combinations_with_replacement((2, 4, 6), 2))
ODD = tuple(product((2, 4, 6, 8, 10), (1, 3, 5, 7, 9)))
SPECIAL = (((2, 4, 1), (4, 2, -1)), ((2, 8, 1),))
FIXED = (3, 9, 13, 17, 18, 19, 23, 24)
FREE = tuple(i for i in range(len(ODD)) if i not in FIXED)
CENTER = tuple(Q(x, 10**11) for x in (
    -49382182688, 85447399265, 32494913588, 100000000000, 347958685072,
    34945127901, 139310864546, 120343998451, 106049954989, 100000000000,
    114615816623, -3773768818, 193576715807, 400000000000, 193010983172,
    168820232151, 66667505100, 200000000000, 500000000000, -100000000000,
    -216871740683, -209861864383, 68956956644, 300000000000, -100000000000,
))
RADIUS = Q(1, 10**8)
ROWS = {3: 1, 4: 1, 5: 3, 6: 4, 7: 6, 8: 8}


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


@cache
def legendre(d):
    """Shifted Legendre coefficients in ordinary powers."""
    return tuple((-1)**(d-k)*comb(d, k)*comb(d+k, k) for k in range(d+1))


@cache
def multiply(d, i):
    """Coefficients of L_d(x) x^i/i! in the basis x^j/j!, starting at j=i."""
    return tuple(c * (factorial(i+k)//factorial(i))
                 for k, c in enumerate(legendre(d)))


@cache
def primitive(word):
    """Ordered integral ending at a variable upper limit, in divided powers."""
    if not word:
        return (1,)
    a = primitive(word[:-1])
    d = word[-1]
    if d == 0:
        return (0,) + a
    b = [0] * (len(a) + d + 1)
    for i, v in enumerate(a):
        if v:
            for k, c in enumerate(multiply(d, i)):
                b[i+k+1] += v*c
    return tuple(b)


def scale(n):
    # The sum of the degrees is at most 30 in both certificates.
    return factorial(n+30)//factorial(n)


@cache
def moment(word):
    """scale(n) times the mean of this product under uniform order statistics."""
    n = len(word)
    require(sum(word) <= 30, "increase the common denominator")
    return sum(v*(factorial(n+30)//factorial(i))
               for i, v in enumerate(primitive(word)) if v)


def marked(n, places, degrees):
    word = [0]*n
    for i, d in zip(places, degrees):
        word[i] = d
    return moment(tuple(word))


def low_inversions(remaining, bound):
    """All permutations with fewer than bound inversions, with their counts."""
    if not remaining:
        yield (), 0
    for i in range(min(len(remaining), bound)):
        for rest, k in low_inversions(remaining[:i]+remaining[i+1:], bound-i):
            yield (remaining[i],) + rest, k+i


@cache
def residues(n, pins):
    """Count permutations by inversions mod 3 with prescribed position/value pairs."""
    if not n:
        return (1, 0, 0)
    if pins and pins[0][0] == 0:
        choices, pins = [pins[0][1]], pins[1:]
    else:
        choices = [k for k in range(n) if all(j != k for i, j in pins)]
    counts = [0]*3
    for k in choices:
        rest = tuple((i-1, j-(j > k)) for i, j in pins)
        for r, v in enumerate(residues(n-1, rest)):
            counts[(r+k) % 3] += v
    return tuple(counts)


def contract(n, weights, extra=None, width=5):
    """Quadratic form from two odd slots, optionally one prescribed even slot.

    weights maps (source positions, target ranks) to the total signed
    multiplicity of permutations. The first two positions are in increasing
    order. Both assignments of the two modes are included by the matrix sum.
    """
    @cache
    def vector(axis, positions):
        degrees = range(2, 2*width+1, 2) if axis == 0 else range(1, 2*width, 2)
        tail = () if extra is None else (extra[axis],)
        return tuple(marked(n, positions, (i, j)+tail)
                     for i, j in product(degrees, repeat=2))

    # Group by source before taking outer products of the two moment vectors.
    table = [[0]*(width**2) for _ in range(width**2)]
    for left, targets in weights.items():
        u = vector(0, left)
        v = [0]*(width**2)
        for right, count in targets.items():
            for l, x in enumerate(vector(1, right)):
                v[l] += count*x
        for k, x in enumerate(u):
            if x:
                row = table[k]
                for l, y in enumerate(v):
                    row[l] += x*y

    def value(i, j):
        return table[(i//width)*width + j//width][(i % width)*width + j % width]
    return [[Q(value(i, j)+value(j, i), 2*scale(n)**2) for j in range(width**2)]
            for i in range(width**2)]


def ordinary(n, rows=ROWS, even=EVEN, width=5):
    """Rows of the linear and quadratic terms in n! times each probability."""
    pairs = tuple(combinations(range(n), 2))
    weights = [{pair: {} for pair in pairs} for _ in range(rows[n])]
    linear = [[0]*len(even) for _ in weights]
    degrees = sorted({d for ab in even for d in ab})
    single = {(i, a): marked(n, (i,), (a,)) for i in range(n) for a in degrees}
    for p, k in low_inversions(tuple(range(n)), rows[n]):
        for l, (a, b) in enumerate(even):
            linear[k][l] += sum(single[i, a]*single[p[i], b] for i in range(n))
        for i, j in pairs:
            row = weights[k][i, j]
            r = p[i], p[j]
            row[r] = row.get(r, 0) + 1
    for row, w in zip(linear, weights):
        yield [Q(x, scale(n)**2) for x in row], contract(n, w, width=width)


def cubic(n, special=SPECIAL, width=5):
    """Quadratic matrices for the derivatives in the two special directions."""
    for size in range(3):
        for src in combinations(range(n), size):
            for dst in permutations(range(n), size):
                counts = residues(n, tuple(zip(src, dst)))
                require(len(set(counts)) == 1, "residue cancellation failed")
    weights = {}
    for i, j in combinations(range(n), 2):
        for l in range(n):
            if l in (i, j):
                continue
            src = i, j, l
            targets = weights[src] = {}
            for dst in permutations(range(n), 3):
                c0, _, c2 = residues(n, tuple(sorted(zip(src, dst))))
                if c0 != c2:
                    targets[dst] = c0-c2
    for direction in special:
        matrices = [(sign, contract(n, weights, (a, b), width)) for a, b, sign in direction]
        yield [[sum(s*M[i][j] for s, M in matrices) for j in range(width**2)]
               for i in range(width**2)]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def matvec(M, x):
    return [dot(row, x) for row in M]


def norm(x):
    return max(map(abs, x))


def inverse(M):
    n = len(M)
    A = [list(row)+[Q(i == j) for j in range(n)] for i, row in enumerate(M)]
    for i in range(n):
        pivot = next((k for k in range(i, n) if A[k][i]), None)
        require(pivot is not None, "singular matrix")
        A[i], A[pivot] = A[pivot], A[i]
        A[i] = [x/A[i][i] for x in A[i]]
        for k in range(n):
            if k != i and A[k][i]:
                A[k] = [x-A[k][i]*y for x, y in zip(A[k], A[i])]
    return [row[n:] for row in A]


def form(M):
    return dot(CENTER, matvec(M, CENTER))


def check():
    require(len(CENTER) == len(ODD) == 25 and CENTER[3] == 1, "bad center")
    require(len(FREE)+len(EVEN) == sum(ROWS.values()) == 23, "bad dimensions")
    L, H = zip(*(row for n in ROWS for row in ordinary(n)))
    gradients = [matvec(M, CENTER) for M in H]
    J = [a + [2*v[i] for i in FREE] for a, v in zip(L, gradients)]
    # Project out the six linear variables by keeping the last 17 rows.
    B = inverse(J)[len(EVEN):]
    residual = norm(matvec(B, list(map(form, H))))
    require(residual < Q(1, 10**9), "center moves too far")
    # Bound the derivative variation after preconditioning, in infinity norm.
    columns = [tuple(M[i][j] for M in H) for i in FREE for j in FREE]
    variation = 2*RADIUS*max(sum(abs(dot(row, c)) for c in columns) for row in B)
    require(variation < Q(1, 10**5), "no contraction")
    print("23 ordinary rows: invertible Jacobian at center")
    print("Projected center displacement < 1e-9, derivative variation < 1e-5")

    C = [list(cubic(n)) for n in (7, 8)]
    A = [[form(M) for M in row] for row in C]
    # Each entry varies by at most this amount in the certified box.
    def error(M):
        y = matvec(M, CENTER)
        return (2*RADIUS*sum(abs(y[i]) for i in FREE)
                + RADIUS**2*sum(abs(M[i][j]) for i in FREE for j in FREE))
    errors = [sum(map(error, row)) for row in C]
    bound = max(dot(list(map(abs, row)), errors) for row in inverse(A))
    require(bound < Q(1, 10**6), "cubic block may be singular")
    print("Residue cancellation verified for every pinning of 0, 1 or 2 slots")
    print("2 cubic rows: preconditioned variation < 1e-6")
    print("Regular zero certified for the 25 limiting equations.")

    # Separate exploratory check. No size-nine existence claim uses this.
    for src in combinations(range(9), 3):
        for dst in permutations(range(9), 3):
            counts = residues(9, tuple(zip(src, dst)))
            require(len(set(counts)) == 1, "size-nine cancellation failed")
    print("At size 9 even pinning three positions leaves the residues balanced.")


if __name__ == "__main__":
    check()
