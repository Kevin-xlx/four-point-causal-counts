"""Exact fourth-order residue equation for nine-point.md. Python 3.9+."""

from functools import cache
from itertools import combinations, permutations, product
from math import factorial

from verify_simultaneous import dot, primitive, require, residues

D = 6
WORDS = tuple(product(range(D), repeat=4))
BASIS = tuple(tuple(1 + (i == 4) - (i == j) for i in range(5))
              for j in range(5))
FACTOR = factorial(57)
DEN = FACTOR // factorial(9)


def positions(g):
    return tuple(sum(g[:i+1])+i for i in range(4))


@cache
def reduce_gaps(g):
    """Coordinates of a pin pattern modulo the two local shuffle relations."""
    if max(g) >= 3:
        return (0,)*5
    if 2 not in g[:-1]:
        require(g in BASIS, "unexpected normal form")
        return tuple(int(g == h) for h in BASIS)
    i = g.index(2)

    def shift(k):
        return reduce_gaps(g[:i] + (2-k, g[i+1]+k) + g[i+2:])

    return tuple(-x-y for x, y in zip(shift(1), shift(2)))


def weight(g, h, p):
    """p[i] is the target slot of the i-th mark in source order."""
    target = positions(h)
    pins = tuple((s, target[k]) for s, k in zip(positions(g), p))
    a, _, c = residues(9, pins)
    return a-c


@cache
def pair(i, j, a, b):
    word = (0,)*i + (a,) + (0,)*j + (b,)
    return tuple((k, v) for k, v in enumerate(primitive(word)) if v)


def compressed(degrees):
    """Five scaled moment tensors. Integrate the two outer pairs inward."""
    output = [[0]*len(WORDS) for _ in BASIS]
    ratios = [FACTOR//factorial(k) for k in range(58)]
    pairs = list(product(degrees, repeat=2))
    for slots in combinations(range(9), 4):
        g = tuple(y-x-1 for x, y in zip((-1,)+slots, slots+(9,)))
        rows = [(row, s) for row, s in zip(output, reduce_gaps(g)) if s]
        if not rows:
            continue
        # Reflect the right pair. Its two degrees have the same parity.
        right = [pair(g[4], g[3], d, c) for c, d in pairs]
        stop = 1+max(line[-1][0] for line in right)
        index = 0
        for a, b in pairs:
            left = pair(g[0], g[1], a, b)
            folded = [sum(x*ratios[i+j+g[2]] for i, x in left)
                      for j in range(stop)]
            for line in right:
                value = sum(y*folded[j] for j, y in line)
                for row, s in rows:
                    row[index] += s*value
                index += 1
    return output


def tensors():
    """Return U, T and the common denominator of each tensor."""
    U = compressed(range(2, 13, 2))
    V = compressed(range(1, 12, 2))
    T = [[0]*len(WORDS) for _ in BASIS]
    for p in permutations(range(4)):
        inverse = [p.index(i) for i in range(4)]
        # Target degrees are read in target order, hence the inverse here.
        indices = [sum(w[j]*D**(3-i) for i, j in enumerate(inverse)) for w in WORDS]
        for g, row in zip(BASIS, T):
            for h, vertical in zip(BASIS, V):
                k = weight(g, h, p)
                if k:
                    for i, j in enumerate(indices):
                        row[i] += k*vertical[j]
    return U, T, DEN


def evaluate(U, T, x):
    """Return the numerator of F and its gradient, omitting DEN**2."""
    require(len(x) == D*D, "bad matrix size")
    value, gradient = 0, [0]*(D*D)
    for left, right in zip(U, T):
        history = []
        for stride in (D**3, D**2, D, 1):
            history.append((left, stride))
            out = [0]*len(WORDS)
            for k in range(len(WORDS)):
                b = (k//stride) % D
                start = k - b*stride
                out[k] = sum(left[start+a*stride]*x[D*a+b] for a in range(D))
            left = out
        value += dot(left, right)
        for left, stride in reversed(history):
            out = [0]*len(WORDS)
            for k, y in enumerate(right):
                b = (k//stride) % D
                start = k - b*stride
                for a in range(D):
                    index = start+a*stride
                    gradient[D*a+b] += left[index]*y
                    out[index] += x[D*a+b]*y
            right = out
    require(dot(gradient, x) == 4*value, "quartic homogeneity failed")
    return value, gradient
