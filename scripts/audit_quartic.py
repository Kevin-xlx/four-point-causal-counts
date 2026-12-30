"""Independent modular regression test for the degree-four row at size nine.

Use ordinary monomial integration and enumerate completions of four pins.
Keep all admissible pin sets. Compute the gradient by reversing the four
successive applications of the coefficient matrix to the horizontal tensor.
This checks the certificate implementation, not the existence proof on its own.
"""

from itertools import combinations, permutations, product
from math import comb, factorial
from random import Random

P = 1_000_003
D = 6
WORDS = tuple(product(range(D), repeat=4))
INVERSE = tuple(pow(i, -1, P) if i else 0 for i in range(60))
ORDERS = tuple(permutations(range(4)))


def admissible(s):
    # Three consecutive free ranks give a factor 1 + q + q^2 at a cube root.
    return all(k - j <= 3 for j, k in zip((-1,) + s, s + (9,)))


SLOTS = tuple(s for s in combinations(range(9), 4) if admissible(s))


def inversions(p):
    return sum(x > y for i, x in enumerate(p) for y in p[i+1:])


def weights():
    """For each pin map compute the residue-zero minus residue-two count.

    Split inversions into pinned pairs, free pairs and mixed pairs. At one
    pin there are i free positions before it and j free ranks below its
    image. Among these, c free points are counted on both sides. This pin
    participates in i+j-2c mixed inversions.
    """
    free = list(permutations(range(5)))
    inv = [inversions(p) for p in free]
    cross = {
        (i, j): [i+j-2*sum(z < j for z in p[:i]) for p in free]
        for i, j in product(range(6), repeat=2)
    }
    by_order = [(p, [v+inversions(p) for v in inv]) for p in ORDERS]
    gaps = [tuple(v-k for k, v in enumerate(s)) for s in SLOTS]
    table = []
    for s in gaps:
        row = []
        for col, t in enumerate(gaps):
            for order, base in by_order:
                a, b, c, d = [cross[s[i], t[j]] for i, j in enumerate(order)]
                w = sum((1, 0, -1)[(x+y+z+v+l) % 3]
                        for x, y, z, v, l in zip(a, b, c, d, base))
                if w:
                    row.append((col, order, w))
        table.append(row)
    return table


def polynomials(degrees):
    return [
        tuple((-1)**(d-i)*comb(d, i)*comb(d+i, i) % P for i in range(d+1))
        for d in degrees
    ]


def moments(slots, polys):
    """Ordinary polynomial coefficients, integrating from left to right."""
    def visit(k, start, f):
        stop = slots[k] if k < 4 else 9
        for i in range(start, stop):
            f = [0] + [v * INVERSE[j] % P for j, v in enumerate(f, 1)]
        if k == 4:
            yield sum(f) * factorial(9) % P
            return
        for g in polys:
            h = [0] * (len(f) + len(g))
            for i, v in enumerate(f):
                if v:
                    for j, w in enumerate(g):
                        h[i+j+1] += v*w
            h = [v * INVERSE[j] % P for j, v in enumerate(h)]
            yield from visit(k+1, stop+1, h)
    return list(visit(0, 0, [1]))


def target_indices(order):
    # A pin at horizontal rank i is mapped to vertical rank order[i].
    result = []
    for word in WORDS:
        vertical = [0] * 4
        for i, j in enumerate(order):
            vertical[j] = word[i]
        a, b, c, d = vertical
        result.append(((a*D+b)*D+c)*D+d)
    return result


def sites(axis):
    """Flat indices of tensor fibers parallel to one chosen axis."""
    stride = D**(3-axis)
    return [
        tuple(k+j*stride for j in range(D))
        for k in range(D**4) if k//stride % D == 0
    ]


def evaluate_direct(x):
    vertical = [moments(s, polynomials(range(1, 12, 2))) for s in SLOTS]
    indices = {p: target_indices(p) for p in ORDERS}
    fibers = [sites(k) for k in range(4)]
    gradient = [0] * D**2
    total = 0
    for s, row in zip(SLOTS, weights()):
        v = [0] * D**4
        for col, p, w in row:
            data = vertical[col]
            for k, j in enumerate(indices[p]):
                v[k] += w * data[j]
        v = [y % P for y in v]
        u = moments(s, polynomials(range(2, 13, 2)))
        history = []
        for group in fibers:
            history.append(u)
            new = [0] * D**4
            for line in group:
                for j, dst in enumerate(line):
                    new[dst] = sum(u[src] * x[D*i+j]
                                   for i, src in enumerate(line)) % P
            u = new
        total += sum(a*b for a, b in zip(u, v))
        for group, u in reversed(list(zip(fibers, history))):
            new = [0] * D**4
            for line in group:
                for i, src in enumerate(line):
                    for j, dst in enumerate(line):
                        gradient[D*i+j] += u[src] * v[dst]
                        new[src] += x[D*i+j] * v[dst]
            v = [y % P for y in new]
    return total % P, [g % P for g in gradient]


def check():
    from quartic_nine import tensors, evaluate

    rng = Random(113)
    x = [rng.randrange(1, P) for _ in range(D**2)]
    expected, derivative = evaluate_direct(x)
    U, T, z = tensors()
    value, grad = evaluate(U, T, x)
    scale = pow(z, -2, P)
    if value * scale % P != expected:
        raise ArithmeticError("quartic value disagrees with the independent computation")
    if [g * scale % P for g in grad] != derivative:
        raise ArithmeticError("quartic gradient disagrees with the independent computation")
    print("Size-nine quartic and all 36 derivatives verified modulo", P)


if __name__ == "__main__":
    check()
