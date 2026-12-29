"""Check determinant and rank formulas over a small prime field through n=6."""

from itertools import combinations, permutations
from math import comb, factorial, prod


P = 421
G = 2  # Primitive element of F_421.


def inversions(word):
    return sum(x > y for j, y in enumerate(word) for x in word[:j])


def compositions(n, r):
    for positions in combinations(range(n), r):
        yield tuple(b-a-1 for a, b in zip((-1,) + positions, positions + (n,)))


def matrices(n, r):
    """Collect each actual permutation once per source subset."""
    subsets = list(combinations(range(n), r))
    index = {s: i for i, s in enumerate(subsets)}
    result = {}
    for perm in permutations(range(n)):
        degree = inversions(perm)
        for i, source in enumerate(subsets):
            target = tuple(perm[k] for k in source)
            order = tuple(sorted(range(r), key=target.__getitem__))
            j = index[tuple(sorted(target))]
            result.setdefault(order, []).append((i, j, degree))
    return result


def eliminate(entries, size, q):
    """Compute rank and, for full-rank matrices, determinant modulo P."""
    rows = [[0]*size for _ in range(size)]
    for i, j, degree in entries:
        rows[i][j] = (rows[i][j] + pow(q, degree, P)) % P
    rank, det = 0, 1
    for j in range(size):
        k = next((k for k in range(rank, size) if rows[k][j]), None)
        if k is None:
            continue
        if k != rank:
            rows[k], rows[rank] = rows[rank], rows[k]
            det = -det
        pivot = rows[rank]
        det = det*pivot[j] % P
        inv = pow(pivot[j], -1, P)
        for h in range(rank+1, size):
            scale = rows[h][j]*inv % P
            if scale:
                rows[h] = [(x-scale*y) % P for x, y in zip(rows[h], pivot)]
        rank += 1
    return rank, det if rank == size else 0


def diagonal(a):
    def qfac(m):
        return prod((pow(G, j, P)-1)*pow(G-1, -1, P) % P for j in range(1, m+1))
    return (prod(qfac(i) for i in a) *
            prod(1-pow(G, j, P) for m in a[:-1] for j in range(2, m+2))) % P


def check():
    assert pow(G, 420, P) == 1
    assert all(pow(G, 420//p, P) != 1 for p in (2, 3, 5, 7))
    checked = 0
    for n in range(7):
        for r in range(n+1):
            groups = matrices(n, r)
            assert len(groups) == factorial(r)
            gaps = list(compositions(n, r))
            size = len(gaps)
            value = prod(map(diagonal, gaps)) % P
            for order, entries in groups.items():
                labels = [tuple(a[i] for i in order) + (a[-1],) for a in gaps]
                sign = (-1)**inversions(labels)
                exponent = comb(n+2, r+2)*inversions(order)
                predicted = sign*value*pow(G, exponent, P) % P
                assert eliminate(entries, size, G) == (size, predicted)
                for d in range(2, n+1):
                    root = pow(G, (P-1)//d, P)
                    rank = sum(a[-1] < d and all(i < d-1 for i in a[:-1])
                               for a in gaps)
                    assert eliminate(entries, size, root)[0] == rank
                checked += 1
    print(f"Verified {checked:,} matrices through n=6 modulo {P}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required. Run without -O.")
    check()
