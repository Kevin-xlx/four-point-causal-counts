"""Finite checks of the signed sums in dimension.md using only integer arithmetic."""

from collections import defaultdict
from itertools import combinations
from math import comb


def counts(n):
    m = n // 2
    return m * (m - 1) + 1 if n % 2 else (m - 1) ** 2


def insertions(n, target):
    """Choose the odd commutator's inversion sequence and optional anchor."""
    odd = n if n % 2 else n - 1
    a = [0]
    for j in range(2, odd + 1):
        z = min(target, (j - 2) // 2)
        target -= z
        a.append(z)
    assert target == 0 or (n % 2 == 0 and target <= n // 2 - 2)
    return a, target


def reflected(n, target):
    """Expand the commutator and, for even n, the last successive-rank difference."""
    a, anchor = insertions(n, target)
    v_order = [0]
    words = [((0,), 1)]
    for i, rank in enumerate(a[1:], 1):
        v_order.insert(i - rank, i)
        words = [
            term
            for w, sign in words
            for term in ((w + (i,), sign), ((i,) + w, -sign))
        ]
    if n % 2:
        return [(w, tuple(v_order), sign) for w, sign in words]
    result = []
    for offset, factor in [(0, 1), (1, -1)]:
        new = v_order.copy()
        new.insert(len(new) - anchor - offset, n - 1)
        result.extend((w + (n - 1,), tuple(new), factor * s) for w, s in words)
    return result


def unrestricted(n, target):
    """Realize a prescribed nonpath discordance count and alternate all edge swaps."""
    inc = []
    for j in range(n, 2, -1):
        shift = target >= j - 2
        inc.append(shift)
        if shift:
            target -= j - 2
    assert not target
    orders = [[0, 1], [0, 1]]
    for i, shift in enumerate(reversed(inc), 2):
        axis = (i - 1) % 2
        right = orders[axis][-1] == i - 1
        for r in (axis, 1 - axis):
            chosen = right ^ bool(shift and r != axis)
            orders[r].insert(i if chosen else 0, i)
    terms = []
    for mask in range(2 ** (n - 1)):
        u, v = (axis.copy() for axis in orders)
        sign = 1
        for i in range(n - 1):
            a = (u, v)[i % 2]
            j, k = a.index(i), a.index(i + 1)
            assert abs(j - k) == 1
            if mask >> i & 1:
                a[j], a[k] = a[k], a[j]
                sign = -sign
        terms.append((tuple(u), tuple(v), sign))
    return terms


def check_restrictions(n, terms):
    """Bipartitions suffice because every finer restriction factors through one."""
    for mask in range(1, 2 ** (n - 1)):
        restricted = defaultdict(int)
        for u, v, sign in terms:
            state = tuple(
                tuple(i for i in w if (mask >> i & 1) == part)
                for w in (u, v)
                for part in (0, 1)
            )
            restricted[state] += sign
        assert not any(restricted.values())


def check_leading_power(n, k, terms, fold):
    signed = [0] * (comb(n, 2) + 1)
    for u, v, sign in terms:
        # In the reflected case sum the 2**n sign choices without normalization.
        for mask in range(2**n if fold else 1):
            order = []
            for i in u:
                order.insert(0 if mask >> i & 1 else len(order), i)
            value = sum(v.index(i) > v.index(j) for i, j in combinations(order, 2))
            signed[value] += sign
    assert not any(signed[:k])
    assert abs(signed[k]) == (2 if fold else 1)


def check():
    if not __debug__:
        raise RuntimeError("Assertions are required. Run without -O.")
    for n in range(2, 8):
        for build, size in [
            (reflected, counts(n)),
            (unrestricted, comb(n - 1, 2) + 1),
        ]:
            for k in range(size):
                terms = build(n, k)
                check_restrictions(n, terms)
                check_leading_power(n, k, terms, build is reflected)
    print("Verified both signed constructions and every bipartition through n=7.")


if __name__ == "__main__":
    check()
