"""Exact labeled two-forest counts by a colored connectivity frontier.

Columns arrive left to right, each from top to bottom. A state has k open
positions (0 for an unused position); equal nonzero entries are connected.
Their signs are colors. A finished color can never appear again.
No input files or third-party packages are required.
"""
from functools import lru_cache
from math import comb


@lru_cache(maxsize=100000)
def transitions(state, row):
    edge, done = state
    old = edge[row]
    top = edge[row - 1] if row else 0
    result = []
    for sign, flag in ((1, 1), (-1, 2)):
        if done & flag:
            continue
        fresh = sign * (len(edge) + 1)
        for pick in range(4):
            if pick & 1 and sign * old <= 0:
                continue
            if pick & 2 and sign * top <= 0:
                continue
            if pick == 3 and old == top:
                continue  # the second attachment would close a cycle
            after = list(edge)
            if pick & 1:
                after = [fresh if z == old else z for z in after]
            if pick & 2:
                after = [fresh if z == top else z for z in after]
            after[row] = fresh
            closed = done
            if old and not pick & 1 and old not in after:
                # Old can vanish by a relabeling as well as by retirement.
                # If top is old and taken, that connection carried it forward.
                continued = (pick & 2) and old == top
                if not continued:
                    if any(z * old > 0 for z in after):
                        continue
                    closed |= 1 if old > 0 else 2
            name = {0: 0}
            for z in after:
                if z not in name:
                    name[z] = len(name) * (1 if z > 0 else -1)
            result.append(((tuple(name[z] for z in after), closed), sign > 0))
    return tuple(result)


def counts(k, n):
    """Return coefficients by red volume, counting both color orders."""
    assert 1 <= k <= n
    cells = k * n
    # Coefficients never carry: even partial histories number at most
    # 2^(vertices + edges), strictly below the base.
    bits = 3 * cells + 1
    p = {((0,) * k, 0): 1}
    for col in range(n):
        for row in range(k):
            nxt = {}
            for state, mass in p.items():
                shifted = mass << bits
                for target, red in transitions(state, row):
                    nxt[target] = nxt.get(target, 0) + (shifted if red else mass)
            p = nxt
    z = 0
    for (edge, done), mass in p.items():
        pos = len({v for v in edge if v > 0}) + (done & 1)
        neg = len({v for v in edge if v < 0}) + ((done >> 1) & 1)
        if pos == neg == 1:
            z += mass
    mask = (1 << bits) - 1
    a = [(z >> (i * bits)) & mask for i in range(cells + 1)]
    assert not (z >> ((cells + 1) * bits))
    assert a == a[::-1] and a[0] == a[-1] == 0
    assert all(a[1:-1]) and sum(a) <= 2 * comb(2*cells-k-n, cells-2)
    return a


def central(k, n):
    a = counts(k, n)
    m = k * n // 2
    assert k*n % 2 == 0 and a[m] % 2 == 0
    return (a[m] // 2, a[m+1], a[m+2], a[m+3])


if __name__ == "__main__":
    print("unordered counts: grid, H0, H1, H2, H3")
    for k, n in [(1, 10), (2, 6), (2, 30), (3, 4), (3, 10), (4, 4),
                 (4, 12), (5, 6), (6, 6), (6, 10), (7, 8), (8, 8)]:
        print(f"{k}x{n}", *central(k, n), flush=True)
        transitions.cache_clear()
