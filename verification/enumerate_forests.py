"""Independent checks: edge subsets, cofactors, switches and patch reconstruction."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import comb
from random import Random

from frontier import counts


def grid(k, n):
    adj = []
    for x in range(k*n):
        i, j = divmod(x, n)
        adj.append(tuple(sorted(u*n + v for u, v in
                                ((i-1, j), (i+1, j), (i, j-1), (i, j+1))
                                if 0 <= u < k and 0 <= v < n)))
    return adj, [(x, y) for x, row in enumerate(adj) for y in row if x < y]


def trees(adj, subset):
    # Bareiss on a cofactor of the induced Laplacian; pivots of a
    # positive semidefinite matrix need no exchanges for this test.
    v = sorted(subset)
    assert v
    if len(v) == 1:
        return 1
    m = [[len(set(adj[x]) & subset) if x == y else -int(y in adj[x])
          for y in v[:-1]] for x in v[:-1]]
    last = 1
    for i in range(len(m) - 1):
        pivot = m[i][i]
        if not pivot:
            return 0
        for x in range(i+1, len(m)):
            for y in range(i+1, len(m)):
                a = pivot*m[x][y] - m[x][i]*m[i][y]
                m[x][y], rem = divmod(a, last)
                assert not rem
        last = pivot
    return m[-1][-1]


def cofactors(k, n):
    adj, _ = grid(k, n)
    N = k*n
    V = set(range(N))
    result = [0]*(N+1)
    for m in range(1 << (N-1)):
        a = {x for x in V if m >> x & 1}
        if a:
            z = trees(adj, a)*trees(adj, V-a)
            result[len(a)] += z
            result[N-len(a)] += z
    return result


def partition(N, edges):
    label = list(range(N))
    for x, y in edges:
        a, b = label[x], label[y]
        if a == b:
            return None
        label = [a if z == b else z for z in label]
    assert len(set(label)) == N - len(edges)
    return frozenset(x for x in range(N) if label[x] == label[0])


def link(x, y):
    return (x, y) if x < y else (y, x)


def active(adj, red, edges):
    result = {}
    for x, row in enumerate(adj):
        used = [y for y in row if link(x, y) in edges]
        if len(used) != 1:
            continue
        same = [y for y in row if (y in red) == (x in red)]
        other = [y for y in row if (y in red) != (x in red)]
        if other and used[0] == same[0]:
            result[x] = (same[0], other[0])
    return result


def change(red, edges, moves, x):
    y, z = moves[x]
    return red ^ {x}, (edges - {link(x, y)}) | {link(x, z)}


def patch(adj, n, red, edges, w):
    # No need to know which face of the patch points toward a solid square.
    r, c = divmod(w, n)
    K = {x for x in range(len(adj))
         if max(abs(x//n-r), abs(x%n-c)) <= 1}
    boxes = sorted((x, y) for x in K for y in adj[x] if x < y and y in K)
    assert len(boxes) <= 12
    before = sum((e in edges) << j for j, e in enumerate(boxes))
    new = {e for e in edges if w not in e}
    assert len(new) < len(edges)
    for x, y in boxes:
        if w in (x, y) or (x in red) != (w in red) or (y in red) != (w in red):
            continue
        if (x, y) not in new and partition(len(adj), new | {(x, y)}) is not None:
            new.add((x, y))
    parent = min(x for x in adj[w] if (x in red) == (w in red))
    new.add(link(w, parent))
    assert len(new) == len(edges)
    assert partition(len(adj), new) == partition(len(adj), edges)
    updated = active(adj, red, new)
    assert w in updated
    assert set(updated) ^ set(active(adj, red, edges)) <= K
    restored = (new - set(boxes)) | {e for i, e in enumerate(boxes) if before >> i & 1}
    assert restored == edges
    return frozenset(new)


def distance(x, y, n):
    return abs(x//n-y//n) + abs(x%n-y%n)


def legal_sites(k, n, red):
    V = set(range(k*n))
    sites = set()
    for r in range(1, k-1):
        for c in range(1, n-1):
            o = r*n+c
            block = {(r+i)*n+c+j for i in (-1, 0, 1) for j in (-1, 0, 1)}
            if block & red and block - red:
                continue
            targets = (V-red) if o in red else red
            d = min(distance(x, o, n) for x in targets)
            for v in targets:
                if distance(v, o, n) == d:
                    for step in (-1, 1, -n, n):
                        w, z = v+step, v+2*step
                        if (z in V and (abs(step) == n or v//n == z//n)
                                and distance(z, o, n) == d-2 and distance(v, z, n) == 2):
                            assert (w in red) == (z in red) == (o in red)
                            sites.add(w)
    return sorted(sites)


def audit(k, n):
    N = k*n
    V = frozenset(range(N))
    adj, E = grid(k, n)
    a = [0]*(N+1)
    trees_count = trees(adj, V)
    total_cut, jumps, installs = 0, 0, 0
    states = {}
    for c in combinations(E, N-2):
        s = partition(N, c)
        if s is None:
            continue
        edges = frozenset(c)
        L = [(x, y) for x, y in E if (x in s) != (y in s)]
        total_cut += len(L)
        cols = [x % n for e in L for x in e]
        lo, hi = min(cols), max(cols)
        assert hi-lo+1 <= len(L)+1
        for t in range(lo+1, hi):
            assert 0 < sum(x in s for x in range(t, N, n)) < k
        if 3*min(len(s), N-len(s)) >= N:
            assert 3*len(L) >= k
            if 3*(hi-lo+1) < n:
                assert any(lo*k <= size <= (hi+1)*k for size in (len(s), N-len(s)))
        for w in legal_sites(k, n, s):
            patch(adj, n, s, edges, w)
            installs += 1
        for red in (s, V-s):
            raw = active(adj, red, edges)
            states[(red, edges)] = raw
            a[len(red)] += 1
            assert len(raw) <= 2*len(L)
    assert total_cut == (N-1)*trees_count
    assert a == counts(k, n) == cofactors(k, n)
    for frozen in [set(), {0, 1}, {0, N-1}]:
        up = defaultdict(Fraction)
        down = defaultdict(Fraction)
        cubes = [defaultdict(Counter), defaultdict(Counter)]
        for (red, edges), raw in states.items():
            mark = tuple(sorted(red & frozen))
            usable = set(raw)-frozen
            for x in usable:
                r, e = change(red, edges, raw, x)
                nxt = states[(r, e)]
                assert change(r, e, nxt, x) == (red, edges)
                assert set(raw) ^ set(nxt) <= set(adj[x])
                z = Fraction(1, max(len(usable), len(set(nxt)-frozen)))
                if x in red:
                    down[(len(red)-1, mark)] += z
                else:
                    up[(len(red), mark)] += z
                jumps += 1
            for parity in (0, 1):
                sites = {x for x in usable if (x//n+x%n) % 2 == parity}
                base, shape = red, edges
                for x in sites & red:
                    base, shape = change(base, shape, raw, x)
                cubes[parity][base, shape, len(sites)][len(sites & red)] += 1
        assert up == down
        for family in cubes:
            for (_, _, b), ctr in family.items():
                assert ctr == {i: comb(b, i) for i in range(b+1)}
    print(f"{k}x{n}: T={trees_count} oriented={sum(a)} "
          f"moves={jumps} plants={installs} X={a}", flush=True)
    return installs


def sample():
    rng = Random(3049)
    t, double, changed = 0, 0, 0
    for k, n in [(5, 9), (8, 11), (10, 13)]:
        adj, E = grid(k, n)
        N = k*n
        for _ in range(30):
            rng.shuffle(E)
            # Uniformity is not asserted: this only constructs stress cases.
            parent = list(range(N))
            edges = []
            for x, y in E:
                a, b = parent[x], parent[y]
                if a != b:
                    edges.append((x, y))
                    parent = [a if v == b else v for v in parent]
            edges.pop(rng.randrange(N-1))
            red = partition(N, edges)
            sites = legal_sites(k, n, red)
            old = frozenset(edges)
            fixed = []
            for w in sites:
                new = patch(adj, n, red, frozenset(edges), w)
                changed += (new != frozenset(edges))
                t += 1
                if all(max(abs(w//n-y//n), abs(w%n-y%n)) >= 3 for y in fixed):
                    old = patch(adj, n, red, old, w)
                    fixed.append(w)
            double += (len(fixed) >= 2)
            assert set(fixed) <= set(active(adj, red, old))
    assert double and changed and t
    print(f"larger boards: plants={t} nonidentity={changed} multiple={double}")


if __name__ == "__main__":
    assert __debug__, "Run without optimization"
    cases = [(1, 8), (2, 4), (2, 5), (2, 6), (3, 3), (3, 4)]
    assert sum(audit(*g) for g in cases) > 0
    sample()
    print("edge subsets = Laplacian cofactors = frontier; reversibility and patches: PASS")
