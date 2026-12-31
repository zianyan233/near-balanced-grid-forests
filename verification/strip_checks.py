"""Exact harmonic bound, cut geometry and extension of balanced cuts."""
from collections import Counter, defaultdict

from enumerate_forests import grid


def walks(k, r, steps):
    start = k//2
    live = {(0, start): 1}
    hits = 0
    for i in range(1, steps+1):
        new = Counter()
        hits *= 4
        for (x, y), mass in live.items():
            for a, b in ((x+1, y), (x-1, y), (x, y+1), (x, y-1)):
                if abs(a) >= r:
                    hits += mass
                elif 0 < b < k:
                    new[a, b] += mass
        live = new
        assert r*r*hits <= (4**i)*start*(k-start)


def connected(s, adj):
    todo = [next(iter(s))]
    seen = set(todo)
    while todo:
        x = todo.pop()
        for y in adj[x]:
            if y in s and y not in seen:
                seen.add(y)
                todo.append(y)
    return len(seen) == len(s)


def cycle(k, n, cut):
    # Dual endpoints use None for the outer face. Parallel edges count.
    def face(i, j):
        return (i, j) if 0 <= i < k-1 and 0 <= j < n-1 else None
    adj = defaultdict(list)
    for x, y in cut:
        i, j = divmod(x, n)
        a = face(i, j)
        b = face(i-1, j) if y == x+1 else face(i, j-1)
        assert a != b
        adj[a].append(b)
        adj[b].append(a)
    assert all(len(x) == 2 for x in adj.values())
    assert connected(set(adj), adj)


def divisions(k, n):
    adj, E = grid(k, n)
    N = k*n
    V = set(range(N))
    tested = widened = 0
    for mask in range(1, 1 << (N-1)):
        red = {x for x in V if (mask >> x) & 1}
        if not connected(red, adj) or not connected(V-red, adj):
            continue
        cut = [(x, y) for x, y in E if (x in red) != (y in red)]
        cycle(k, n, cut)
        tested += 1
        L = len(cut)
        lo = min(x % n for e in cut for x in e)
        hi = max(x % n for e in cut for x in e)
        assert hi-lo <= L
        if 3*min(len(red), N-len(red)) >= N:
            assert k <= 3*L
            if 3*(hi-lo+1) < n:
                assert any(lo*k <= s <= (hi+1)*k for s in (len(red), N-len(red)))
        if len(red) * 2 != N or not (lo > 0 and hi+1 < n):
            continue
        if (0 in red) == (n-1 in red):
            assert 2*(hi-lo+1) >= n
            continue
        m = n+4
        def shift(v):
            return v//n*m+v%n+2
        extended = {shift(x) for x in red}
        for row in range(k):
            if 0 in red:
                extended.update((row*m, row*m+1))
            else:
                extended.update((row*m+m-2, row*m+m-1))
        new_adj, new_E = grid(k, m)
        assert len(extended)*2 == k*m and connected(extended, new_adj)
        assert connected(set(range(k*m))-extended, new_adj)
        assert {(shift(x), shift(y)) for x, y in cut} == {
            (x, y) for x, y in new_E if (x in extended) != (y in extended)}
        widened += 1
    print(f"{k}x{n}: connected cuts={tested}, widened={widened}")
    return widened


def check_branches(n):
    # All labeled trees via their Prufer sequences, without using grid geometry.
    from itertools import product
    cases = 0
    for sequence in product(range(n), repeat=n-2):
        remaining = set(range(n))
        edges = []
        for j, x in enumerate(sequence):
            y = min(remaining - set(sequence[j:]))
            edges.append((x, y))
            remaining.remove(y)
        edges.append(tuple(remaining))
        by_size = defaultdict(list)
        for p, (x, y) in enumerate(edges):
            side = {x}
            for _ in range(n):
                for j, (a, b) in enumerate(edges):
                    if j != p and (a in side or b in side):
                        side.update((a, b))
            assert y not in side
            for u in (side, set(range(n))-side):
                if 2*len(u) <= n:
                    assert all(not u & t for t in by_size[len(u)])
                    by_size[len(u)].append(u)
        cases += 1
    assert cases == n**(n-2)
    print(f"disjoint equal branches: n={n}, trees={cases}")


if __name__ == "__main__":
    assert __debug__
    for k in range(3, 19):
        for r in range(1, 9):
            walks(k, r, 50)
    print("strip walk bound: 128 cases, 50 horizons each")
    assert sum(divisions(*g) for g in [(2, 8), (3, 4), (3, 6), (4, 3), (4, 4)]) > 0
    check_branches(6)
    print("contours, extensions and equal branches: PASS")
