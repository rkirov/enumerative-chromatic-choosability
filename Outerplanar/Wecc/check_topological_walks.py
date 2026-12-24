"""Finite audit for the walk recurrence in TopologicalDichotomy.md.
Run with Python 3.10+. No dependencies. Tests count walks, not colourings.
"""
from itertools import combinations, permutations, product

LIMIT = 6


def add_path(count, old, seq):
    # Grade by edge length. A path with m internal vertices multiplies m+1
    # polynomials. Dividing by the variable at the end gives internal cost.
    p = {0: 1}
    for i, j in zip(seq, seq[1:]):
        q = {}
        for a, x in p.items():
            for b, y in old[i, j].items():
                if a + b <= LIMIT:
                    q[a+b] = q.get(a+b, 0) + x*y
        p = q
        if not p:
            return
    for a, x in p.items():
        count[a] = count.get(a, 0) + x


def audit(n, edges, rank):
    adj = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    pm = {(i, j): ({1: 1} if j in adj[i] else {}) for i, j in permutations(range(n), 2)}
    for r in sorted(set(rank)):
        batch = [i for i in range(n) if rank[i] == r]
        later = [i for i in range(n) if rank[i] > r]
        # Each segment endpoint or intermediate is distinct, so the
        # recurrence can be updated in place for surviving pairs only.
        for i, j in combinations(later, 2):
            for m in range(1, len(batch)+1):
                for path in permutations(batch, m):
                    add_path(pm[i, j], pm, (i, *path, j))
            pm[j, i] = pm[i, j].copy()
    cnt = {ij: {} for ij in pm}
    def dfs(path):
        x = path[0]
        if len(path)-1 == LIMIT:
            return
        for y in adj[path[-1]]:
            if y == x:
                continue
            interior = path[1:]
            # Test repeats against their most recent prior occurrence.
            if y in path:
                pos = len(path)-1-path[::-1].index(y)
                if max(rank[v] for v in path[pos+1:]) <= rank[y]:
                    continue
            if all(rank[z] < rank[y] for z in interior):
                p = cnt[x, y]
                p[len(path)] = p.get(len(path), 0)+1
            if rank[y] < rank[x]:
                dfs(path+[y])
    for i in range(n):
        dfs([i])
    assert pm == cnt, (n, edges, rank, pm, cnt)
    return sum(sum(p.values()) for p in pm.values())


if __name__ == "__main__":
    cases = walks = 0
    for n in range(2, 6):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            edges = [e for j, e in enumerate(pairs) if mask >> j & 1]
            for cuts in product((0, 1), repeat=n-1):
                rank = [sum(cuts[:i]) for i in range(n)]
                walks += audit(n, edges, rank)
                cases += 1
    print(f"{cases} graph and batch cases, {walks} walks up to length {LIMIT}, exact counts agree")
