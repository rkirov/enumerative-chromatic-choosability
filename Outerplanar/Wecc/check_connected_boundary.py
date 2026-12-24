"""Finite checks of ConnectedBoundary.md. Run with Python 3 and NumPy.

Check the two structural inequalities underlying the cell order and the
two cases of the marked boundary update. Small systems use softened matrices
for the local norm hypotheses. This does not verify the full threshold.
"""
from itertools import combinations

import numpy as np

from check_quadratic import ALPHA, anchored, le, moment, norms, subsets


def component(adj, v, allowed):
    seen, todo = {v}, [v]
    while todo:
        for w in (adj[todo.pop()] & allowed) - seen:
            seen.add(w)
            todo.append(w)
    return seen


def largest_minor_width(adj, vertices):
    # Enumerate all pairs of disjoint connected poles. Then pack pairwise
    # disjoint connected sets adjacent to both, by exhaustive subset DP.
    connected = {}
    for a in subsets(vertices):
        if a and len(component(adj, a[0], set(a))) == len(a):
            connected[frozenset(a)] = set.union(*(adj[v] for v in a)) - set(a)
    best = 0
    for a, b in combinations(connected, 2):
        if a & b or len(vertices) - len(a) - len(b) <= best:
            continue
        counts = {frozenset(): 0}
        for c in connected:
            if c & (a | b) or not (c & connected[a] and c & connected[b]):
                continue
            for used, n in list(counts.items()):
                if not used & c:
                    counts[used | c] = max(counts.get(used | c, 0), n + 1)
                    best = max(best, n+1)
    return best


def check_orders():
    graphs = steps = 0
    for n in range(3, 6):
        vertices = set(range(n))
        for edges in subsets(tuple(combinations(range(n), 2))):
            adj = [set() for _ in vertices]
            for x, y in edges:
                adj[x].add(y)
                adj[y].add(x)
            if component(adj, 0, vertices) != vertices:
                continue
            graphs += 1
            t = largest_minor_width(adj, vertices) + 1
            for x, y in edges:
                ball, order = {x, y}, [x, y]
                while ball != vertices:
                    layer = set.union(*(adj[v] for v in ball)) - ball
                    order.extend(sorted(layer))
                    ball |= layer
                for j in range(2, n):
                    u, pins = order[j], set(order[:j])
                    assert component(adj, x, pins) == pins
                    assert len(adj[u] & pins) <= 2*t
                    past = vertices - pins - {u}
                    # After deleting direct edges from u to the contracted
                    # pins, separate it by a set of past vertices.
                    assert any(len(cut) < t and not any(
                        adj[v] & pins for v in component(adj, u, (past-set(cut)) | {u}) - {u})
                        for cut in subsets(past))
                    steps += 1
    print(graphs, "connected labelled graphs,", steps, "rooted elimination steps")


def check_mark(k, seed, direct):
    rng = np.random.default_rng(seed)
    # Axes 0,1,2 are the site and two surviving free pins. Axis 3
    # represents two assignments of the entire fixed boundary.
    f = rng.normal(size=(k, k, k, 2))
    if seed % 2:
        f *= rng.random(f.shape) < .2
    old = {b: anchored(f, (0,) + b) / ALPHA**len(b)
           for b in subsets((1, 2, 3)) if b}
    scale = .002 / sum(old.values())
    f *= scale
    h = f - f.mean(axis=0, keepdims=True)
    h -= h.mean(axis=(1, 2, 3), keepdims=True)
    s = rng.uniform(.8, 1.2, size=(k, 1, 1, 1))
    s /= s.mean()
    kernel = np.exp(h)
    weights = {b: val*scale for b, val in old.items()}
    eps = 1e-4
    for j in (1, 2, 3) if direct else (1, 2):
        p = (1 - np.eye(k)[rng.permutation(k)]) * k / (k - 1)
        cols = p[:, :f.shape[j]]
        kernel *= 1 + eps * (cols.reshape(tuple(f.shape[v] if v in (0, j) else 1
                                                for v in range(4))) - 1)
        weights[j,] += 6*eps/(k*ALPHA)
    le(moment(weights), 1/128)
    integral = (s * kernel).mean(axis=0, keepdims=True)
    log_i = np.log(integral)
    delta = lambda x: x[..., 1:] - x[..., :1]
    d = {b: anchored(delta(f), b)*ALPHA**(1-len(b))
         for b in subsets((0, 1, 2)) if b}
    yu = moment(d, 0)
    dh = norms(delta(h), site=True)
    le(moment(dh), yu)
    dl = norms(delta(log_i))
    updated = norms(delta(f.mean(axis=0, keepdims=True) + log_i))
    for i in (1, 2):
        loss = moment(d, i, 0)
        ai = moment(weights, i)
        le(moment(dh, i), loss)
        if direct:
            le(moment(dl, i), 16*ai)
        else:
            le(moment(dl, i), 8*loss + 40*ai*yu)
        le(ALPHA * moment(updated, i), moment(d, i) + 33*ai*(direct + yu))


if __name__ == "__main__":
    check_orders()
    for size in (3, 4, 5, 6):
        for trial in range(16):
            for edge in (False, True):
                check_mark(size, trial, edge)
    print("128 marked updates, both boundary cases checked")
