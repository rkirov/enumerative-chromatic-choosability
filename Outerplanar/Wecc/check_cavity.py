#!/usr/bin/env python3
"""Numerical stress tests for MinorDichotomy.md, independent of the Lean build.

Uses NumPy. Small alphabets deliberately exercise the proposed construction
well below its sufficient threshold. Convergence of this iteration is not
assumed in the proof, which uses a fixed point on a compact box.
"""

from itertools import combinations, permutations, product as cartesian
from math import log
import numpy as np


def mean_to(f, bag, pins):
    return f.mean(axis=tuple(i for i, v in enumerate(bag) if v not in pins))


def lift(f, scope, bag):
    return f.reshape(tuple(f.shape[scope.index(v)] if v in scope else 1 for v in bag))


def high(f):
    """Projection onto terms involving at least two coordinates."""
    g = f.copy()
    for i in range(f.ndim):
        g -= f.mean(axis=tuple(j for j in range(f.ndim) if j != i), keepdims=True)
    return g + (f.ndim - 1) * f.mean()


def product(bag, edges, k, omit=()):
    out = np.ones((k,) * len(bag))
    for edge, mat in edges.items():
        if set(edge) <= set(bag) and not set(edge) <= set(omit):
            out *= lift(mat, edge, bag)
    return out


def switch(left, right):
    k = len(left)
    right_idx = {c: i for i, c in enumerate(right)}
    extra = iter(sorted(i for i, c in enumerate(right) if c not in left))
    match = [right_idx[c] if c in right_idx else next(extra) for c in left]
    a = k / (k - 1)
    mat = a * (1 - np.eye(k))
    for i, c in enumerate(left):
        if c not in right_idx:
            # Spread the off-diagonal mass to keep all entries <= 1 + 4/k.
            other = np.delete(np.arange(k), i)
            eps = 1 / 16
            mat[i, i] += eps
            mat[i, other] -= eps / (k - 1)
            mat[other, i] -= eps / (k - 1)
            mat[np.ix_(other, other)] += ((1 - np.eye(k-1)) * eps / ((k-1)*(k-2)))
    assert mat.max() <= 1 + 4 / k
    assert mat.min() >= 0
    mat = mat[:, np.argsort(match)]
    assert np.array_equal(mat == 0, np.equal.outer(left, right))
    for axis in (0, 1):
        assert np.max(abs(mat.mean(axis) - 1)) < 1e-12
        assert np.max(abs(mat - 1).sum(axis)) <= 3
    return mat


def check(name, bags, parents, edges, lists, enumerate_all=False):
    k = len(lists[0])
    bags = [tuple(sorted(b)) for b in bags]
    links = [(child, parent) for child, parent in enumerate(parents, 1)]
    sep = {(i, j): tuple(sorted(set(bags[i]) & set(bags[j])))
           for i, j in links + [(j, i) for i, j in links]}
    nbr = [[j for ii, j in sep if i == ii] for i in range(len(bags))]
    mat = {e: switch(lists[e[0]], lists[e[1]]) for e in edges}
    base = [product(b, mat, k) for b in bags]
    fields = {(i, v): np.zeros(k) for i, b in enumerate(bags) for v in b}
    msg = {ij: np.zeros((k,) * len(s)) for ij, s in sep.items()}
    free = {(i, j): product(bags[i], mat, k, s) for (i, j), s in sep.items()}

    def exponent(i, omit=None):
        b = bags[i]
        return (sum(lift(fields[i, v], (v,), b) for v in b)
                + sum(lift(msg[j, i], sep[i, j], b) for j in nbr[i] if j != omit))

    for step in range(500):
        new = {}
        for i, b in enumerate(bags):
            f = base[i] * np.exp(exponent(i))
            for v in b:
                change = np.log(mean_to(f, b, (v,)))
                new[i, v] = fields[i, v] - change + change.mean()
        passed = {ij: high(np.log(mean_to(free[ij] * np.exp(exponent(*ij)),
                                          bags[ij[0]], s))) for ij, s in sep.items()}
        err = max(np.max(abs(cur[key] - val)) for cur, nxt in
                  ((fields, new), (msg, passed)) for key, val in nxt.items())
        if err < 2e-13:
            break
        for cur, nxt in ((fields, new), (msg, passed)):
            for key in cur:
                cur[key] += .55 * (nxt[key] - cur[key])
    else:
        raise AssertionError((name, "iteration stalled", err))

    mb = [np.exp(exponent(i)) for i in range(len(bags))]
    for b, f, m in zip(bags, base, mb):
        m /= (f * m).mean()
        for v in b:
            assert np.max(abs(mean_to(f * m, b, (v,)) - 1)) < 2e-11
    ms = {ij: mean_to(free[ij] * mb[ij[0]], bags[ij[0]], s) for ij, s in sep.items()}
    # Include every point where a separator contains a forbidden pair.
    off = max(np.max(abs(ms[i, j] - ms[j, i])) for i, j in links)
    assert off < 2e-11, (name, off)
    cav = {}
    for e in edges:
        for b, m in zip(bags, mb):
            if set(e) <= set(b):
                c = mean_to(product(b, mat, k, e) * m, b, e)
                if e in cav:
                    assert np.max(abs(c - cav[e])) < 2e-11
                cav[e] = c
    if enumerate_all:
        vertices = tuple(range(len(lists)))
        m = np.ones((k,) * len(lists))
        for b, v in zip(bags, mb):
            m *= lift(v, b, vertices)
        for ij in links:
            m /= lift(ms[ij], sep[ij], vertices)
        assert np.max(abs(high(np.log(m)))) < 2e-11
        for e in edges:
            actual = mean_to(m * product(vertices, mat, k, e), vertices, e)
            assert np.max(abs(actual - cav[e])) < 2e-11
        f = m * product(vertices, mat, k)
        assert abs(f.mean() - 1) < 2e-11
        ent = len(lists) * log(k) - (f[f > 0] * np.log(f[f > 0])).sum() / f.size
        ordinary = product(vertices, dict.fromkeys(edges, 1 - np.eye(k)), k).sum()
        delta = sum(k - len(set(lists[x]) & set(lists[y])) for x, y in edges)
        assert ent + 1e-10 >= log(ordinary) + delta / (32 * k**2)
    print(f"{name:24} steps={step:3} reduced mismatch={off:.1e} "
          f"max cavity error={max(np.max(abs(c - 1)) for c in cav.values()):.4f}")


def verify_labels():
    """Exact enumeration of greedy label choices on lists with one exchange."""
    k = 3
    runs = 0
    for a, b in combinations(range(k + 1), 2):
        count = moved = 0
        for orders in cartesian(permutations(range(k)), repeat=k + 1):
            def inverse(omit):
                labels = [None] * k
                for c, order in enumerate(orders):
                    if c != omit:
                        i = next(i for i in order if labels[i] is None)
                        labels[i] = c
                return labels

            moved += sum(x != y for x, y in zip(inverse(a), inverse(b)))
            count += 1
        # At most two shared colours. When the free sets differ, their
        # union has size at least three, then two, at these choices.
        assert 6 * moved <= (6 + 4 + 6) * count
        runs += count
    print(f"{runs} greedy-labelling comparisons passed")


def main():
    verify_labels()
    rng = np.random.default_rng(617)
    for k in (8, 12):
        bags = [(0, 1, 2, 3), (1, 2, 3, 4)]
        edges = sorted(set().union(*(set(combinations(b, 2)) for b in bags)))
        uniform = [list(range(k)) for _ in range(5)]
        check(f"uniform tetrahedra {k}", bags, [0], edges, uniform, True)
        shifted = [list(range(i, i + k)) for i in range(5)]
        check(f"shifts {k}", bags, [0], edges, shifted, True)
        holes = [rng.choice(k + 3, k, replace=False).tolist() for _ in range(5)]
        check(f"shared triple {k}", bags, [0], edges, holes, True)
        check(f"missing edges {k}", bags, [0], [e for e in edges if e not in
              [(1, 2), (2, 4), (0, 3)]], holes, True)
        check(f"parallel paths {k}", [(0, 1, i) for i in range(2, 5)], [0, 0],
              [(j, i) for i in range(2, 5) for j in (0, 1)], holes, True)
    # A common vertex in many bags. No global array is built here.
    bags = [(0, i, i + 1) for i in range(1, 202)]
    edges = sorted(set().union(*(set(combinations(b, 2)) for b in bags)))
    lists = [rng.choice(18, 12, replace=False).tolist() for _ in range(203)]
    check("201 triangles, one hub", bags, list(range(200)), edges, lists)


if __name__ == "__main__":
    main()
