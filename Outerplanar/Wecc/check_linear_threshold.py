"""Small checks for LinearThreshold.md, sections 2-4.

For random lists on small graphs: insert the colours one at a time, compare the four systems of section 3, and check
that every step is the stated replacement. Partition averages are enumerated and balanced by iterative scaling.
"""
import random

import numpy as np

EPS = 0.001


def mat(a, b):
    """The matrix of two lists, mixed with the constant one."""
    k = len(a)
    sa, sb = set(a), set(b)
    d = k - len(sa & sb)
    r = k / (k - 1)
    m = np.full((k, k), r)
    for i in range(k):
        for j in range(k):
            if a[i] == b[j]:
                m[i, j] = 0
            elif a[i] not in sb and b[j] not in sa:
                m[i, j] = r * (1 - 1 / d)
    assert np.allclose(m.sum(0), k) and np.allclose(m.sum(1), k)
    return (1 - EPS) * m + EPS


def value(n, edges, mats):
    """The least log partition average over centred fields."""
    k = mats[0].shape[0]
    z = np.ones((k,) * n) / k**n
    for (u, v), m in zip(edges, mats):
        sh = [1] * n
        sh[u] = sh[v] = k
        z = z * m.reshape(sh)
    c = 0.0
    for _ in range(1000):
        err = 0.0
        for v in range(n):
            m = z.sum(axis=tuple(w for w in range(n) if w != v))
            s = np.log(m * k / m.sum())
            err = max(err, abs(s).max())
            c -= s.mean()
            sh = [1] * n
            sh[v] = k
            z = z * np.exp(-s).reshape(sh)
        if err < 1e-13:
            break
    assert err < 1e-11
    return np.log(z.sum()) - c


def check(n, edges, k, colours, rng):
    lists = [sorted(rng.sample(range(colours), k)) for _ in range(n)]
    lab = [[("old", c) for c in l] for l in lists]
    below = [[sum(c < m for c in l) for m in range(colours + 1)] for l in lists]
    total = sum(len(set(lists[u]) - set(lists[v])) for u, v in edges)
    start = value(n, edges, [mat(lab[u], lab[v]) for u, v in edges])
    steps = 0
    for m in range(colours):
        for j in range(k):
            p, q = ("old", m), ("new", j)
            kind = ["Z" if p in l and q in l else "A" if q in l else "B" if p in l else "-" for l in lab]
            assert [x == "B" for x in kind] == [m in l and below[v][m] == j for v, l in enumerate(lists)]
            if "B" not in kind:
                continue

            def swap(l):
                return [q if c == p else p if c == q else c for c in l]

            def hybrid(al, be):
                out = []
                for u, v in edges:
                    pair = {kind[u], kind[v]}
                    flip = (al and pair == {"A", "Z"}) or (be and pair == {"B", "Z"})
                    out.append(mat(swap(lab[u]) if flip else lab[u], lab[v]))
                return value(n, edges, out)

            f = {(a, b): hybrid(a, b) for a in (0, 1) for b in (0, 1)}
            assert abs(f[0, 0] - f[1, 1]) < 1e-9 and abs(f[0, 1] - f[1, 0]) < 1e-9
            lab = [swap(l) if x == "B" else l for l, x in zip(lab, kind)]
            if not any({kind[u], kind[v]} == {"A", "B"} for u, v in edges):
                new = value(n, edges, [mat(lab[u], lab[v]) for u, v in edges])
                assert abs(new - f[0, 1]) < 1e-9
            steps += 1
    assert all(set(l) == {("new", i) for i in range(k)} for l in lab)
    end = value(n, edges, [mat(lab[u], lab[v]) for u, v in edges])
    return steps, (start - end) * k * k / max(total, 1)


def main():
    rng = random.Random(1)
    k4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    wheel = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (2, 3), (3, 4), (1, 4)]
    steps, ratios = 0, []
    for n, edges, k, colours, reps in [(4, k4, 4, 6, 8), (4, k4, 6, 8, 6), (5, wheel, 5, 7, 4)]:
        for _ in range(reps):
            s, r = check(n, edges, k, colours, rng)
            steps += s
            ratios.append(r)
    print(f"{len(ratios)} systems, {steps} replacements: all equalities hold")
    print(f"change of F times k^2 / D: between {min(ratios):.3f} and {max(ratios):.3f}")


if __name__ == "__main__":
    main()
