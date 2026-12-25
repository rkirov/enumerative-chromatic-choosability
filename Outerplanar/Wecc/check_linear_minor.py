"""Finite identity checks for PairPieces.md and LinearMinor.md. Requires NumPy.

The wheel 0;(1,2,3,4,5) has an attached triangle (2,3,6).
Test both a real and a virtual seam 23, with nontrivial matchings.
"""
from itertools import combinations
from math import prod

import numpy as np


def keep(f, pins):
    return f.mean(axis=tuple(i for i in range(f.ndim) if i not in pins), keepdims=True)


def centre(f, pins):
    for i in pins:
        f = f - f.mean(axis=i, keepdims=True)
    return f


def close(x, y):
    np.testing.assert_allclose(x, y, rtol=2e-9, atol=2e-10)


def balance(base, k):
    scales = [1.0] * base.ndim
    law = base / base.mean()
    for _ in range(500):
        for i in range(base.ndim):
            p = keep(law, (i,))
            law /= p
            scales[i] = scales[i] / p
        if max(abs(keep(law, (i,)) - 1).max() for i in range(base.ndim)) < 1e-13:
            break
    else:
        raise AssertionError(f"balance failed at k={k}")
    weights = [np.exp(np.log(s) - np.log(s).mean()) for s in scales]
    full = base * prod(weights)
    close(full / full.mean(), law)
    return weights, full


def wheel(k, seed):
    rng = np.random.default_rng(seed)
    V = set(range(7))
    rim = [(1, 2), (2, 3), (3, 4), (4, 5), (1, 5)]
    spokes = [(0, i) for i in range(1, 6)]
    branch = [(2, 6), (3, 6)]
    seam = (2, 3)
    edges = rim + spokes + branch
    if seed % 2:
        edges.remove(seam)
    marks = {}
    for e in edges:
        shape = tuple(k if i in e else 1 for i in range(7))
        marks[e] = np.eye(k)[rng.permutation(k)].reshape(shape)

    def model(p):
        factors = {e: 1 - p*M for e, M in marks.items()}
        weights, full = balance(prod(factors.values()), k)
        return weights, full, factors

    p = (0.31, 0.64, 0.87)[(seed//2) % 3]
    weights, full, factors = model(p)
    logZ = np.log(full.mean())
    side = prod(factors[e] for e in branch) * weights[6]
    message = keep(side, seam)
    bag = (full / side * message).mean(axis=6, keepdims=True)
    close(bag, keep(full, V - {6}))
    # Both directed log messages add in the pair marginal with the edge removed.
    P = factors.get(seam, 1.0)
    opposite = keep(full / (side * P), seam)
    joint = keep(full, seam)
    close(centre(np.log(joint / P), seam),
          centre(np.log(message), seam) + centre(np.log(opposite), seam))
    # Product of the two normalized bag densities divided by the separator.
    close(full, bag * keep(full, {2, 3, 6}) / joint)
    # Eliminate strip 1-2-3-4. The branch is included in its effective factor.
    inside = (message * P * weights[2] * weights[3] * factors[1, 2] *
              factors[3, 4] * factors[0, 2] * factors[0, 3])
    core = {0, 1, 4, 5}
    stripped = keep(inside, {0, 1, 4})
    outside = prod(weights[i] for i in core) * prod(
        v for e, v in factors.items() if set(e) <= core)
    close(keep(full, core), outside * stripped)
    # Query by conditioning on the hub. Drop the field at the hub before
    # computing the normalizer. The latter need not be constant in its label.
    raw = bag / weights[0]
    zh = keep(raw, {0})
    close(zh * weights[0], full.mean())
    for pins in [(2,), (3,), (1, 2), (2, 3), (3, 4), (0, 2), (0, 3)]:
        Q = set(pins) - {0}
        A = prod(factors[0, i] for i in Q)
        omitted = (P * message if pins == seam else
                   factors[pins] if len(pins) == 2 and 0 not in pins else 1)
        num = keep(raw / (prod(weights[i] for i in Q)*omitted*A), Q | {0})
        conditional = num / zh
        direct = bag / (prod(weights[i] for i in Q)*omitted)
        if 0 in pins:
            direct /= A * weights[0]
        else:
            conditional = (conditional * A).mean(axis=0, keepdims=True)
        close(centre(np.log(conditional), pins),
              centre(np.log(keep(direct, set(pins))), pins))
        if len(pins) == 1:
            close(centre(np.log(conditional), pins), -np.log(weights[pins[0]]))

    # Compare the omitted-edge expression with a difference quotient after
    # rebalancing all fields on both sides.
    derivative = -sum((M * (full / factors[e])).mean() for e, M in marks.items()) / np.exp(logZ)
    step = 1e-5
    fd = (np.log(model(p+step)[1].mean()) - np.log(model(p-step)[1].mean())) / (2*step)
    np.testing.assert_allclose(fd, derivative, rtol=1e-7, atol=1e-7)


def overlap_check(k, seed):
    # Exercise connected cancellation for a small polymer with hard zeros
    # and signed interactions by summing actual connected edge sets.
    rng = np.random.default_rng(seed)
    edges = list(combinations(range(4), 2))
    g = []
    for i, e in enumerate(edges):
        M = np.eye(k)[rng.permutation(k)]
        f = (1 - M) * np.exp(rng.normal(size=(k, k))*0.1) - 1
        if i % 2:
            f = f * 0.4
        g.append(f.reshape(tuple(k if a in e else 1 for a in range(4))))

    def kruskal(mask):
        roots = list(range(4))
        tree = 0
        for i, (x, y) in enumerate(edges):
            if mask >> i & 1 and roots[x] != roots[y]:
                tree |= 1 << i
                roots = [roots[x] if v == roots[y] else v for v in roots]
        return tree

    def term(mask):
        return prod(f for i, f in enumerate(g) if mask >> i & 1)

    direct = packed = 0
    for mask in range(1 << len(edges)):
        tree = kruskal(mask)
        if tree.bit_count() == 3:
            direct += term(mask)
            if tree == mask:
                packed += term(mask) * prod(1+f for i, f in enumerate(g)
                    if not (mask >> i & 1) and kruskal(mask | (1 << i)) == mask)
    close(direct, packed)


if __name__ == "__main__":
    for s in range(36):
        wheel(3 + (s//6) % 2, s)
        overlap_check(3 + s % 4, s)
    print("36 balanced wheels, 252 conditional tests, 36 pressure derivatives, "
          "36 connected expansions OK")
