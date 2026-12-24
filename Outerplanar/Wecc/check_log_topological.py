"""Local finite checks for LogTopological.md and the padding in LabellingBarrier.md.

From the repository root run python3 -B Outerplanar/Wecc/check_log_topological.py.
Only NumPy is required. These tests do not use a large-k asymptotic assumption.
"""
from itertools import permutations

import numpy as np

from check_quadratic import anchored, le, subsets


def centre(f, axes):
    return f - f.mean(axis=axes, keepdims=True)


def osc(f, axis):
    return np.ptp(f, axis=axis).max()


def local(k, seed):
    # Axis 0 is a. Axis 1 is u. Test every surviving subset of axes 2, 3.
    rng = np.random.default_rng(seed)
    f = rng.standard_normal((k,) * 4)
    if seed % 2:
        f *= rng.random(f.shape) < 0.05
    pins = (1, 2, 3)
    f *= rng.uniform(0.01, 0.2)
    H = centre(centre(f, 0), pins)
    h = np.exp(abs(H).max())
    J = {i: anchored(f, (0, i)) for i in pins}
    B = sum(J.values())
    le(abs(H).mean(axis=0).max(), B)
    le(np.ptp(H, axis=1).mean(axis=0).max(), 2 * k * J[1])
    # For the sharper bound take the mean at a before maximizing the
    # two end labels of u. The maximizing labels may depend on spectators.
    pair = abs(H[:, :, None] - H[:, None, :])
    le(pair.mean(axis=0).max(), J[1])

    # A correlated, full-support distribution with uniform marginals.
    nu = np.full((k,) * 3, 0.25 / k**3)
    nu[tuple(rng.permutation(k) for _ in pins)] += 0.75 / k
    mean_nu = lambda g: (nu * g).sum(axis=pins, keepdims=True)
    le(mean_nu(abs(H)).max(), B)
    product = np.ones_like(f)
    for i in pins:
        P = (1 - np.eye(k)[rng.permutation(k)]) * k / (k-1)
        P = 1 + (P-1) * (1 if i == 1 and seed % 3 == 0 else 0.18)
        shape = [1] * 4
        shape[0] = shape[i] = k
        product *= P.reshape(shape)
    K = np.exp(H) * product
    # Scale the conditional law s K / I to give a uniform marginal at a.
    s = np.ones((k, 1, 1, 1))
    for _ in range(200):
        I = (s*K).mean(axis=0, keepdims=True)
        density = mean_nu(s*K/I)
        if abs(density-1).max() < 1e-12:
            break
        s /= density
        s /= s.mean()
    le(abs(density-1).max(), 1e-10)
    eta = max(abs(K-1).mean(axis=0).max(), mean_nu(abs(K-1)).max())
    le(s.max() * (1-eta), 1 + s.max() * eta)
    # Use the actual suprema in the two-factor proof of (12) at tiny k.
    C = (k/(k-1))**3
    for others in subsets((2, 3)):
        S = (1,) + others
        D = tuple(i for i in pins if i not in S)
        T = sum(J[i] for i in S)
        le(abs(H).mean(axis=D).max(), B + 2*k*T)
        proj = np.log(I).mean(axis=D, keepdims=True)
        rhs = s.max() * C / I.min() * ((1+h*B+2*k*h*T)*6/k + h*J[1])
        le(osc(proj, 1), rhs)
        le(abs(centre(centre(proj, 1), others)).max(), 2*rhs)


def unroll(k, seed):
    rng = np.random.default_rng(seed)
    n = 7
    fields = [rng.standard_normal((1,)*v + (k,) + (1,)*(n-v-1)) for v in range(n)]
    F = sum(fields)
    terms = []
    for a in range(n-1):
        pins = tuple(range(a+1, n))
        H = centre(centre(F, a), pins)
        projected = np.zeros_like(H)
        for v, term in enumerate(terms):
            p = term.mean(axis=tuple(range(v+1, a)), keepdims=True)
            projected += centre(centre(p, a), pins)
        np.testing.assert_allclose(H, projected, atol=2e-13)
        w = np.exp(centre(F, a).mean(axis=pins, keepdims=True))
        K = np.exp(H)
        for i in pins:
            if rng.random() < 0.65:
                shape = [1]*n
                shape[a] = shape[i] = k
                K *= rng.uniform(0.1, 1.4, size=shape)
        b = w.mean(axis=a, keepdims=True)
        terms.append(np.log((w*K/b).mean(axis=a, keepdims=True)))
        F = F.mean(axis=a, keepdims=True) + np.log(b) + terms[-1]


def padding(m, k):
    def project(row):
        def follow(i):
            while m <= row[i] < k:
                i = row[i]
            return row[i]
        return tuple(map(follow, range(m)))

    def dist(a, b):
        return sum(x != y for x, y in zip(a, b))

    rows = [(p, project(p)) for p in permutations(range(k))]
    # Replace original colour 0 by a fresh colour k at the second vertex.
    cols = [(p, project(p)) for p in permutations(range(1, k+1))]
    for x, a in rows:
        assert set(a) == set(range(m))
        for y, b in cols:
            assert set(b) == set(range(1, m)) | {k}
            assert dist(a, b) <= dist(x, y)
    return len(rows) * len(cols)


if __name__ == "__main__":
    for seed in range(128):
        local(3 + seed % 4, seed)
        unroll(2 + seed % 3, seed)
    print("128 local systems, 512 pin projections, 128 elimination sequences OK")
    count = sum(padding(m, 5) for m in range(1, 6))
    print(f"{count} padded labelling pairs OK")
