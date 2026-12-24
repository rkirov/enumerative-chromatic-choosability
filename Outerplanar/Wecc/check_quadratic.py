"""Enumerate marked labels for the local estimates in QuadraticTopological.md.

Run with Python 3 and NumPy. Small alphabets are used to check identities
and inequalities. No graph threshold is inferred from these examples.
"""
from itertools import combinations

import numpy as np


ALPHA = 1 / 8
U = 0
PINS = (1, 2, 3)
S = (U,) + PINS


def subsets(vertices):
    for n in range(len(vertices) + 1):
        yield from combinations(vertices, n)


def differences(f, marked):
    # Replace a marked axis by the k^2 ordered pairs of labels on it.
    for v in marked:
        shape = list(f.shape)
        shape[v] **= 2
        f = (np.expand_dims(f, v+1) - np.expand_dims(f, v)).reshape(shape)
    return np.abs(f)


def anchored(f, marked, site=False):
    # Return J_B (or the max of both cases of (7), before rescaling).
    if not marked:
        return np.abs(f).max()
    keep = tuple(sorted(marked + ((U,) if site else ())))
    values = differences(f, marked).max(axis=tuple(v for v in S if v not in keep))
    return max(np.moveaxis(values, i, 0).reshape(values.shape[i], -1).mean(axis=1).max()
               for i in range(len(keep)))


def norms(f, site=False):
    return {b: anchored(f, b, site) / ALPHA**len(b) for b in subsets(PINS)}


def moment(c, *indices):
    return sum(x for b, x in c.items() if all(i in b for i in indices))


def prod_bound(a, b, marked):
    return sum(a[c] * b[tuple(v for v in marked if v not in c)] for c in subsets(marked))


def le(x, y):
    assert x <= y * (1 + 1e-10) + 1e-12, (x, y)


def check_product(f, g, site):
    a, b, c = (norms(x, site) for x in (f, g, f*g))
    for marked in subsets(PINS):
        le(c[marked], prod_bound(a, b, marked))


def sample(k, seed):
    rng = np.random.default_rng(seed)
    shape = (k,) * len(S)
    # All arguments can be shared, including spectators. Alternate dense
    # and sparse log interactions. The starting fields need not be balanced.
    f, g = rng.normal(size=(2,) + shape)
    if seed % 2:
        f *= rng.random(shape) < .15
        g *= rng.random(shape) < .20
    check_product(f, g, True)
    check_product(f[:1], g[:1], False)
    raw = {b: ALPHA**(1-len(b)) * anchored(f, b) for b in subsets(S) if len(b) > 1}
    scale = .002 / sum(raw.values())
    f *= scale
    old = {b: scale * value for b, value in raw.items()}
    H = f - f.mean(axis=U, keepdims=True)
    H -= H.mean(axis=PINS, keepdims=True)
    s = rng.uniform(.8, 1.2, size=(k, 1, 1, 1))
    s /= s.mean()
    a = {b: (old[(U,) + b] if b else 0.) for b in subsets(PINS)}
    le(abs(H).max(), 2 * k * ALPHA * sum(moment(old, U, i) for i in PINS))
    kh = norms(H, True)
    for b in subsets(PINS):
        if b:
            le(kh[b], a[b])

    hard = np.exp(H)
    soft = hard.copy()
    # Choose a small mixture so the moment hypotheses hold with the actual
    # row and column deviations. Also test (11) on unmodified hard zeros.
    upper = 1.
    for i in PINS:
        p = (1-np.eye(k)[rng.permutation(k)]) * k/(k-1)
        mat = p.reshape(tuple(k if v in (U, i) else 1 for v in S))
        le(anchored(np.broadcast_to(mat, shape), (i,), True), 6/k)
        hard *= mat
        mixed = 1 + 1e-4 * (mat - 1)
        soft *= mixed
        upper *= mixed.max()
        a[i,] += 1e-4 * 6 / (k * ALPHA)
    # Test (12) on the hard product too, with rescaled singleton masses.
    for product, weights, bound in (
        (soft, a, upper),
        (hard, {b: (a[b]+(1-1e-4)*6/(k*ALPHA) if len(b)==1 else a[b]) for b in a},
         (k/(k-1))**len(PINS)),
    ):
        power = {b: float(not b) for b in weights}
        exp_weights = power.copy()
        for n in range(1, len(PINS)+1):
            power = {b: prod_bound(power, weights, b)/n for b in weights}
            exp_weights = {b: exp_weights[b]+power[b] for b in weights}
        for b, value in norms(product, True).items():
            le(value, np.exp(abs(H).max()) * bound * exp_weights[b])

    le(moment(a), 1/128)
    I = (s * soft).mean(axis=U, keepdims=True)
    omega = norms(I-1)
    ell = norms(np.log(I))
    le(moment(omega), .25)
    updated = f.mean(axis=U, keepdims=True) + np.log(I)
    new = {b: ALPHA * value for b, value in norms(updated).items()}
    for i, j in combinations(PINS, 2):
        ai, aj, loss = moment(a, i), moment(a, j), moment(a, i, j)
        le(moment(omega, i), 4 * ai)
        le(moment(omega, i, j), 4 * (loss + ai*aj))
        le(moment(ell, i, j), 8 * loss + 264 * ai*aj)
        le(moment(new, i, j), moment(old, i, j) + 33 * ai*aj)


if __name__ == "__main__":
    for alphabet in (3, 4, 5, 6):
        for trial in range(20):
            sample(alphabet, trial)
    print("80 systems, three pins, every marked subset and anchor checked")
