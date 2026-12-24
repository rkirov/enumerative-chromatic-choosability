"""Compare the triangular field map in TopologicalDichotomy.md with enumeration.

Run with python3 and numpy. This checks identities on small graphs, not the
large-k estimate. The last two labels are the endpoints of the tested edge.
"""
import itertools
import numpy as np

N = 6
BATCHES = ((0, 1), (2, 3), (4, 5))
TEST = BATCHES[-1]
EDGES = ((0,1), (0,2), (0,4), (0,5), (1,3), (1,4), (1,5),
         (2,3), (2,4), (3,5), TEST)


def centre(x):
    return x - x.mean(axis=-1, keepdims=True)


def lift(arr, scope, start=0):
    return arr.reshape(tuple(arr.shape[0] if i in scope else 1 for i in range(start, N)))


def triangular(real, trial=None, fields=None):
    assert (trial is None) != (fields is None)
    k = real[TEST].shape[0]
    s, a, unary = np.zeros((3, N, k))
    factors = list(real.items())
    for batch in BATCHES:
        start = batch[0]
        for i in batch:
            if fields is None:
                s[i] = trial[i]
                a[i] = centre(np.log(s[i])) - unary[i]
            else:
                a[i] = fields[i]
                s[i] = np.exp(a[i] + unary[i])
                s[i] /= s[i].mean()
        if batch == TEST:
            h = np.outer(s[-2], s[-1])
            for scope, val in factors:
                if val is not real[TEST]:
                    h *= val
            return s, a, h / (h * real[TEST]).mean()

        prod = np.ones((k,) * (N-start))
        for i in batch:
            prod *= lift(s[i], (i,), start)
        keep = []
        for scope, val in factors:
            if set(scope).intersection(batch):
                prod *= lift(val, scope, start)
            else:
                keep.append((scope, val))
        pins = tuple(range(start+2, N))
        integral = prod.mean(axis=(0, 1))
        assert integral.min() > 0
        log = np.log(integral)
        factors = keep
        for r in range(1, len(pins)+1):
            for scope in itertools.combinations(pins, r):
                part = log
                for j, v in enumerate(pins):
                    avg = part.mean(axis=j, keepdims=True)
                    part = part - avg if v in scope else avg
                if r == 1:
                    unary[scope[0]] += part.squeeze()
                else:
                    factors.append((scope, np.exp(part.squeeze())))


def enumerate_law(real, a):
    prod = np.ones((a.shape[1],) * N)
    for i in range(N):
        prod *= lift(np.exp(a[i]), (i,))
    for scope, matrix in real.items():
        if scope != TEST:
            prod *= lift(matrix, scope)
    omitted = prod.mean(axis=(0, 1, 2, 3))
    prod *= real[TEST]
    z = prod.mean()
    rho = np.array([np.moveaxis(prod, i, 0).reshape(a.shape[1], -1).mean(axis=1)
                    for i in range(N)]) / z
    return np.log(z), rho, omitted / z


def run(seed, k, batch_index):
    rng = np.random.default_rng(seed)
    ordinary = (1 - np.eye(k)) * (k / (k-1))
    real = {e: ordinary[rng.permutation(k)] for e in EDGES}
    # Mix hard zeros with strictly positive admissible matrices.
    for e in EDGES[::3]:
        if e != TEST:
            real[e] = .6 * real[e] + .4
    s = 1 + centre(rng.uniform(-.12, .12, (N, k)))
    i = BATCHES[batch_index][0]
    s[i] = rng.permutation([2., .5] + [1 - .5/(k-2)]*(k-2))
    _, a, cavity = triangular(real, trial=s)
    recovered, _, _ = triangular(real, fields=a)
    np.testing.assert_allclose(recovered, s, atol=1e-12, rtol=0)
    z, rho, direct = enumerate_law(real, a)
    np.testing.assert_allclose(cavity, direct, atol=1e-12, rtol=0)
    assert np.count_nonzero(real[TEST] == 0) == k
    direction = (s[i] == .5).astype(float) - (s[i] == 2.)
    slope = ((rho[i]-1)*direction).mean()
    shifted = a.copy()
    step = 1e-6
    shifted[i] += step * centre(direction)
    trial, _, _ = triangular(real, fields=shifted)
    assert trial.min() > .5 and trial.max() < 2
    np.testing.assert_allclose(trial[:i+2][np.arange(i+2) != i],
                               s[:i+2][np.arange(i+2) != i], atol=1e-12, rtol=0)
    new_z, _, _ = enumerate_law(real, shifted)
    assert slope < 0 and new_z < z
    np.testing.assert_allclose((new_z-z)/step, slope, atol=1e-6, rtol=0)
    return abs(cavity-direct).max(), abs((new_z-z)/step-slope)


if __name__ == "__main__":
    errors = [run(seed, k, batch) for seed in range(10)
              for k in (6, 7, 8) for batch in range(3)]
    print(len(errors), "cases, max cavity and derivative errors", np.max(errors, axis=0))
