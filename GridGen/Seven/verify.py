"""External checks for the column hypotheses in Main.lean. See README.md."""
from itertools import product
from pathlib import Path
import json
import re

import numpy as np

import generate

if not __debug__:
    raise RuntimeError("Enable assertions")

data = Path(__file__).with_name("Data.lean").read_text()
assert data == generate.render(), "Regenerate Data.lean"


def table(name):
    return json.loads(re.search(rf'def {name} : .* := data% "(.*)"', data)[1])


def unpack(name, bits):
    return [[(row >> (bits*i)) & ((1 << bits)-1) for i in range(116)]
            for row in table(name)]


idx = {tuple(p): i for i, p in enumerate(table("patterns"))}
matrix = unpack("matrix", 12)
low = unpack("lower", 24)
high = unpack("upper", 24)
replacement = idx[(0, 1, 2, 3, 4, 5, 0)]
assert len(idx) == 116 and max(map(max, high)) <= 10**7


def key(word, cut):
    # The symbol 5 after a palette change denotes a different private colour.
    actual = word[:cut] + tuple(c + (c == 5) for c in word[cut:])
    if not generate.proper(actual):
        return -1
    if len(set(actual)) == 7:
        return replacement
    return idx[generate.orbit(actual)]


def check_cut(cut):
    # cut=0 means a single palette throughout. Otherwise cut is the
    # number of rows before the change. Reflection handles cuts 4, 5, 6.
    ids = np.array([key(s, cut) for s in product(range(6), repeat=7)],
                   dtype=np.int16).reshape((6,)*7)
    q = np.indices((7,)*7, dtype=np.int8)
    wild = (q == 6).any(axis=0)
    valid = np.ones_like(wild)
    for i in range(6):
        valid &= (q[i] != q[i+1]) | (q[i] >= (5 if i == cut-1 else 6))
    if cut:
        hits = (q[cut-1] == 5).astype(np.int8) + (q[cut] == 5)
    minima = []
    for lo, hi in zip(low, high, strict=True):
        # Each partial sum is bounded by 6**7 * 10**7, well inside int64.
        upper = np.array([sum(x*y for x, y in zip(row, hi, strict=True))
                          for row in matrix], dtype=np.int64)
        old = np.full(wild.shape, upper.max(), dtype=np.int64)
        old[(slice(0, 6),)*7] = upper[ids]
        count = np.array(lo + [0], dtype=np.int64)[ids]
        for i in range(7):
            line = count.sum(axis=i, keepdims=True)
            count = np.concatenate([line-count, line], axis=i)
        if cut:
            # Each private colour has marginal at most 4/13, so the mean
            # lower bound is at least (850 - 1200 * 8/13) times scale.
            slack = (count-old-10**7*(850-1200*hits.astype(np.int64)))[valid]
        else:
            # With no wildcard, equality holds for the exact weights by
            # symmetry of the common palette, independently of the box.
            slack = (count-old)[valid & wild]
        minima.append(int(slack.min()))
    assert min(minima) > 0
    print("cut", cut, "minimum slacks by phase", minima)


def check_triples():
    # Conditional on the middle colour, retain r common colours.
    # Each weight lies in [3,4] after rescaling. A path end has weight 4.
    for d, n, m, end in product(range(3), range(4, 7), range(4, 7), range(2)):
        r = n+m-5-d
        if r > min(n, m):
            continue
        for x in product([4] if end else [3, 4], repeat=r):
            for y in product([3, 4], repeat=r):
                num = sum(a*b for a, b in zip(x, y, strict=True))
                den = (sum(x)+4*(n-r)) * (sum(y)+4*(m-r))
                assert 1000*num >= (159-68*d+11*end)*den
    print("conditional triple checks passed")


check_triples()
for boundary in range(4):
    check_cut(boundary)
