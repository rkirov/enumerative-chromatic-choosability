"""Emit the seven-row transfer certificate using only the Python standard library.

The matrix counts proper six-colour successors by equality pattern up to reversal.
The generated numerical inequalities are checked by the Lean kernel in Checks.lean and Bounds.lean.
"""
from itertools import product
from pathlib import Path
import json


def canonical(word):
    names = {}
    return tuple(names.setdefault(i, len(names)) for i in word)


def orbit(word):
    return min(canonical(word), canonical(reversed(word)))


def proper(word):
    return all(i != j for i, j in zip(word, word[1:]))


def transfer():
    words = [s for s in product(range(6), repeat=7) if proper(s)]
    keys = sorted(set(map(orbit, words)))
    index = {s: i for i, s in enumerate(keys)}
    ids = [index[orbit(s)] for s in words]
    rows = []
    for s in keys:
        row = [0] * len(keys)
        for t, j in zip(words, ids):
            if all(x != y for x, y in zip(s, t)):
                row[j] += 1
        rows.append(row)
    assert len(keys) == 116 and keys[0] == (0, 1, 0, 1, 0, 1, 0)
    return keys, rows, [ids.count(i) for i in range(len(keys))]


def certificate():
    keys, matrix, mult = transfer()
    two = [sum(x == y for x, y in zip(s, s[2:])) for s in keys]
    three = [sum(x == y for x, y in zip(s, s[3:])) for s in keys]
    scale = 10**7
    v = [1] * len(keys)
    lows, highs, offsets = [], [], []
    for radius, c, e in [(0, 0, 0), (1, 23500, 100000),
                         (5, 26000, 105000), (300, 26000, 105000)]:
        lo = [scale] + [x*scale//v[0]-radius for x in v[1:]]
        hi = [scale] + [(x*scale+v[0]-1)//v[0]+radius for x in v[1:]]
        lows.append(lo)
        highs.append(hi)
        base = min(x+c*b for x, b in zip(lo, three))
        strong = min(x+c*b-e*a for x, b, a in zip(lo, three, two))
        upper = max(sum(x*y for x, y in zip(row, hi)) - 285*scale*a
                    for row, a in zip(matrix, two))
        offsets.append([c, e, base, strong, upper])
        v = [sum(x*y for x, y in zip(row, v)) for row in matrix]
    return keys, matrix, mult, two, three, lows, highs, offsets


def render():
    keys, matrix, mult, two, three, lows, highs, offsets = certificate()
    # A single machine-independent natural per row gives constant-time access
    # to entries during kernel reduction. Column zero is least significant.
    def pack(row, width):
        assert len(row) == 116 and max(row) < 2**width
        return sum(x << (width*i) for i, x in enumerate(row))

    out = ["""/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import GridGen.Five.K5.Lit

/-! Seven-row six-colour orbit data. Regenerate with `python3 GridGen/Seven/generate.py`.
The rows use the lexicographically smaller of the two first-occurrence strings.
The distinguished row 0 is the alternating pattern. -/

namespace GridGen.Seven
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
"""]
    for name, data in [('patterns', keys), ('matrix', matrix), ('multiplicity', mult),
                       ('distTwo', two), ('distThree', three), ('lower', lows),
                       ('upper', highs), ('offsets', offsets)]:
        if name in ('matrix', 'upper', 'lower'):
            width = 12 if name == 'matrix' else 24
            data = [pack(row, width) for row in data]
        elif name in ('multiplicity', 'distTwo', 'distThree'):
            out.append(f'def {name} : Nat := {pack(data, 12)}\n')
            continue
        ty = 'List Nat' if isinstance(data[0], int) else 'List (List Nat)'
        lit = json.dumps(data, separators=(',', ':'))
        out.append(f'def {name} : {ty} := data% "{lit}"\n')
    out.append("end GridGen.Seven\n")
    return '\n'.join(out)


if __name__ == "__main__":
    Path(__file__).with_name('Data.lean').write_text(render())
