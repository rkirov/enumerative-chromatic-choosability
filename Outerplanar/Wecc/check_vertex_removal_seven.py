#!/usr/bin/env python3
"""Exact rational certificates for VertexRemovalSeven.md. Standard library only."""

from fractions import Fraction as Q
from functools import cache
from itertools import product

K = Q("6.9999")
N = K - 3
U = Q(".0524")
CAP = Q(".2501")
B = Q(".022")
C = Q(".04873")
PRICE = Q(".06")

# (least E, R, slope correction, loss, r numerators in units of .001)
# Columns: f, [f+L-B], centre (three log branches), then either
# centre with L (E=0) or two side omissions (E>0), again three branches.
# None means the exact stationary point 1/7.
ROWS = [
    (0, Q(".201"), 0, 0, [None, 125, 107, 120, 124, 102, 113, 116]),
    (1, Q(".219"), Q(".065"), Q(".001"), [140, 106, 114, 117, 91, 97, 99]),
    (2, Q(".234"), Q(".22"), Q(".0095"), [134, 104, 112, 115, 90, 96, 97]),
    (4, CAP, Q(".5"), Q(".025"), [126, 101, 108, 111, 87, 93, 95]),
]


def require(test, data):
    if not test:
        raise ArithmeticError(data)


def series(x):
    """Enclose log(x) on [1,2] by ten positive terms and a geometric tail."""
    require(1 <= x <= 2, x)
    z = (x - 1) / (x + 1)
    lo = 2 * sum(z**j / j for j in range(1, 21, 2))
    return lo, lo + 2 * z**21 / (21 * (1 - z**2))


@cache
def logs(x):
    require(0 < x <= 2, x)
    if x >= 1:
        return series(x)
    lo, hi = logs(2 * x)
    l2, h2 = logs(Q(2))
    return lo - h2, hi - l2


def log_lo(x):
    return logs(x)[0]


def log_hi(x):
    return logs(x)[1]


def check_constants():
    require(1 / N < CAP, "cap")
    require((K - 6) / (K + 3 / (1 - 3 * CAP)) >= U, "minimum weight")
    for d in range(2):
        require(Q(".04875") * (1 - 2 / N) * (N + d) >= C * (4 + d) / 2, d)
    for i, j in product(range(8), repeat=2):
        e = i + j
        row = 0 if e == 0 else 1 if e == 1 else 2 if e <= 3 else 3
        R = ROWS[row][1]
        # On a full side use 1-(7-N)max p. Otherwise use (N-i)U.
        full = sum(d == 0 for d in (i, j)) if e < 2 else 0
        q0 = full + U * ((2 - full) * N - e)
        q1 = full * (7 - N)
        if e <= 3:
            require(N**2 > q1, (i, j))
            require(N - q0 <= R * (N**2 - q1), (i, j))
        else:
            require(1 / N <= R, e)


def branches(e):
    # Coefficients of log(1-3x), log(1-2x), constant, index of log branch.
    yield Q(1), 0, 0, None
    if not e:
        yield Q(1, 3), 1, -B, None
    for j in range(3):
        yield Q(2, 3), 0, 0 if e else B, j
    for j in range(3):
        yield (Q(1, 3), 0, -2 * PRICE, j) if e else (0, 1, 0, j)


def check_row(e, R, b, loss, points):
    t = Q(".65") if e else Q(1)
    a = 1 - 2 * R
    tangent_cost = Q(".7") * (1 - t + t * log_hi(t))
    require(PRICE * e >= 7 * loss + tangent_cost, (e, "budget"))
    require(0 < R < Q(1, 3) and a > R, R)
    bounds = []
    for (q, h, offset, j), m in zip(branches(e), points, strict=True):
        def derivative(x):
            return (Q("12.25") + b - (1 + t / 10 * (j in (1, 2))) / x
                    - 3 * q / (1 - 3 * x) - 2 * h / (1 - 2 * x)
                    - (j == 2) * t / 10 / (a - x))

        def lower(x):
            value = ((Q("12.25") + b) * (x - Q(1, 7)) - log_hi(4 * x)
                     + q * log_lo(1 - 3 * x) + h * log_lo(1 - 2 * x) + offset + loss)
            if j is not None:
                value += 2 * log_lo(Q(".95"))
                if j:
                    den = C * (2 * a if j == 1 else Q("2.5") * (a - x))
                    value += t / 10 * (log_lo(den) - log_hi(x))
            return value

        r = Q(1, 7) if m is None else Q(m, 1000)
        s = r + Q(1, 1000)
        tag = (e, q, h, j, r)
        require(0 < r < s < R and derivative(r) <= 0 < derivative(s), tag)
        # The derivative is concave. See the three intervals in the note.
        if m is None:
            require((b, loss, q, h, offset, j, derivative(r)) == (0, 0, 1, 0, 0, None, 0), tag)
            # The left bound is exactly zero since log(1-3/7) = log(4/7).
        else:
            left = lower(r) + (s - r) * derivative(r)
            require(left > 0, (tag, "left"))
            bounds.append(left)
        right = lower(R)
        require(right > 0, (tag, "right"))
        bounds.append(right)
    print(f"row {e}, R = {R}: {len(points)} branches, "
          f"positive bounds >= {min(bounds) * 10**6 // 1} millionths")


if __name__ == "__main__":
    check_constants()
    for row in ROWS:
        check_row(*row)
