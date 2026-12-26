"""Exact certificates for StarStrips.md. Run with Python 3 and NumPy, assertions enabled."""
from collections import defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import prod

import numpy as np

# ln is correctly rounded (Decimal). Keep 15 decimal places, with a full unit
# outward on each side. The input bound gives 0 <= log(x) < 100.
SCALE = 10**15


@lru_cache(None)
def log_bounds(x):
    assert type(x) is int and 1 <= x <= 10**40
    with localcontext() as ctx:
        ctx.prec = 40
        n = int(Decimal(x).ln()*SCALE)
    return n-1, n+1


def transport(mass, target, allowed, sizes, bounds=log_bounds):
    """Lower bound for mean conditional entropy minus mean log(sizes).

    Each row has one to three output coordinates, with the same required marginal
    in each coordinate. Only the proposal and choice of pivots use floats.
    """
    total = sum(mass)
    k = len(target)
    assert sum(target) == total and all(type(m) is int and m > 0 for m in mass)
    assert all(type(t) is int for t in target)
    mask = np.array(allowed, bool)
    arity = mask.ndim-1
    assert mask.shape == (len(mass),)+(k,)*arity and arity in (1,2,3)
    assert len(sizes) == len(mass)
    q = mask.astype(float)
    rows = np.array(mass).reshape((-1,)+(1,)*arity)
    for _ in range(40):
        q *= rows/q.reshape(len(mass), -1).sum(1).reshape(rows.shape)
        for axis in range(1,arity+1):
            v = q.swapaxes(axis,-1)
            v *= target/v.reshape(-1,k).sum(0)
    # Repair one coordinate at a time by moving mass between cells that
    # agree in every other coordinate. Verify with Python integers.
    Q = 10**10
    n = np.array([int(round(x*Q)) for x in q.flat], dtype=object).reshape(q.shape)
    for row, m in zip(n.reshape(len(mass),-1), mass):
        row[row.argmax()] += m*Q-sum(row)
    for axis in range(1,arity+1):
        v = n.swapaxes(axis,-1)
        for j in range(1,k):
            best = np.minimum(v[...,0],v[...,j])
            pos = np.unravel_index(best.argmax(), best.shape)
            diff = target[j]*Q-sum(v[...,j].flat)
            v[pos+(j,)] += diff
            v[pos+(0,)] -= diff
    assert all(type(x) is int and x >= 0 for x in n.flat)
    assert not n[~mask].any()
    for axis in range(1,arity+1):
        assert list(n.swapaxes(axis,-1).reshape(-1,k).sum(0)) == [Q*t for t in target]
    bound = 0
    for row, m, size in zip(n.reshape(len(mass),-1), mass, sizes):
        assert sum(row) == m*Q
        bound += m*Q*(bounds(m*Q)[0]-bounds(size)[1])
        bound -= sum(v*bounds(v)[1] for v in row if v)
    return F(bound, SCALE*Q*total)


def report(name, margins):
    assert min(margins) > 0, (name, min(margins))
    print(name, len(margins), 'minimum lower bound in millionths',
          int(min(margins)*10**6), flush=True)


# A plain row partitions the positions 0,1,2. Two-row blocks use Lemma T.
S = (((0, 0), (1, 0), (2, 0)),)
T = tuple(((i, 0),) for i in range(3))
P = tuple((T[i], tuple(x for x in S[0] if x != (i, 0))) for i in range(3))
e, f, g = ((0, 0), (1, 0)), ((0, 1), (2, 0)), ((1, 1), (2, 1))
units = [(1, u) for u in (S, (), T, *P)] + [
    (2, u) for u in ((f,), (e, f), (f, g), (e, f, g))]


def weight(case, k, t):
    """K = K3,3, A = A, P = A+. The end bits choose 0 or rho."""
    x, y, z = t
    n = k - len(set(t))
    if isinstance(case, tuple):
        graph, *ends = case
        if graph != 'K' and x == y:
            return 0
        # One kept piece (q, or q1 q2 for P). Clear k-2 for each free ratio.
        w = n*(n-1) if graph == 'P' else n
        for end in ends:
            w *= (k-2)*n + end*(k-1)*(z not in (x,y))
        return w
    if case == 'B+':
        w = (k-len({x,y})) * (k-len({y,z})) - n
    elif case == 'C+':
        w = (k-1)*(k-2)*(k-3) + ((x!=y)+(x!=z)+(y!=z))*(k-2) - (n == k-3)
    else:
        raise ValueError(case)
    return n*(n-1)*w


def cols(blocks):
    row = 0
    for width, block in blocks:
        for col in block:
            yield tuple((i, row+j) for i, j in col)
        row += width


def patterns(s):
    # Multisets of units, keeping only colours in the selected s-set.
    parts = sorted({(w, a) for w, b in units for i in range(1, len(b)+1)
                    for a in combinations(b, i)})
    for r in range(1, s+1):
        for blocks in combinations_with_replacement(parts, r):
            if sum(len(a) for _, a in blocks) == s:
                yield tuple(cols(blocks))


def tests(case, k, pair=True):
    # Sums for intersections of elementary events t_i = j.
    sums = defaultdict(int)
    for t in product(range(k), repeat=3):
        w = weight(case, k, t)
        for a in product(*[(None, x) for x in t]):
            sums[a] += w

    @lru_cache(None)
    def hits(columns):
        total = 0
        for choices in product(*[tuple(u for j in range(1, len(c)+1)
                                       for u in combinations(c, j)) for c in columns]):
            a = [None]*3
            for i, j in sum(choices, ()):
                if a[i] is not None:
                    break
                a[i] = j
            else:
                total += (-1)**(sum(map(len, choices))-len(columns)) * sums[tuple(a)]
        return total

    base = {s: hits(tuple(cols([(1, S)]*s))) for s in (1, 2, 3)}

    def delta(c):
        return base[len(c)]-hits(c)

    for s in (1, 2, 3):
        for c in patterns(s):
            yield delta(c)
            if pair and s == 3:
                yield sum(delta(p) for p in combinations(c, 2)) - (k-2)*delta(c)


def tail(case, k, pair):
    # Degree <= 8 for a nonempty set of constrained positions, <= 9 with k-2.
    rows = [list(tests(case, j, pair)) for j in range(k, k+10)]
    for d in range(10):
        assert min(rows[0]) >= 0, (case, k, d, min(rows[0]))
        rows = [[y-x for x, y in zip(a, b)] for a, b in zip(rows, rows[1:])]
    print(case, 'tail from', k, 'OK', flush=True)


def structures(rows, colors, start=0):
    if rows == colors == 0:
        yield ()
    for idx in range(start, len(units)):
        w, b = units[idx]
        if w <= rows and len(b) <= colors:
            for rem in structures(rows-w, colors-len(b), idx):
                yield ((w, b),) + rem


def small(case, k, pair):
    ts = [t for t in product(range(k), repeat=3) if weight(case, k, t)]
    N = [weight(case, k, t) for t in ts]
    n = [k-len(set(t)) for t in ts]
    W = [x*(x-1) for x in n] if pair else n
    total = sum(N)
    tt = np.array(ts)
    margins = []
    for st in structures(k, k):
        if st == ((1, S),)*k:
            continue
        allowed = np.ones((len(ts), k), dtype=bool)
        for y, c in enumerate(cols(st)):
            for i, j in c:
                allowed[:, y] &= tt[:, i] != j
        if pair:
            allowed = allowed[:, :, None] & allowed[:, None, :] & ~np.eye(k, dtype=bool)
        assert allowed.reshape(len(ts), -1).any(1).all()
        assert total % k == 0
        margins.append(transport(N, [total//k]*k, allowed, W))
    report((case, k, 'pair' if pair else 'single'), margins)


def cases():
    for graph in ('K', 'A'):
        for i, j in combinations_with_replacement(range(2), 2):
            yield graph, i, j
    yield ('P',)


def cofactor(case, k, x, y, z):
    """Other pieces, cleared of denominators at end ratios 0 and rho."""
    graph, *ends = case
    if graph != 'K' and x == y:
        return 0
    n = k-len({x, y, z})
    if graph == 'P':
        return n*(n-1)
    return prod((k-2)*n + i*(k-1)*(z not in (x, y)) for i in ends)


def ratios(case, k):
    # z=0. X sums over x,y avoiding 0. Y sums over x,y avoiding 1.
    a, b, c, d = [cofactor(case, k, x, y, 0)
                  for x, y in [(0,0), (0,1), (1,1), (1,2)]]
    X = (k-1)*(c+(k-2)*d)
    Y = a+2*(k-2)*b+(k-2)*c+(k-2)*(k-3)*d
    assert X > 0 and Y > 0
    lower = 2*X-Y if k == 5 else (k+1)*X-(k-1)*Y
    return lower, (k-1)*Y-(k-3)*X, (k-1)*Y-(k-2)*X


def dom(case, k, end):
    # Seven deficit tests in section 4. Current ratio = r/h.
    u = k*k-3*k+3
    r, h = (k-1, k-2) if end else (u-1, u)
    a, b, c, d = [cofactor(case, k, x, y, 0) *
                  (h*(k-len({x,y,0})) + r*(0 not in (x,y)))
                  for x, y in [(0,0), (0,1), (1,1), (1,2)]]
    return (-a-(k-3)*b+c+2*(k-2)*d, a+(2*k-3)*b-c-(k-2)*d,
            2*b-a, 2*b-c, 2*d-c, 2*d-b, 2*b-d)


def strip_tail(fn, k):
    # All degrees <= 9.
    rows = [fn(j) for j in range(k, k+10)]
    for degree in range(10):
        assert min(rows[0]) >= 0, (degree, rows[0])
        rows = [[y-x for x,y in zip(a,b)] for a,b in zip(rows, rows[1:])]


def exposed(case, k, r, p, split, z):
    # Primary labels 0..p-1, empty labels p..2p-1 with corresponding displaced
    # colours. The first 'split' rows displace in the first column.
    left, right = list(range(k)), list(range(k))
    for j in range(p):
        (left if j < split else right)[j] = p+j
        left[p+j] = right[p+j] = -1
    mass, target, allowed, sizes = [], [0]*k, [], []
    for x, y in product(range(k), repeat=2):
        w = cofactor(case, k, x, y, z)
        if not w:
            continue
        ref = [0 if j in (x,y) else w*(r.numerator if j == z else r.denominator)
               for j in range(k)]
        target = [a+b for a,b in zip(target, ref)]
        mass.append(sum(ref))
        sizes.append(k-len({x,y}))
        allowed.append([j not in (left[x], right[y]) for j in range(k)])
    return transport(mass, target, allowed, sizes)


def finite(k):
    margins = []
    for case in cases():
        if k == 4 and case[0] == 'P':
            continue
        for p in range(1, k//2+1):
            for split,r in product(range(p+1), (1-F(1,k*k-3*k+3), F(k-1,k-2))):
                m = sum(exposed(case,k,r,p,split,z) for z in range(k))/k
                margins.append(m)
    report(('exposed',k), margins)


def short_chains():
    # The graph of sigma is a disjoint union of loops (0) and directed paths
    # of lengths 1, 2, 3. Enumerate all possible intersections of L with it.
    margins = []
    for count in range(1,5):
        for parts in combinations_with_replacement(range(4), count):
            if sum(max(1,i) for i in parts) != 4:
                continue
            edges = []
            n = 0
            for length in parts:
                edges.extend([(n+j,n+j+1) for j in range(length)] or [(n,n)])
                n += length+1
            for size in range(5):
                for inside in combinations(range(n),size):
                    if parts == (0,0,0,0) and size == 4:
                        continue
                    L = inside + tuple(range(n,n+4-size))
                    mask, sizes = [], []
                    for i,j in product(range(4),repeat=2):
                        mask.append([c not in (edges[i][0], edges[j][1]) for c in L])
                        sizes.append(3 if i==j else 2)
                    for r in (F(1,2),F(2)):
                        mass = [r.numerator if i==j else r.denominator
                                for i,j in product(range(4),repeat=2)]
                        margins.append(transport(mass,[sum(mass)//4]*4,mask,sizes))
    report('short chains',margins)


def qlog(q, sign):
    """Lower bound on sign * q log q."""
    if not q:
        return 0
    a, b = log_bounds(q.numerator)
    c, d = log_bounds(q.denominator)
    return q*(a-d if sign == 1 else c-b)/SCALE


@lru_cache(None)
def gain(k, s, t, pattern):
    """Lower bound on Ent(plan) - Ent(C) at a grid point."""
    special, start = {'H1': ([(0,1)],2), 'H2': ([(1,0)],2),
                      'H3': ([(0,1),(1,0)],3), 'C0': ([],1)}[pattern]
    zeros = special+[(j,j) for j in range(start,k)]
    a = [s*(k-1)]+[t+k-2]*(k-1)
    b = [t*(k-1)]+[s+k-2]*(k-1)
    x = np.ones((k,k))
    for cell in zeros:
        x[cell] = 0
    for _ in range(60):
        x *= (np.array(a, float)/x.sum(1))[:, None]
        x *= np.array(b, float)/x.sum(0)
    plan = [[F(round(v*10**9),10**9) for v in row] for row in x]
    # Fix row sums, then transfer between columns in a common allowed row.
    for r in range(k):
        j = next(j for j in range(k) if (r,j) not in zeros)
        plan[r][j] += a[r]-sum(plan[r])
    for j in range(1,k):
        r = next(
            r for r in range(k) if (r,0) not in zeros and (r,j) not in zeros)
        diff = b[j]-sum(row[j] for row in plan)
        plan[r][j] += diff
        plan[r][0] -= diff
    assert list(map(sum,plan)) == a and list(map(sum,zip(*plan))) == b
    assert all(v >= 0 for row in plan for v in row)
    assert all(plan[i][j] == 0 for i,j in zeros)
    return (sum(qlog(v,-1) for row in plan for v in row)
            + (k-1)*(qlog(s,1)+qlog(t,1)))


def peeling(k):
    stack = ([(F(1,3), F(4,3), F(6,7), F(3,2))] if k == 4 else
             [(F(1,2), F(2,3), F(12,13), F(4,3))])
    accepted = 0
    while stack:
        a,b,c,d = stack.pop()
        gap = (k-1)*((b-a)**2/a+(d-c)**2/c)/8

        def ok(s,t):
            u,v,w,z = [gain(k,s,t,p)-gap for p in ('H1','H2','H3','C0')]
            return min(u+v, u+v+(k-2)*w, z, z+(k-1)*w) > 0

        if all(ok(s,t) for s,t in product((a,b),(c,d))):
            accepted += 1
        elif b-a >= d-c:
            assert b-a > F(1,1000)
            stack.extend([(a,(a+b)/2,c,d), ((a+b)/2,b,c,d)])
        else:
            stack.extend([(a,b,c,(c+d)/2), (a,b,(c+d)/2,d)])
    print('peeling', k, accepted, 'rectangles', flush=True)


def irreducible():
    """Connected supports on p0,p1,p2,q0,q1,q2, modulo graph symmetries."""
    supports = [m for m in range(1,64) if (m & 7 and m & 56) or m in (6,48)]
    perms = [(a,b,c,d,e,f) for a,d in [(0,3),(3,0)]
             for b,c in [(a+1,a+2),(a+2,a+1)] for e,f in [(d+1,d+2),(d+2,d+1)]]
    act = [{m: sum(1 << p[i] for i in range(6) if m >> i & 1)
            for m in supports} for p in perms]

    def rec(cols, rows, pool):
        if not any(rows):
            key = tuple(sorted(cols))
            if all(tuple(sorted(d[m] for m in cols)) >= key for d in act):
                yield key
            return
        # Complete the first deficient vertex in nondecreasing mask order.
        i = next(i for i,v in enumerate(rows) if v)
        for m in pool:
            if m >> i & 1 and all(rows[j] for j in range(6) if m >> j & 1):
                yield from rec(cols+[m], [v-((m >> j) & 1) for j,v in enumerate(rows)],
                               [u for u in pool if m & u and (u >= m or not (u >> i & 1))])

    yield from rec([], [4]*6, supports)


def clique(lists):
    if not lists:
        yield ()
        return
    first, *rest = lists
    for x in first:
        reduced = []
        for L in rest:
            # Match the common colours first and pair the remaining colours in order.
            y = x if x in L else sorted(set(L)-set(first))[sorted(set(first)-set(L)).index(x)]
            reduced.append([v for v in L if v != y])
        for tail in clique(reduced):
            yield (x,)+tail


def aplus():
    margins = []
    for cols in irreducible():
        if len(cols) == 4:
            continue
        L = [[j for j,m in enumerate(cols) if m >> i & 1] for i in range(6)]
        roots = list(clique([L[i] for i in (1,2,4,5)]))
        assert len(set(roots)) == len(roots) == 24
        for i,values in zip((1,2,4,5),zip(*roots)):
            assert all(values.count(v) == 6 for v in L[i])
        assert all(len(set(t)) == 4 for t in roots)
        mask = [[[x not in t[2:] and y not in t[:2] and x != y
                  for y in L[3]] for x in L[0]] for t in roots]
        margins.append(transport([1]*24,[6]*4,mask,[4]*24))
    assert len(margins) == 2338
    report('A+ four', margins)


if __name__ == '__main__':
    assert __debug__
    short_chains()
    for k in (4,5):
        peeling(k)
    for case in cases():
        if case[0] != 'P':
            X, Y = [sum(cofactor(case,4,x,y,0) for x,y in product(range(4),repeat=2)
                        if j not in (x,y)) for j in (0,1)]
            assert F(1,3) <= F(X,Y) <= F(4,3)
        assert min(ratios(case,5)) >= 0
        strip_tail(lambda k: ratios(case,k), 6)
        for end in (0,1):
            strip_tail(lambda k: dom(case,k,end), 7)
    print('ratios and conditional domination OK', flush=True)
    for k in (4,5,6):
        finite(k)
    for case in cases():
        if case[0] != 'P':
            tail(case, 6, False)
            for k in (4,5):
                small(case, k, False)
    for end in range(2):
        case = ('P', end)
        tail(case, 7, True)
        for k in (5,6):
            small(case, k, True)
            if end == 0:
                small(case, k, False)
    for case in ('B+', 'C+'):
        tail(case, 6, True)
        small(case, 5, True)
    aplus()
