#!/usr/bin/env python3
"""Checks for VertexRemoval.md.  Parts A, B, C use the standard library, part D needs NumPy.  Run:  python3 check_vertex_removal.py [graphs file]

A. constants: the inequality C(s,e,k) > 0 and the two special cases, with 40-digit decimal logarithms
   (margins are > 1e-3, far above the rounding error), and on a grid of p the comparison colour by colour (for every
   t' <= t <= e), gamma >= e*l, and h >= 16 f in the case k = 6;
B. the decomposition Z(G) >= Z(H; reduced weights) + sum_b Z(K_b; zeta_b), exactly, by brute force in rationals,
   on small graphs with random lists, weights and delta;
D. the whole argument at critical weights (floating point): the weights minimising Z / prod g are found for random
   lists on real graphs; there Lemma 1, the bound for P(K_b)/P(H), the lower bound X P(H) + sum Y_b P(K_b) for Z and
   the final comparison with P(G) are tested (few list systems, lists differ in at most two colours);
C. optional: every 2-connected K_{2,4}-minor-free graph in the file (n, adjacency masks) has a removable vertex or
   is K5 or K33; if it has vertices of degree 2, one of these is removable.
"""
import itertools, random, sys
from collections import Counter
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
getcontext().prec = 40


def ln(x): return D(x).ln()


# ---------------------------------------------------------------- A
class Const:
    def __init__(self, s, k):
        self.s, self.k, self.n = s, k, k - s
        n = D(self.n); self.lam = D(k) ** 2 / n
        self.gam = (2 * ln(D(k) / n) - D(s) / n) / s
        self.M = self.n * (k - 2)

    def f(self, p):   # log(1-sp) - log p + lam p - log n - k/n
        p = D(p); return ln(1 - self.s * p) - ln(p) + self.lam * p - ln(self.n) - D(self.k) / self.n

    def g(self, p):
        p = D(p); return -ln(p) + self.lam * p - ln(self.n) - D(self.k) / self.n

    def core(self, e):   # C without the term log s0
        M = D(self.M); d = 1 / M
        return M * self.gam / e + M * ln(1 - d) + ln(d) + (ln(1 - d / 2) if e > 1 else 0) + ln(self.lam) - D(self.s * e) / (2 * M)

    def s0(self, w): w = D(w); return w * ((self.k - 3) * w - 1)

    def C(self, e): return self.core(e) + ln(self.s0(1 - D(self.s) / self.n))


def part_a():
    print("A. constants")
    for s, e, k0 in ((2, 1, 7), (3, 1, 8), (3, 2, 10)):
        vals = {k: Const(s, k).C(e) for k in range(k0, 201)}
        assert all(v > D("0.001") for v in vals.values()) and min(vals, key=vals.get) == k0
        print(f"   C({s},{e},k) > 0 for {k0} <= k <= 200, smallest {float(vals[k0]):.4f} at k = {k0}")
        # the closed lower bound used for all k (increasing: derivative computed in the text)
        def closed(k):
            n = D(k - s)
            if s == 3: return (n - 2 + 3 / n - D("7.5") / n**2 - D("13.5") / n**3) / e - 1 - (2 + D("1.5") * e) / (n * (n + 1)) + ln((n + 3)**2 * (n - 3) * (n - 4) / (n**3 * (n + 1)))
            return n - 2 + 8 / (3 * n) - 4 / n**2 - 1 - 2 / n**2 + ln((n + 2)**2 * (n - 2) * (n * n - 4 * n + 2) / n**5)
        cl = [closed(k) for k in range(k0, 201)]; b = cl[0]
        assert D("0.001") < b and all(x <= vals[k] for k, x in zip(vals, cl)) and all(x < y for x, y in zip(cl, cl[1:])); print(f"      closed bound at the first k: {float(b):.4f}")
    # gamma >= e l, and the comparison colour by colour on a grid of p
    for s, e, k0 in ((2, 1, 6), (3, 1, 8), (3, 2, 9)):
        for k in range(k0, 201):
            c = Const(s, k); assert c.M * (c.gam + e * ln(1 - 1 / D(c.M))) > 1
        for k in range(k0 if e == 1 and s == 3 else k0 + 1, 31):
            c = Const(s, k); M = D(c.M); d = 1 / M; dd = d * (1 - d / 2) if e > 1 else d; l = -ln(1 - d); s0 = c.s0(1 - D(s) / c.n)
            for i in range(1, 101):
                p = D(i) / (100 * c.n)
                for t in range(1, e + 1):
                    for t1 in range(t + 1): assert M * (c.gam + (c.g(p) - s * c.gam) / s - t * l) >= t1 * (ln(p) - ln(dd * s0)), (s, e, k, p)
    # f >= 0 on (0,1/n]
    for s, k0 in ((1, 6), (2, 6), (3, 8)):
        for k in range(k0, 201):
            c = Const(s, k); assert abs(c.f(D(1) / k)) < D("1e-30") and c.f(D(1) / c.n) > D("1e-5") and D(s) / c.n <= D("0.6") and c.gam > 0
    # k = 6, s = 2
    c = Const(2, 6); C0 = c.core(1)
    assert 4 * ((3 * c.gam / 6).exp() - 1) > D("0.25") + D("0.01")                      # J >= 3
    for i in range(200, 301):
        p = D(i) / 1200; assert 8 * (c.g(p) - 2 * c.gam) - ln(p) - ln(c.lam) + D(1) / 16 > 16 * c.f(p)
    assert abs(C0 - D("0.81696")) < D("0.00001")
    grid = [D(1) / 6, D("0.2"), D("0.22"), D("0.24"), D("0.25")]; worst = 9
    for a, b in zip(grid, grid[1:]):
        br = C0 + ln((1 - 2 * b) * (2 - 6 * b)); val = min(br, 2 * br) + 32 * max(c.f(a), D(0)); worst = min(worst, val)
    assert worst > D("0.062"); print(f"   k = 6, s = 2: worst interval value {float(worst):.4f}")
    # k = 9, s = 3, e = 2
    c = Const(3, 9); C0 = c.core(2); assert 6 * ((5 * c.gam / 9).exp() - 1) > D(2) / 7 + D("0.01")   # J >= 5
    assert C0 + ln(c.s0(1 - 3 * D("0.16"))) > D("0.01")
    low = C0 + ln(c.s0(D("0.5"))); assert 42 * c.f("0.16") + 8 * low > 1
    gg = c.g("0.16") - 3 * c.gam; assert 14 * gg + 2 * (ln(6) - ln(c.lam)) + 8 * low > 1
    print(f"   k = 9, s = 3, e = 2: C = {float(low):.4f} at p = 1/6, repaired by the two cases")


# ---------------------------------------------------------------- B
def colourings(n, adj, lists):
    out = []; col = [None] * n
    def rec(i):
        if i == n: out.append(tuple(col)); return
        for c in lists[i]:
            if all(col[j] != c for j in range(i) if adj[i] >> j & 1): col[i] = c; rec(i + 1)
        col[i] = None
    rec(0); return out


def fsqrt_low(x, s):   # rational lower bound for x^(1/s)
    y = F(int((float(x) ** (1 / s)) * 10**9) - 2, 10**9); assert y > 0 and y**s <= x; return y


def part_b(rng, rounds=60):
    print("B. decomposition on random instances (exact)")
    graphs = []   # (name, n, edges, z) ; z has degree 2 or 3
    graphs.append(("K4 with a subdivided edge", 5, [(0, 1), (0, 2), (0, 3), (1, 2), (2, 3), (4, 1), (4, 3)], 4))
    graphs.append(("5-wheel, rim vertex", 6, [(0, i) for i in range(1, 6)] + [(1, 2), (2, 3), (3, 4), (4, 5), (5, 1)], 3))
    graphs.append(("prism", 6, [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5)], 0))
    graphs.append(("cycle C5", 5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)], 2))
    tested = Counter(); smallest = {}; orient = set()
    for name, n, E, z in graphs:
        for _ in range(rounds):
            k = rng.choice([4, 5]) if name != "prism" else 4
            U = k + rng.choice([1, 2]); adj = [0] * n
            for a, b in E: adj[a] |= 1 << b; adj[b] |= 1 << a
            nb = [i for i in range(n) if adj[z] >> i & 1]; s = len(nb)
            lists = [sorted(rng.sample(range(U), k)) for _ in range(n)]
            wt = [{c: F(rng.randint(3, 6)) for c in L} for L in lists]
            tot = sum(wt[z].values()); p = {c: wt[z][c] / tot for c in lists[z]}; P = lambda c: p.get(c, F(0))
            if s * max(p.values()) >= 1: continue
            others = [i for i in range(n) if i != z]; HL = [lists[i] if i != z else [-1] for i in range(n)]; Hadj = [a & ~(1 << z) for a in adj]; Hadj[z] = 0
            cols = colourings(n, Hadj, HL)
            pairs = [(i, j) for i, j in itertools.combinations(nb, 2) if not adj[i] >> j & 1]
            boxes = []
            for i, j in pairs:
                di, dj = bin(adj[i]).count("1"), bin(adj[j]).count("1")
                if dj < di or dj == di and rng.random() < .5: boxes.append((i, j))   # either end if both are light
                else: boxes.append((j, i))
            if len(boxes) == 3: continue
            delta = F(rng.randint(1, 20), 100)
            a = {c: fsqrt_low(1 - s * P(c), s) for c in range(U)}
            Ib = {b: set(lists[b[0]]) & set(lists[b[1]]) & set(lists[z]) for b in boxes}
            red = {(i, c): F(1) for i in nb for c in lists[i]}
            cnt = {(i, c): sum(1 for b in boxes if b[0] == i and c not in Ib[b]) for i in nb for c in lists[i]}
            for key in red: red[key] = (1 - delta) ** cnt[key]
            dd = delta * (1 - delta / 2) if len(boxes) > 1 else delta
            if min(red.values()) <= 0: continue
            wmin = min(1 - sum(P(psi[i]) for i in nb) for psi in cols)
            if wmin <= 0: continue
            Z = Hterm = F(0)
            for psi in cols:
                w = F(1)
                for i in others: w *= wt[i][psi[i]]
                Z += w * sum(p[c] for c in lists[z] if c not in [psi[i] for i in nb])
                h = w
                for i in nb: h *= a[psi[i]] * red[(i, psi[i])]
                Hterm += h
            total = Hterm
            for b in boxes:   # K_b = H with i,j identified, list of i ; weight zeta at the merged vertex
                i, j = b; beta = wt[j]; r = bin(Hadj[j]).count("1")
                srt = sorted(beta.values()); R = sum(srt[:max(0, k - r)])
                zeta = {c: (beta[c] * p[c] if c in Ib[b] else dd * wmin * R) for c in lists[i]}
                KL = [HL[t] if t != j else [-1] for t in range(n)]; Kadj = [Hadj[t] & ~(1 << j) for t in range(n)]; Kadj[j] = 0
                for t in range(n):
                    if Hadj[j] >> t & 1: Kadj[t] |= 1 << i; Kadj[i] |= 1 << t
                for psi in colourings(n, Kadj, KL):
                    w = zeta[psi[i]] * wt[i][psi[i]]
                    for t in others:
                        if t not in (i, j): w *= wt[t][psi[t]]
                    total += w
            assert Z >= total, (name, lists, wt)
            if name == "prism": orient.add(tuple(boxes))
            tested[name] += 1; smallest[name] = min(smallest.get(name, 9), float(Z / total))
    assert len(orient) == 4   # two pairs with a common vertex: all four choices of the light ends occur
    for name in tested: print(f"   {name}: {tested[name]} instances, smallest Z / (sum of the parts) = {smallest[name]:.4f}")


# ---------------------------------------------------------------- D
def part_d(seed=3):
    import numpy as np, math
    print("D. critical weights (floating point)")
    rng = random.Random(seed)
    cases = [("K4 with a subdivided edge", 5, [(0, 1), (0, 2), (0, 3), (1, 2), (2, 3), (4, 1), (4, 3)], 4, 6, 14),
             ("4-wheel, rim vertex", 5, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (2, 3), (3, 4), (4, 1)], 4, 8, 6),
             ("prism", 6, [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5)], 0, 9, 3)]
    for name, n, E, z, k, reps in cases:
        adj = [0] * n
        for a, b in E: adj[a] |= 1 << b; adj[b] |= 1 << a
        nb = [i for i in range(n) if adj[z] >> i & 1]; s = len(nb); N_ = k - s; oth = [i for i in range(n) if i != z]
        pairs = [(i, j) for i, j in itertools.combinations(nb, 2) if not adj[i] >> j & 1]
        boxes = [(i, j) if bin(adj[j]).count("1") <= bin(adj[i]).count("1") else (j, i) for i, j in pairs]
        low = 9; lowc = 9
        for rep in range(reps):
            base = list(range(k)); lists = []
            for v in range(n):
                L = base[:]
                for _ in range(rng.choice([0, 1, 1, 2])): L[rng.randrange(k)] = k + rng.randrange(2)
                L = sorted(set(L)); lists.append(sorted(L + [c for c in range(k + 2) if c not in L][:k - len(L)]))
            U = k + 2
            def grid(vs):   # all colourings of the graph on vs (list colourings), as columns
                cols = np.zeros((1, 0), int)
                for a, v in enumerate(vs):
                    new = np.concatenate([np.hstack([cols, np.full((len(cols), 1), c)]) for c in lists[v]])
                    ok = np.ones(len(new), bool)
                    for b in range(a):
                        if adj[v] >> vs[b] & 1: ok &= new[:, b] != new[:, a]
                    cols = new[ok]
                return cols
            H = grid(oth); w = {v: np.array([1. if c in lists[v] else 0. for c in range(U)]) for v in range(n)}; pos = {v: a for a, v in enumerate(oth)}
            forb = np.zeros((len(H), U), bool)
            for i in nb: forb[np.arange(len(H)), H[:, pos[i]]] = True
            for it in range(400):
                err = 0
                for v in range(n):
                    base_ = np.ones(len(H))
                    for u in oth: base_ *= w[u][H[:, pos[u]]]
                    W = (~forb) @ w[z]; tot = base_ @ W
                    marg = ((base_[:, None] * ~forb).sum(0) * w[z] if v == z else np.bincount(H[:, pos[v]], base_ * W, minlength=U)) / tot
                    idx = lists[v]; err = max(err, abs(marg[idx] - 1 / k).max()); w[v][idx] *= (1 / k) / marg[idx]
                    w[v][idx] /= math.exp(np.log(w[v][idx]).mean())
                if err < 1e-9: break
            assert err < 1e-6
            base_ = np.ones(len(H))
            for u in oth: base_ *= w[u][H[:, pos[u]]]
            Z = base_ @ ((~forb) @ w[z])
            # counts by the partition method
            def count(vs, same=None):
                tot = 0; cl = []
                def rec(a, x):
                    nonlocal tot
                    if a == len(vs): tot += x; return
                    v = vs[a]
                    for b in range(len(cl)):
                        if not any(adj[v] >> u & 1 for u in cl[b]):
                            if same and v in same and any(q in cl[bb] for bb in range(len(cl)) if bb != b for q in same): continue
                            cl[b].append(v); rec(a + 1, x); cl[b].pop()
                    if len(cl) < k and not (same and v in same and any(q in c_ for c_ in cl for q in same)):
                        cl.append([v]); rec(a + 1, x * (k - len(cl) + 1)); cl.pop()
                rec(0, 1); return tot
            PH = count(oth); PK = [count(oth, set(b)) for b in boxes]; PG = N_ * PH + sum(PK)
            assert all(x * (k - 2) <= PH for x in PK)
            low = min(low, math.log(Z / PG))
            p = w[z] / w[z].sum(); wm = 1 - s / N_
            assert p.max() <= 1 / N_ + 1e-6                                    # bound for p
            for i, j in boxes:
                be = np.sort(w[j][lists[j]])[::-1]; R = be[2:].sum(); assert ((k - 3) * wm - 1) * be[0] <= R + 1e-6   # bound for beta
            dl = 1 / (N_ * (k - 2)); dd = dl * (1 - dl / 2) if len(boxes) > 1 else dl
            Ib = [set(lists[i]) & set(lists[j]) & set(lists[z]) for i, j in boxes]
            lx = sum(math.log(1 - s * p[c]) / s for i in nb for c in lists[i]) - sum(math.log(p[c]) for c in lists[z]) + sum((k - len(I)) * math.log(1 - dl) for I in Ib)
            tot = PH * math.exp(lx / k)
            for (i, j), I, x in zip(boxes, Ib, PK):
                be = np.sort(w[j][lists[j]])[::-1]; R = be[2:].sum()
                ly = sum(math.log(w[j][c] * p[c]) if c in I else math.log(dd * wm * R) for c in lists[i]) - sum(math.log(p[c]) for c in lists[z])
                tot += x * math.exp(ly / k)
            assert tot >= PG * (1 - 1e-7) and Z >= tot * (1 - 1e-7)
            lowc = min(lowc, math.log(tot / PG))
        print(f"   {name}, k = {k}: {reps} list systems, smallest log(Z/P) = {low:.4f}, smallest proved log bound = {lowc:.4f}")


# ---------------------------------------------------------------- C
def part_c(path):
    cnt = Counter(); bad = []
    for line in open(path):
        a = list(map(int, line.split())); n = a[0]; adj = a[1:n + 1]; deg = [bin(x).count("1") for x in adj]; found = None
        for z in sorted(range(n), key=lambda z: deg[z]):
            if deg[z] > 3: break
            N = [i for i in range(n) if adj[z] >> i & 1]; pr = [(i, j) for i, j in itertools.combinations(N, 2) if not adj[i] >> j & 1]
            if len(pr) <= 2 and all(min(deg[i], deg[j]) <= 3 for i, j in pr):
                if found is None or (deg[z], len(pr)) < found: found = (deg[z], len(pr))
        cnt[found] += 1
        z2 = [z for z in range(n) if deg[z] == 2]   # if there are vertices of degree 2, one of THEM is removable
        ends = [[i for i in range(n) if adj[z] >> i & 1] for z in z2]
        assert not z2 or any(adj[u] >> v & 1 or min(deg[u], deg[v]) <= 3 for u, v in ends), adj
        if found is None: bad.append((n, sorted(deg)))
    print("C. structure:", dict(cnt)); assert sorted(bad) == [(5, [4] * 5), (6, [3] * 6)]; print("   without removable vertex:", bad)


if __name__ == "__main__":
    part_a(); part_b(random.Random(7)); part_d()
    if len(sys.argv) > 1: part_c(sys.argv[1])
    print("all checks passed")
