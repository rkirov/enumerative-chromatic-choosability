"""Checks for PartialWheels.md.  Needs NumPy; run with assertions enabled.

1. exact: (R1) at list size 4 on [9/10,4/3] x [12/13,4/3] (section 5 of the note);
2. exact: the ranges of s and of the strip ratios, on all short segment sequences, 5 <= k <= 12;
3. floating point: the local gain for every zero pattern, and the complete law on random lists.
"""
from decimal import Decimal, getcontext
from fractions import Fraction as F
from itertools import combinations_with_replacement
import random
import numpy as np

getcontext().prec = 50


def r1_four():
    """Exact plans at the corners. entC exceeds its bilinear interpolation by at most gap."""
    def L(q): return Decimal(q.numerator).ln()-Decimal(q.denominator).ln()
    def D(q): return Decimal(q.numerator)/Decimal(q.denominator)
    def xlx(q): return D(q)*L(q) if q else Decimal(0)
    n=4; a,b,c,d=F(9,10),F(4,3),F(12,13),F(4,3)
    pat={'H1':[(0,1),(2,2),(3,3)],'H2':[(1,0),(2,2),(3,3)],'H3':[(0,1),(1,0),(3,3)]}
    gap=D((n-1)*((b-a)**2/a+(d-c)**2/c)/8); worst=None
    for s in (a,b):
      for t in (c,d):
        R=[s*(n-1)]+[t+n-2]*(n-1); C=[t*(n-1)]+[s+n-2]*(n-1); assert sum(R)==sum(C)
        entC=-(n-1)*(xlx(s)+xlx(t))
        for name,Z in pat.items():
            x=np.ones((n,n))
            for z in Z: x[z]=0
            for _ in range(3000):
                x*=(np.array(R,float)/x.sum(1))[:,None]; x*=np.array(C,float)/x.sum(0)
            P=[[F(round(v*10**9),10**9) for v in r] for r in x]
            # repair: rows through column 3 or 2 (allowed), then columns through a common allowed row
            free=[next(j for j in (3,2,0,1) if (i,j) not in Z) for i in range(n)]
            for i in range(n): P[i][free[i]]+=R[i]-sum(P[i])
            for j in range(n-1):
                r=next(i for i in range(n) if (i,j) not in Z and (i,n-1) not in Z)
                e=C[j]-sum(P[i][j] for i in range(n)); P[r][j]+=e; P[r][n-1]-=e
            assert [sum(r) for r in P]==R and [sum(P[i][j] for i in range(n)) for j in range(n)]==C
            assert all(v>=0 for r in P for v in r) and all(P[i][j]==0 for i,j in Z)
            g=-sum(xlx(v) for r in P for v in r)-entC-gap
            assert g>Decimal('1e-25'); worst=min(worst or (g,name,s,t),(g,name,s,t))
    print('R1Hyp 4 on the rectangle OK; gap',float(gap),'worst margin',float(worst[0]),worst[1:])


def ranges():
    """Segment = ('S', m) with matrix A_m J + (-1)^(m+1) I, or ('K', l) with (J - I)^l, on k-1 labels."""
    def mat(k, seg):
        kind, m = seg
        if kind == 'S':
            return A(k, m), (-1)**(m+1)
        a, d = 1, -1
        for _ in range(m-1):
            a, d = (k-2)*a+d, -d
        return a, d

    def mul(k, p, q):
        return (k-1)*p[0]*q[0]+p[0]*q[1]+p[1]*q[0], p[1]*q[1]

    for k in range(5, 13):
        rho = F(k-1, k-2)
        t2 = 1-F(1, k*k-3*k+3)
        lo, aplus = 1-F(1, (k-2)**2+1), (k-1)*(k-2)*(k-3)+2*k-5
        kinds = [('S', m) for m in range(1, 5)]+[('K', m) for m in range(1, 5)]
        for r in range(1, 5):
            for rest in combinations_with_replacement(kinds, r):
                strips = sum(x[0] == 'S' for x in rest)
                p = (0, 1)                                   # identity
                for x in rest:
                    p = mul(k, p, mat(k, x))
                a, d = p
                if strips:                                   # remaining segments of an isolated edge
                    s = F(a+d, a)
                    assert lo <= s <= rho, (k, rest, s)
                kept = sum(x[1] for x in rest if x[0] == 'K')
                if strips and kept:                          # the other segments of a strip
                    s = rho*F(a+d, a)
                    assert F(k-1, k+1) <= s <= F(k-1, k-3)
                    assert rho*s <= rho**2*(1+F(1, aplus)), (k, rest)
        n = k-1
        assert t2 >= 1-F(1, n*n-3*n+3) and rho <= F(n-1, n-2)
        if k >= 6:
            assert lo >= F(n-1, n+1) and rho <= F(n-1, n-3)
        else:
            assert lo == F(9, 10) and rho == F(4, 3) and t2 == F(12, 13)
    print('ranges OK')


def ent(x): x=x[x>0]; return -(x*np.log(x)).sum()
def maxent(a,b,mask):
    x=mask.astype(float)
    for _ in range(4000):
        x*=(a/x.sum(1))[:,None]; y=x.sum(0); x*=b/y
        if abs(x.sum(1)-a).max()<1e-13: break
    assert abs(x.sum(1)-a).max()<1e-9, 'infeasible'
    return ent(x)
def partial_injections(n):
    # one representative per isomorphism type: loops l, paths with given numbers of arcs, labels must fit
    def paths(rem,mx):
        yield []
        for a in range(min(mx,rem-1),-1,-1):
            for r in paths(rem-a-1,a): yield [a]+r
    seen=set()
    for l in range(n+1):
        for p in paths(n-l,n):
            if sum(a+1 for a in p)==n-l and (l,tuple(p)) not in seen:
                seen.add((l,tuple(p))); yield l,p
def pattern(n,l,p):
    m=np.ones((n,n),bool)
    for i in range(l): m[i,i]=False
    c=l
    for a in p:
        for j in range(a): m[c+j,c+j+1]=False
        c+=a+1
    return m
def run(n,s,t):
    worst=(9,);row=(9,)
    for l,p in partial_injections(n):
        if not p: continue
        m=pattern(n,l,p); g=[]
        for w in range(n):
            C=np.ones((n,n))-np.eye(n); C[w,:]*=s; C[:,w]*=t
            g.append((maxent(C.sum(1),C.sum(0),m)-ent(C))/C.sum())
        worst=min(worst,(np.mean(g),(l,p))); row=min(row,(min(g),(l,p)))
    return worst,row
def A(k,m): return ((k-1)**(m+1)-(-1)**(m+1))//k
def seg(k,m):
    I=np.eye(k); return np.ones((k,k))-I if m==0 else A(k,m)*np.ones((k,k))+(-1)**(m+1)*I
def label(k,B,M,rng):
    lh={c:i for i,c in enumerate(B)}; N=len(M); l=[]
    for L in M:
        d={c:lh[c] for c in L if c in lh}; fr=[i for i in range(k) if i not in d.values()]; rng.shuffle(fr)
        for c in L:
            if c not in d: d[c]=fr.pop()
        l.append(d)
    # lemma Phi improvement
    ch=True
    while ch:
        ch=False
        for j in range(N):
            a,b=l[j],l[(j+1)%N]; inv={v:c for c,v in b.items()}; tau={c:inv[a[c]] for c in a}
            for c in a:
                cyc=[c];x=tau[c]
                while x in b and x in a and x!=c and len(cyc)<=k: cyc.append(x); x=tau[x]
                if x==c and len(cyc)>1 and all(y in b for y in cyc):
                    t=1
                    while all(y in l[(j+t+1)%N] and l[(j+t)%N][y]==l[(j+t+1)%N][y] for y in cyc): t+=1
                    new={y:a[y] for y in cyc}
                    for s in range(1,t+1): l[(j+s)%N].update(new)
                    ch=True; break
            if ch: break
    return lh,l
def coupling(a,b,mask):
    x=mask.astype(float)
    for _ in range(20000):
        x*=(a/x.sum(1))[:,None]; x*=b/x.sum(0)
        if abs(x.sum(1)-a).max()<1e-13: break
    assert abs(x.sum(1)-a).max()<1e-8,('infeasible',abs(x.sum(1)-a).max())
    return x
def test(k,segs,lists,rng):
    N=len(segs); B,M=lists; lh,l=label(k,B,M,rng); inv=[{v:c for c,v in d.items()} for d in l]; col={v:c for c,v in lh.items()}
    # mu0[b, x_0..x_{N-1}]; segment i joins x_i to x_{i+1}
    mu=np.ones((k,)*(N+1)); 
    for i in range(N):
        sh=[1]*(N+1); sh[0]=sh[i+1]=k; mu=mu*(1-np.eye(k)).reshape(sh)
        S=seg(k,segs[i]); j=(i+1)%N; sh=[1]*(N+1); sh[i+1]=sh[j+1]=k; mu=mu*(S if i<j else S.T).reshape(sh)
    mu/=mu.sum(); mu0=mu.copy()
    for e in range(N):
        if segs[e]: continue
        iu,iv,iw=e+1,(e+1)%N+1,(e+2)%N+1
        assert segs[(e+1)%N]>0 and iu!=iw
        others=mu.sum(iv,keepdims=True)
        ax=tuple(i for i in range(N+1) if i not in (0,iu,iv,iw)); J=mu0.sum(ax) # axes sorted (0, sorted iu,iv,iw)
        order=sorted((iu,iv,iw)); J=np.moveaxis(J,[1+order.index(x) for x in (iu,iv,iw)],[1,2,3])
        K=np.zeros((k,k,k,k))
        for b in range(k):
            for w in range(k):
                if w==b: continue
                T=J[b,:,:,w]; idx=[i for i in range(k) if i!=b]; T=T[np.ix_(idx,idx)]
                mask=np.array([[inv[e][i]!=inv[(e+1)%N][j] for j in idx] for i in idx])
                X=coupling(T.sum(1),T.sum(0),mask); assert ent(X)>=ent(T)-1e-9,(ent(X)-ent(T))
                K[b][np.ix_(idx,idx,[w])]=(X/X.sum(1)[:,None])[:,:,None]
        sh=[1]*(N+1)
        for x in (0,iu,iv,iw): sh[x]=k
        pos={0:0,iu:1,iv:2,iw:3}; perm=[pos[x] for x in sorted(pos)]
        mu=others*K.transpose(perm).reshape(sh)
    # checks
    assert abs(mu.sum()-1)<1e-9
    for i in range(N+1):
        m=mu.sum(tuple(j for j in range(N+1) if j!=i)); assert abs(m-1/k).max()<1e-9
    for i in range(N):
        j=(i+1)%N; ax=tuple(x for x in range(N+1) if x not in (0,i+1,j+1)); p=mu.sum(ax); p0=mu0.sum(ax)
        if segs[i]: assert abs(p-p0).max()<1e-9      # strip law, even given the hub colour
        else:
            q=p.sum(0) if i<j else p.sum(0).T
            for x in range(k):
                for y in range(k):
                    if inv[i][x]==inv[j][y]: assert q[x,y]<1e-12   # proper
    for i in range(N):
        p=mu.sum(tuple(x for x in range(N+1) if x not in (0,i+1)))
        for b in range(k):
            for x in range(k):
                if col[b]==inv[i][x]: assert p[b,x]<1e-12
    return ent(mu)-ent(mu0)

def main():
    r1_four()
    ranges()
    for k in (5, 6, 7, 9):
        t = lambda m: (A(k, m)+(-1)**(m+1))/A(k, m)
        g = min(run(k-1, s, u)[1][0] for s in (1-1/((k-2)**2+1), 1, t(1)) for u in (t(2), t(3), t(1)))
        assert g > 0
        print('smallest gain in a single row, k =', k, round(g, 5))
    rng = random.Random(3)
    for segs, trials, palettes in (([1,0,1,0], 60, (1,1,2,3)), ([2,0,1,0], 40, (1,2,3)), ([1,0,2,1,0], 25, (1,2)),
                                   ([1,0,1], 40, (1,2,3)), ([1,0,1,0,1,0], 3, (1,))):
        k, low = 5, 9
        for _ in range(trials):
            q = k+rng.choice(palettes)
            L = [sorted(rng.sample(range(q), k)) for _ in range(len(segs)+1)]
            low = min(low, test(k, segs, (L[0], L[1:]), rng))
        assert low > -1e-9
        print('complete law', segs, 'k = 5, lists', trials, 'min entropy gain', round(low, 5), flush=True)


if __name__ == '__main__':
    assert __debug__
    main()
