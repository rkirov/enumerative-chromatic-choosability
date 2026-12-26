"""Exact checks for PlusCores.md. Requires NumPy, assertions and check_star_strips.py."""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement, permutations, product

import numpy as np

from check_star_strips import log_bounds, report, transport, weight


def coarse(x):
    """Bound logs via a cache of 16-bit mantissas."""
    shift = max(0, x.bit_length()-16)
    n = x >> shift
    if not shift:
        return log_bounds(x)
    return (log_bounds(n)[0] + shift*log_bounds(2)[0],
            log_bounds(n+1)[1] + shift*log_bounds(2)[1])


def polynomial_tail(fn, start, degree):
    rows = [list(fn(i)) for i in range(start,start+degree+2)]
    assert len(set(map(len,rows))) == 1
    print(fn.__name__, len(rows[0]), 'polynomials from', start, flush=True)
    while len(rows)>1:
        assert min(rows[0])>=0
        rows = [[y-x for x,y in zip(a,b)] for a,b in zip(rows,rows[1:])]
    assert not any(rows[0])


# C+ at k >= 5. Local types of three images under an involution.


def types():
    # Introduce a new orbit at its first appearance, or pick an earlier member.
    def gen(t,p):
        if len(t)==3:
            if p!=(0,) or t!=(0,0,0):
                yield t,p
            return
        r=len(p)
        for i in range(r):
            yield from gen(t+(i,),p)
        yield from gen(t+(r,),p+(r,))
        yield from gen(t+(r,),p+(r+1,r))
    yield from gen((),())


def allowed(t,p):
    x,y,z=t
    return x!=y and y!=z and p[x]!=z and not (p[x]==y and z==x)


def stats(k,t,p):
    x,y,z=t
    return (k-1)*(k-2)*(k-3)+(k-2)*((x!=y)+(y!=z)+(p[x]!=z))-allowed(t,p)


def count(k,t,p,i,j):
    if t[i]==j:
        return 0
    hits=sum((p[x] if abs(i-l)==2 else x)==j for l,x in enumerate(t) if i!=l)
    return (k-2)*(k-3+hits)+allowed(t[:i]+(j,)+t[i+1:],p)


def c_checks(k, signs_only=False):
    j=(k-1)*(k-2)*(k-3)
    h=j+k-2
    v=h+k-2
    w=v+k-3
    if not signs_only:
        yield (w+1)*h**3-v**3*j
    A,B,C=[(k-i)*(k-i-1)*a for i,a in enumerate((j,v,w),1)]
    P=k*(A+3*(k-1)*B+(k-1)*(k-2)*C)
    e,b=B-C,A-3*B+2*C
    L=j*h*v*w*(w+1)
    inv={a:L//a for a in (j,h,v,w,w+1)}
    J,H,V,W,U=inv.values()
    slope=C*(k-3)*(2*(H-2*V+W)+(k-2)*(J-3*H+3*V-W)+(4-k)*(U-W))

    # The last index outside p represents all untouched orbits.
    def terms(t,p):
        yield t,b
        for i in range(3):
            for x in range(len(p)):
                yield t[:i]+(x,)+t[i+1:],e
            if k>len(p):
                yield t[:i]+(len(p),)+t[i+1:],e*(k-len(p))

    def logs(t,p):
        q=Counter()
        for r,m in terms(t,p):
            q[stats(k,r,p+(len(p),))]+=m
        return q

    # Sum the marginal with denominator cleared. Include the tested output
    # in the active set before grouping the remaining free choices.
    def marg(t,p,i,x):
        if x==len(p):
            p=p+(x,)
        pp=p+(len(p),)
        return sum(m*inv[stats(k,r,pp)]*count(k,r,pp,i,x) for r,m in terms(t,p))

    base=logs((0,0,0),(0,))
    def ref(x):
        return marg((0,0,0),(0,),0,x)
    B0=ref(0)-ref(1)
    D=L*k*(k-2)
    for t,p in types():
        r=len(p)
        if r>k:
            continue
        coeff=logs(t,p)
        coeff.subtract(base)
        assert sum(coeff.values())==0
        if signs_only:
            yield from (coeff[a] for a in (j,h,v,w,w+1))
            continue
        # lower bound for 2 D^2 times sum c_a log(a/(w+1)).
        G=0
        for a,c in coeff.items():
            z=w+1-a
            G-=c*(2*z*(D//(w+1))*D+z*z*(D//(w+1))*(D//(a if c>=0 else w+1)))
        sq=0
        for i,u in enumerate(t):
            for x in range(min(r+1,k)):
                ordinary=(b+3*k*e)*L+B0*(k*(x==u)-1)
                d=(k*marg(t,p,i,x)-ordinary)
                if p[u]!=u:
                    d+=slope*(k*(x==u)-1)
                d*=k-2
                d+=k*B0*sum(((p[a] if abs(i-l)==2 else a)==x)-(u==x)
                            for l,a in enumerate(t) if l!=i)
                sq+=d*d*(k-r if x==r else 1)
        # lambda = 2/(7k)
        yield 2*P*G-14*k**2*sq
        yield 4*(P*D)**2-6*49*k**4*sq


def check_signs():
    # Each signed logarithm coefficient has degree at most 6.
    rows = [list(c_checks(k, True)) for k in range(6,14)]
    assert all(len(row)==150 for row in rows)
    for values in zip(*rows):
        diffs = []
        while values:
            diffs.append(values[0])
            values = [b-a for a,b in zip(values, values[1:])]
        assert diffs[-1]==0 and (min(diffs)>=0 or max(diffs)<=0)


def exact_div(a,b):
    z,r = divmod(a,b)
    assert r == 0
    return z


def positive(H):
    # Fraction-free symmetric elimination. Python integer pivots.
    prev=1
    while H:
        pivot=H[0][0]
        assert pivot>0
        H=[[exact_div(pivot*entry-u*row[0],prev) for u,entry in zip(H[0][1:],row[1:])]
           for row in H[1:]]
        prev=pivot


def spectrum(k):
    assert 5<=k<=7
    for b in range(1+k//2):
        p=tuple(i^1 if i<2*b else i for i in range(k))
        triples=list(product(range(k),repeat=3))
        X=np.array([x for x in triples if allowed(x,p)])
        for t in triples:
            rows=X[(X!=t).all(1)]
            m=len(rows)
            assert m==stats(k,t,p)
            # Basis e_j - e_last on each allowed coordinate.
            V=np.eye(k,dtype=np.int64)[rows]
            L=[]
            for i in range(3):
                assert list(V[:,i,:].sum(0))==[count(k,t,p,i,j) for j in range(k)]
                Z=np.delete(V[:,i,:],t[i],axis=1)
                L.append(Z[:,:-1]-Z[:,[-1]])
            Y=np.hstack(L)
            S=Y.sum(0)
            norm=np.kron(np.eye(3,dtype=int),np.eye(k-2,dtype=int)+1)
            # Cov > 2(k-1)/(7k(k-2)).
            H=7*k*(k-2)*(m*(Y.T@Y)-np.outer(S,S))-2*(k-1)*m*m*norm
            positive(H.tolist())
    print('spectrum',k,'OK',flush=True)


# C+ at four. Order each root list to agree with the first clique list
# on its intersection, filling the holes with the remaining colours.
ts = [t for t in product(range(4),repeat=3) if len(set(t))<3]


def signatures():
    for r in range(4):
        def gen(size):
            return combinations_with_replacement(range(8),size)
        def counts(st):
            return tuple(sum((x>>i)&1 for x in st) for i in range(3))
        dp=defaultdict(list)
        for d in gen(4-r):dp[counts(d)].append(d)
        for a,b in product(gen(r),gen(4-r)):
            for c in dp[tuple(4-j for j in counts(a+b))]:
                if c>=b:yield r,a+b+c


def masks():
    for r,st in signatures():
        A=np.arange(4)
        B=np.array(list(range(r))+list(range(4,8-r)))
        rows=[]
        for i in range(3):
            row=[j if j<4 and s>>i&1 else -1 for j,s in enumerate(st[:4])]
            for j,s in enumerate(st[4:],4):
                if s>>i&1:row[row.index(-1)]=j
            rows.append(row)
        mask=[((A[:,None]!=B)&~np.isin(A[:,None],q)&~np.isin(B,q)) for q in
              [[rows[i][j] for i,j in enumerate(t)] for t in ts]]
        yield mask,(r,st)


def tri():
    i,j,l=np.indices((4,4,4))
    for p in [(0,1,2,3),(1,0,2,3),(1,0,3,2)]:
        P=np.array(p)
        D=(i!=j)&(j!=l)&(P[i]!=l)&~((j==P[i])&(l==i))
        for a,b in product(permutations(range(4)),repeat=2):
            if a==b==(0,1,2,3) and p==a:continue
            yield [D&(i!=x)&(j!=a[y])&(l!=b[z]) for x,y,z in ts],(p,a,b)


def four():
    masses = [weight('C+',4,t) for t in ts]
    assert sum(masses) == 864
    for fn,other in [(masks,2),(tri,10)]:
        margins = []
        sizes = [6 if len(set(t))==1 else other for t in ts]
        for mask,_ in fn():
            margins.append(transport(masses,[216]*4,mask,sizes,coarse))
        report(fn.__name__,margins)


# B+ at q = k-1 >= 8.


def b_checks(q):
    F=q*(q-1)
    L=(q-1)**2
    M=(q-1)*(q-2)
    N=M+1
    A,B,C,D=F*F,L*M,M*M,(q-2)*(q-3)*N
    T=A+2*q*B+q*C+q*(q-1)*D
    a,b=A+q*B,B+C+(q-1)*D
    j=C+(q-1)*D
    yield a-b
    yield 2*b-a
    yield B-C
    yield A-C
    yield C-D
    # Conditional variance lower bound l0=((q-3)L-1)/L^2.
    z=(q-3)*L-1
    yield (q-2)*L**2-F*z
    yield (q-3)*L**2-M*z
    yield ((q-3)*N-2)*L**2-N*N*z
    yield 20*q*z*((q-1)*T-q*a)-13*L**2*(q-1)*T
    # Scale probabilities by T and joint event masses J,K by 2T.
    R=2*T*N*L
    # Numerator of the left marginal coefficient, denominator R.
    def row(x,y,u,v,h):
        return (-2*x*N*(q-1)+(u-2*h)*(q-1)+2*y*N-2*h*L+v*(L-N))

    # 0 = absent, 1 = ordinary, 2 = special. holes2 is twice the
    # number of missing ordinary pins on the opposite side.
    def joint(status,holes2,flag):
        if status==0:
            return [0]
        if status==1:
            return [2*C+(2*q-2-holes2)*D+2*flag*B,(2*q-holes2)*D+2*flag*B]
        return [(2*q-holes2)*B+2*flag*A]

    for l,r in product(range(3),repeat=2):
        if l>r:continue
        x,y=[(0,b,a)[i] for i in (l,r)]
        same=[0] if l==0 else [A] if l==r==2 else [B] if r==2 else [C,D]
        for m,n,I,U in product((0,q+1),(0,q+1),range(2),range(2)):
            if (l==2 and not I) or (r==2 and not U):continue
            s=joint(1,n,U)[0]
            t=joint(1,m,I)[0]
            for u,v,h in product(joint(l,n,U),joint(r,m,I),same):
                if l==r==1 and h==C and (u!=s or v!=t):continue
                dx=row(x,y,u,v,h)-row(b,b,s,t,C)
                dy=row(y,x,v,u,h)-row(b,b,t,s,C)
                for d in (dx,dy):
                    yield 25*q*q*d+16*R
                    yield 53*R-50*q*q*d
                # log ratios, scaled by M R^2. log(1+1/w) lies in [1/(w+1),1/w].
                def lower(c,w):
                    assert R*R*M%(T*(w+(c>=0)))==0
                    return c*(R*R*M//(T*(w+(c>=0))))
                empty=(l==0)+(r==0)
                special=(l==2)+(r==2)
                gain=lower(2*b-x-y,q-1)+lower(C-h,M)-(empty+special)*j*(R*R*M//(T*(q-1)**3))
                yield 13*(4*q*q*gain-(empty-q*special)*R*R*M)-80*q**3*M*(dx*dx+dy*dy)


# B+ at q = 4..7. Components of the partial matching.


def classes(q):
    # Each component has n vertices, either a cycle or a chain with 3 possible
    # flags at each end: no pin, ordinary label with unpaired pin, special.
    parts=[(n,a,b) for n in range(1,q+1)
           for a,b in [(-1,-1),*product(range(3),repeat=2)]]
    def rec(left,lo,used,L,R,A,B):
        if left==0:
            if max(L,R) <= (q+1)//2:
                yield used,(L,R,A,B)
            return
        for i in range(lo,len(parts)):
            n,a,b=parts[i]
            if n>left:break
            if (a==2 and A) or (b==2 and B):continue
            # A missing left pin contributes one left hole (and similarly right).
            yield from rec(left-n,i,used+[(n,a,b)],L+(a in (0,2)),R+(b in (0,2)),
                           A+(a==2),B+(b==2))
    for parts0,h in rec(q,0,[],0,0,0,0):
        l,r,s,t=h
        if (l,s)<(r,t):continue
        pairs=[];a0=b0=q;i=0
        for n,a,b in parts0:
            pairs.extend((i+j+1,i+j) for j in range(n-1))
            if a==-1:
                pairs.append((i,i+n-1))
            else:
                if a==1:pairs.append((i,q))
                if a==2:a0=i
                if b==1:pairs.append((q,i+n-1))
                if b==2:b0=i+n-1
            i+=n
        if len(pairs)<=q:
            yield pairs+[(q,q)]*(q-len(pairs))+[(a0,b0)],h


def finite(q):
    i,j=np.indices((q,q))
    x,y=np.indices((q+1,q+1)).reshape(2,-1)
    n=q-(x<q)-(y<q)+((x==y)&(x<q))
    W=(q-(x<q))*(q-(y<q))-n
    N=(W*n*(n-1)).tolist()
    assert sum(N)%q==0
    lows={}
    for num,(pairs,h) in enumerate(classes(q),1):
        a,b=np.array(pairs).T
        mask=(i!=j)&(i!=a[x,None,None])&(j!=b[y,None,None])
        if all(c==d for c,d in pairs) and h[:2]==(0,0):
            val=0
        else:
            val=transport(N,[sum(N)//q]*q,mask,W.tolist(),coarse)
        lows[h]=min(lows.get(h,1),val)
        if h[:2]==(0,0):assert val>=0
    gaps=[]
    for l,r in product(range((q+1)//2+1),repeat=2):
        if l<r or l==0:continue
        def low(a,b):
            if (l,a)<(r,b):return lows[r,l,b,a]
            return lows[l,r,a,b]
        for v in (0,r):
            g=(q+1-l-r+v)*low(0,0)+(l-v)*low(1,0)
            if r:g+=(r-v)*low(0,1)+v*low(1,1)
            assert g>0,(q,l,r,v,g)
            gaps.append(g)
    print('B+',q+1,num,'min summed gap in millionths',int(min(gaps)*10**6),flush=True)


if __name__ == '__main__':
    assert __debug__
    check_signs()
    assert min(c_checks(5)) >= 0
    polynomial_tail(c_checks,6,56)
    for k in (5,6,7):
        spectrum(k)
    polynomial_tail(b_checks,8,32)
    four()
    for q in range(4,8):
        finite(q)
