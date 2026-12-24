# Checks for TopologicalLowerBound.md.
# core: 3 groups of nu vertices, every pair of core vertices joined by m=2mu paths of length two
import itertools, math
def lists(s):
    T=[[set(range(2*s*j+s*e,2*s*j+s*e+s)) for e in (0,1)] for j in range(3)]
    full=[a|b for a,b in T]
    L=[full[(i+1)%3]|full[(i+2)%3] for i in range(3)]
    def conn(i,l,e): return L[i] if i==l else full[3-i-l]|T[i][e]|T[l][e]
    return L,conn
def counts(s,nu,m,brute=False):
    k=4*s; L,conn=lists(s); grp=[i for i in range(3) for _ in range(nu)]; n=3*nu
    pairs=list(itertools.combinations(range(n),2)); mu=m//2
    for i in range(3):
        assert len(L[i])==k
        for l in range(3):
            for e in (0,1): assert len(conn(i,l,e))==k
    new=0; best=0
    for x in itertools.product(*[sorted(L[g]) for g in grp]):
        pr=1; S=0
        for a,b in pairs:
            for e in (0,1):
                c=len(conn(grp[a],grp[b],e)-{x[a],x[b]}); pr*=c**mu; S+=c-(k-2)
        new+=pr; best=max(best,S/2)
    const=0
    # constant lists: by number of monochromatic pairs, over set partitions
    def rec(sizes,i,w):
        nonlocal const
        if i==n:
            mono=sum(z*(z-1)//2 for z in sizes); M=len(pairs)
            const+=w*(k-1)**(m*mono)*(k-2)**(m*(M-mono)); return
        for j in range(len(sizes)):
            rec(sizes[:j]+[sizes[j]+1]+sizes[j+1:],i+1,w)
        if len(sizes)<k: rec(sizes+[1],i+1,w*(k-len(sizes)))
    rec([],0,1)
    return new,const,best,3*nu*(nu-1)/2+2.5*nu*nu,len(pairs)
def direct(adj,L):
    # independent count of the list colourings by backtracking, vertex by vertex
    f={}
    def go(v):
        if v==len(L): return 1
        r=0
        for c in L[v]:
            if all(f.get(u)!=c for u in adj[v] if u<v): f[v]=c; r+=go(v+1); del f[v]
        return r
    return go(0)
def direct_check(s,nu,m):
    L0,conn=lists(s); grp=[i for i in range(3) for _ in range(nu)]
    L=[L0[g] for g in grp]; adj=[[] for _ in grp]
    for a,b in itertools.combinations(range(3*nu),2):
        for r in range(m): adj.append([a,b]); L.append(conn(grp[a],grp[b],r%2))
    new,const,*_=counts(s,nu,m)
    assert direct(adj,L)==new and direct(adj,[set(range(4*s))]*len(L))==const
direct_check(1,1,2); print("direct count of all colourings agrees (k=4, 9 vertices)")
for s,nu,ms in ((1,1,(2,10,20,30,40)),(2,1,(40,60,80,100)),(1,2,(2,6,10,14,20)),(1,3,(6,10))):
    for m in ms:
        a,b,best,claim,P=counts(s,nu,m)
        print(f"k={4*s} core={3*nu} m={m} top-t<={m+3*nu-2} log(new/const)={math.log(a)-math.log(b):.3f} not ECC={a<b} max mean-gain sum {best} claimed {claim} of {P}")
# certificate for large parameters: n log k + M log(k-2+S/M) < log k + M log(k-1)
print("largest certified k for given t (t excluded, m+3nu-2<t)")
for t in (100,300,1000,3000,10**4,10**5,10**6):
    bestk=0
    for frac in [i/40 for i in range(4,37)]:
        nu=max(1,int(frac*t/3)); m=(t+1-3*nu)//2*2
        if m<2: continue
        n=3*nu; P=n*(n-1)//2; M=m*P; S=3*nu*(nu-1)/2+2.5*nu*nu
        def ok(k): return (n-1)*math.log(k)+M*math.log1p(-(1-S/P)/(k-1))<0
        lo,hi=1,1
        while ok(4*hi+0): hi*=2
        lo=hi//2
        while hi-lo>1:
            mid=(lo+hi)//2
            if ok(4*mid): lo=mid
            else: hi=mid
        bestk=max(bestk,4*lo)
    print(t,bestk,"k*log k/t^2 =",round(bestk*math.log(max(bestk,2))/t**2,5), "k/t =",round(bestk/t,3))
