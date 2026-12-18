# Reference implementation of the kernel checker: Gibbs table from integer role weights,
# two-hop flow repair of the columns, series log bounds. Mirrors the Lean formulas.
import sys, math
from fractions import Fraction as Fr
sys.path.insert(0,'/tmp/claude-1000/s/648696080771/scratchpad/p1')
from roles import structures, roles_of, inS, inT, nxt, prv, setup, optimum
B=30
L2LO=Fr(6931471803,10**10); L2UP=Fr(6931471808,10**10)
def log2floor(n): return n.bit_length()-1
def series(x,n=14):  # sum_{i<n} x^{i+1}/(i+1)
    s=Fr(0); p=Fr(1)
    for i in range(n): p*=x; s+=p/(i+1)
    return s
def err(x,n=14): ax=abs(x); return ax**(n+1)/(1-ax)
def chooseJ(q): return log2floor(q.numerator)-log2floor(q.denominator)
def logLo(q):
    j=chooseJ(q); y=q/Fr(2)**j
    if y>Fr(4,3): j+=1; y/=2
    if y<Fr(2,3): j-=1; y*=2
    yp=Fr(math.floor(y*2**B),2**B); x=1-yp
    if abs(x)<=Fr(1,2) and yp>0:
        return (j*L2LO if j>=0 else j*L2UP) - series(x) - err(x)
    return 1-1/q
def logUp(q):
    j=chooseJ(q); y=q/Fr(2)**j
    if y>Fr(4,3): j+=1; y/=2
    if y<Fr(2,3): j-=1; y*=2
    yp=Fr(math.ceil(y*2**B),2**B); x=1-yp
    if abs(x)<=Fr(1,2) and yp>0:
        return (j*L2UP if j>=0 else j*L2LO) - series(x) + err(x)
    return q-1
def Rhat(k): return Fr(k-1,k-2)**2*(1+Fr(1,k*(k-2)*(k-3)))
LOOP=('L',)
def isLoop(r): return r==LOOP
def lastOut(r): return r[0]=='P' and r[4]==r[1]-1 and r[3]==1
def firstIn(r): return r[0]=='P' and r[4]==0 and r[2]==1
def hasNext(r): return r[0]=='P' and r[4]<r[1]-1
def key_off(t1,t2):
    if t1 is None and t2 is None: return ('OO',)
    if t1 is None: return ('S',t2)
    if t2 is None: return ('S',t1)
    return ('P',t1,t2)
def mult(kap,rho):
    if kap[0]=='OO': return 0
    if kap[0]=='S': return 1 if kap[1]==rho else 0
    return (1 if kap[1]==rho else 0)+(1 if kap[2]==rho else 0)
def cellF(k,R,N,roles,So,To,nin,Qoff,Qd,ex):
    # sum over cells (c in S, d in T, weight mu) of [z not in {c,d}] Phi(cell); ex = excluded role
    e=lambda r: 1 if r==ex else 0
    nS={None:So}; nT={None:To}
    for r in roles:
        nS[r]=(N[r]-e(r)) if inS(r) else 0
        nT[r]=(N[r]-e(r)) if inT(r) else 0
    tags=[None]+roles
    A=sum(nS[a]*nT[b]*Qoff(a,b) for a in tags for b in tags if nS[a] and nT[b])
    A+=sum((N[r]-e(r))*(Qd(r)-Qoff(r,r)) for r in roles if inS(r) and inT(r))
    Bv=(So-nin)*Qoff(None,None)
    Bv+=sum((N[r]-e(r))*Qoff(None,r) for r in roles if firstIn(r))
    Bv+=sum((N[r]-e(r))*Qd(r) for r in roles if isLoop(r))
    Bv+=sum((N[r]-e(r)-(1 if nxt(r)==ex else 0))*Qoff(r,nxt(r)) for r in roles if hasNext(r))
    Bv+=sum((N[r]-e(r))*Qoff(r,None) for r in roles if lastOut(r))
    return A+(R-1)*Bv
def certify(k,R,st,om):
    N=roles_of(st); roles=sorted(N)
    So=k-sum(N[r] for r in roles if inS(r)); To=k-sum(N[r] for r in roles if inT(r))
    nin=sum(N[r] for r in roles if firstIn(r))
    # classes and masses (mass = cellF with Phi = indicator, no exclusion)
    K=[('OO',)]+[('S',r) for r in roles]+[('P',a,b) for a in roles for b in roles]
    def Mass(kap):
        return cellF(k,R,N,roles,So,To,nin,lambda a,b: 1 if key_off(a,b)==kap else 0,
                     lambda r: 1 if ('S',r)==kap else 0,None)
    M={kap:Mass(kap) for kap in K}
    K=[kap for kap in K if M[kap]!=0]
    nn={kap:{r:N[r]-mult(kap,r) for r in roles} for kap in K}
    W={kap:sum(nn[kap][r]*om[r] for r in roles) for kap in K}
    Ps={kap:{r:Fr(om[r])/W[kap] for r in roles} for kap in K}
    P={kap:dict(Ps[kap]) for kap in K}
    def col(r):
        return cellF(k,R,N,roles,So,To,nin,lambda a,b: P[key_off(a,b)][r] if key_off(a,b) in P else 0,
                     lambda q: P[('S',q)][r] if ('S',q) in P else 0, r)
    C=lambda kap,r: M[kap]*nn[kap][r]/N[r]
    r0=roles[0]; via={}
    dl={r:R+k-1-col(r) for r in roles}
    for r in roles[1:]:
        cand=[kap for kap in K if nn[kap][r]>0 and nn[kap][r0]>0]
        if not cand: return None,'novia'
        kap=max(cand,key=lambda x: min(C(x,r)*Ps[x][r],C(x,r0)*Ps[x][r0]))
        via[r]=kap
        d=dl[r]/C(kap,r)
        P[kap][r]+=d; P[kap][r0]-=nn[kap][r]*d/nn[kap][r0]
    for kap in K:
        assert sum(nn[kap][r]*P[kap][r] for r in roles)==1
        for r in roles:
            if P[kap][r]<0: return None,'neg'
    for r in roles: assert col(r)==R+k-1,(r,float(col(r)-R-k+1))
    lw={kap:logLo(W[kap]) for kap in K}; uo={r:logUp(Fr(om[r])) for r in roles}
    def lb(kap):
        return sum(nn[kap][r]*(P[kap][r]*(lw[kap]-uo[r])+P[kap][r]-P[kap][r]**2/Ps[kap][r]) for r in roles)
    LB={kap:lb(kap) for kap in K}
    E=cellF(k,R,N,roles,So,To,nin,lambda a,b: LB.get(key_off(a,b),0),lambda q: LB.get(('S',q),0),None)
    h=R*k*logUp(Fr(k-1))+k*(k-1)*logUp(Fr(k-2))
    return (E-h)/(k*(R+k-1)),None
def omega_of(k,R,st,scale=10**6):
    N,roles,cls=setup(k,R,st)
    val,Pf=optimum(k,R,N,roles,cls)
    kap=next(iter(Pf)); ws=Pf[kap]; mx=max(ws.values())
    return {r:max(1,round(ws[r]/mx*scale)) for r in roles}
if __name__=="__main__":
    k=int(sys.argv[1]); R=Rhat(k)
    sts=structures(k)
    sel=sts if len(sys.argv)<3 else sts[int(sys.argv[2])::int(sys.argv[3])]
    worst=None; bad=0
    for st in sel:
        if st==tuple([LOOP]*k): continue
        om=omega_of(k,R,st)
        m,why=certify(k,R,st,om)
        if m is None or m<=0: bad+=1; print("BAD",st,m,why); continue
        if worst is None or m<worst[0]: worst=(m,st)
    print(k,len(sel),"bad",bad,"worst",float(worst[0]),worst[1])
