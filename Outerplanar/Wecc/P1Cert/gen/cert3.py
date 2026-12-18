# Reference implementation of the kernel checker, scheme 3: dyadic Gibbs table, row pivots,
# two-hop column flow, artanh log bounds.  Mirrors ChainP1Check.lean.
import sys, math
from fractions import Fraction as Fr
sys.path.insert(0,'/tmp/claude-1000/s/648696080771/scratchpad/p1')
from roles import structures, roles_of, inS, inT, nxt, setup, optimum
from cert2 import cellF, key_off, mult, Rhat, LOOP, firstIn, lastOut, hasNext, isLoop
D=30; NT=5
L2LO=Fr(6931471803,10**10); L2UP=Fr(6931471808,10**10)
def rdn(q,b=D): return Fr(math.floor(q*2**b),2**b)
def rupp(q,b=D): return Fr(math.ceil(q*2**b),2**b)
def ser(u): return sum(2*u**(2*i+1)/(2*i+1) for i in range(NT))
def tail(u): return 2*u**(2*NT+1)/((2*NT+1)*(1-u*u))
def normY(q):
    j=(q.numerator.bit_length()-1)-(q.denominator.bit_length()-1)
    y=q/Fr(2)**j
    if y<1: j-=1; y*=2
    return j,y
def logLoQ(q):
    j,y=normY(q); y=rdn(y)
    if 1<=y<=2:
        u=(y-1)/(y+1); return (j*L2LO if j>=0 else j*L2UP)+ser(u)
    return 1-1/q
def logUpQ(q):
    j,y=normY(q); y=rupp(y)
    if 1<=y<=2:
        u=(y-1)/(y+1); return (j*L2UP if j>=0 else j*L2LO)+ser(u)+tail(u)
    return q-1
def lidx(roles,kap):
    m=len(roles)
    if kap[0]=='OO': return 0
    if kap[0]=='S': return 1+roles.index(kap[1])
    return m+1+roles.index(kap[1])*m+roles.index(kap[2])
def rel(N,roles,So,To,kap):
    if kap[0]=='OO': return So>0 and To>0
    if kap[0]=='S':
        r=kap[1]; return (So>0 and inT(r)) or (To>0 and inS(r)) or (inS(r) and inT(r))
    a,b=kap[1],kap[2]; return inS(a) and inT(b) and (a!=b or N[a]>=2)
def massF(k,R,N,So,To,nin,kap):
    if kap[0]=='OO': return So*To+(R-1)*(So-nin)
    if kap[0]=='S':
        r=kap[1]
        return N[r]*((To+(R-1)*(1 if lastOut(r) else 0) if inS(r) else 0)+
                     (So+(R-1)*(1 if firstIn(r) else 0) if inT(r) else 0)+
                     ((R if isLoop(r) else 1) if inS(r) and inT(r) else 0))
    a,b=kap[1],kap[2]
    return N[a]*N[b]-(N[a] if a==b else 0)+(R-1)*(N[a] if hasNext(a) and nxt(a)==b else 0)
def prepare(k,R,st,om):
    """returns via list (Lean class indices per role index; via[0]=0)"""
    N=roles_of(st); roles=sorted(N); m=len(roles)
    So=k-sum(N[r] for r in roles if inS(r)); To=k-sum(N[r] for r in roles if inT(r))
    nin=sum(N[r] for r in roles if firstIn(r))
    K=[('OO',)]+[('S',r) for r in roles]+[('P',a,b) for a in roles for b in roles]
    K=[kap for kap in K if rel(N,roles,So,To,kap)]
    M={kap:massF(k,R,N,So,To,nin,kap) for kap in K}
    nn={kap:{r:N[r]-mult(kap,r) for r in roles} for kap in K}
    W={kap:sum(nn[kap][r]*om[r] for r in roles) for kap in K}
    C=lambda kap,r: M[kap]*nn[kap][r]/N[r]
    r0=roles[0]; via=[0]*m
    for j,r in enumerate(roles[1:],1):
        cand=[kap for kap in K if nn[kap][r]>0 and nn[kap][r0]>0 and M[kap]>0]
        if not cand: return None
        kap=max(cand,key=lambda x: min(C(x,r)*om[r]/W[x],C(x,r0)*om[r0]/W[x]))
        via[j]=lidx(roles,kap)
    return via
def certify(k,R,st,om,via):
    N=roles_of(st); roles=sorted(N); m=len(roles)
    So=k-sum(N[r] for r in roles if inS(r)); To=k-sum(N[r] for r in roles if inT(r))
    nin=sum(N[r] for r in roles if firstIn(r))
    Kall=[('OO',)]+[('S',r) for r in roles]+[('P',a,b) for a in roles for b in roles]
    K=[kap for kap in Kall if rel(N,roles,So,To,kap)]
    byidx={lidx(roles,kap):kap for kap in Kall}
    M={kap:massF(k,R,N,So,To,nin,kap) for kap in Kall}
    nn={kap:{r:N[r]-mult(kap,r) for r in roles} for kap in Kall}
    W={kap:sum(nn[kap][r]*om[r] for r in roles) for kap in K}
    P={kap:{r:Fr(0) for r in roles} for kap in Kall}
    for kap in K:
        for r in roles: P[kap][r]=rdn(Fr(om[r])/W[kap])
        piv=next(r for r in roles if nn[kap][r]>0)
        P[kap][piv]+=(1-sum(nn[kap][r]*P[kap][r] for r in roles))/nn[kap][piv]
    def col(r):
        return cellF(k,R,N,roles,So,To,nin,lambda a,b: P[key_off(a,b)][r],lambda q: P[('S',q)][r], r)
    r0=roles[0]
    ds={r:None for r in roles}
    for j,r in enumerate(roles[1:],1):
        kap=byidx[via[j]]
        ds[r]=(R+k-1-col(r))/(M[kap]*nn[kap][r]/N[r])
    for j,r in enumerate(roles[1:],1):
        kap=byidx[via[j]]
        P[kap][r]+=ds[r]; P[kap][r0]-=nn[kap][r]*ds[r]/nn[kap][r0]
    for kap in K:
        if sum(nn[kap][r]*P[kap][r] for r in roles)!=1: return None,'row'
        if not W[kap]>0: return None,'W'
        for r in roles:
            if P[kap][r]<0: return None,'neg'
    for r in roles:
        if col(r)!=R+k-1: return None,'col'
    lw={kap:logLoQ(Fr(W[kap])) for kap in K}; uo={r:logUpQ(Fr(om[r])) for r in roles}
    LB={kap:Fr(0) for kap in Kall}
    for kap in K:
        LB[kap]=sum(nn[kap][r]*(P[kap][r]*(lw[kap]-uo[r])+P[kap][r]-P[kap][r]**2*W[kap]/om[r]) for r in roles)
    E=cellF(k,R,N,roles,So,To,nin,lambda a,b: LB[key_off(a,b)],lambda q: LB[('S',q)],None)
    h=R*k*logUpQ(Fr(k-1))+k*(k-1)*logUpQ(Fr(k-2))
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
        om=omega_of(k,R,st); via=prepare(k,R,st,om)
        if via is None: bad+=1; print("BAD novia",st); continue
        mg,why=certify(k,R,st,om,via)
        if mg is None or mg<=0: bad+=1; print("BAD",st,mg,why); continue
        if worst is None or mg<worst[0]: worst=(mg,st)
    print(k,len(sel),"bad",bad,"worst",float(worst[0]),worst[1])
