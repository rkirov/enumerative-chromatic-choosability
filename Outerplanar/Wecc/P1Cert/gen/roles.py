# role-symmetric per-cell dual certificates for chain-type SI on P1 (Lemma D, per cell)
import sys, math
from fractions import Fraction as Fr
import numpy as np
sys.path.insert(0,'/home/rado/graph_coloring/ai_research_notes/k24free/fable7')
# component types: ('L',) loop ; ('P',n,a,b) path/isolated (n>=1), a=[start in T], b=[end in S]
def comp_types(k):
    T=[('L',)]
    for n in range(1,k+1):
        for a in (0,1):
            for b in (0,1): T.append(('P',n,a,b))
    return T
def size(c): return 1 if c[0]=='L' else c[1]
def budget(c): return 1 if c[0]=='L' else c[1]-1+c[2]+c[3]
def structures(k):
    T=comp_types(k); out=[]
    def rec(i,left,bud,cur):
        if left==0: out.append(tuple(cur)); return
        for j in range(i,len(T)):
            c=T[j]
            if size(c)<=left and bud+budget(c)<=k:
                cur.append(c); rec(j,left-size(c),bud+budget(c),cur); cur.pop()
    rec(0,k,0,[]); return out
# roles: ('L',) or ('P',n,a,b,i)
def inS(r): return 1 if r[0]=='L' else (1 if r[4]<r[1]-1 else r[3])
def inT(r): return 1 if r[0]=='L' else (1 if r[4]>0 else r[2])
def nxt(r): return None if r[0]=='L' or r[4]==r[1]-1 else r[:4]+(r[4]+1,)
def prv(r): return None if r[0]=='L' or r[4]==0 else r[:4]+(r[4]-1,)
def roles_of(st):
    N={}
    for c in st:
        rs=[('L',)] if c[0]=='L' else [c+(i,) for i in range(c[1])]
        for r in rs: N[r]=N.get(r,0)+1
    return N
def setup(k,R,st):
    N=roles_of(st); roles=sorted(N)
    nS=sum(N[r] for r in roles if inS(r)); nT=sum(N[r] for r in roles if inT(r))
    So=k-nS; To=k-nT    # |S\L|, |T\L|
    # number of c in S\L with sigma c in L  = #{d in T∩L : sigma^-1 d not in L} = #first-with-a=1
    nin=sum(N[r] for r in roles if r[0]=='P' and r[4]==0 and r[2]==1)
    lastout=lambda r: r[0]=='P' and r[4]==r[1]-1 and r[3]==1   # in S, sigma c not in L
    firstin=lambda r: r[0]=='P' and r[4]==0 and r[2]==1        # in T, sigma^-1 d not in L
    cls={}   # class -> (mass, mult dict)
    # OO
    mOO=So*To+(R-1)*(So-nin)
    cls[('OO',)]=(mOO,{})
    for r in roles:
        m=0
        if inS(r): m+=To+(R-1)*(1 if lastout(r) else 0)
        if inT(r): m+=So+(R-1)*(1 if firstin(r) else 0)
        if inS(r) and inT(r): m+= (R if r[0]=='L' else 1)
        cls[('S',r)]=(N[r]*m,{r:1},m)
    for r1 in roles:
        if not inS(r1): continue
        for r2 in roles:
            if not inT(r2): continue
            cnt=N[r1]*N[r2]-(N[r1] if r1==r2 else 0)
            inn=N[r1] if nxt(r1)==r2 else 0
            if cnt==0: continue
            mult={}
            mult[r1]=mult.get(r1,0)+1; mult[r2]=mult.get(r2,0)+1
            cls[('P',r1,r2)]=(cnt+(R-1)*inn,mult)
    tot=sum(v[0] for v in cls.values())
    assert tot==k*(R+k-1),(tot,st)
    return N,roles,cls
def coeff(k,R,N,kap,val,rho):
    if kap[0]=='OO': return val[0]
    if kap[0]=='S':
        r=kap[1]; return (N[r]-(1 if r==rho else 0))*val[2]
    r1,r2=kap[1],kap[2]; c=val[0]
    if rho==r1: c-=(N[r2]-(1 if r2==rho else 0))+(R-1)*(1 if nxt(rho)==r2 else 0)
    if rho==r2: c-=(N[r1]-(1 if r1==rho else 0))+(R-1)*(1 if prv(rho)==r1 else 0)
    return c
def optimum(k,R,N,roles,cls):
    # minimize sum_kap M_kap log W_kap(y) - (R+k-1) sum_rho N_rho y_rho, W = sum_rho (N-mult) e^y
    K=list(cls); M=np.array([float(cls[x][0]) for x in K])
    A=np.array([[N[r]-cls[x][1].get(r,0) for r in roles] for x in K],float)
    n=np.array([N[r] for r in roles],float); c=float(R+k-1)
    y=np.zeros(len(roles))
    def f(y):
        e=np.exp(y); W=A@e; return M@np.log(W)-c*(n@y)
    for it in range(200):
        e=np.exp(y); W=A@e; P=A*e/W[:,None]
        g=M@P - c*n
        H=np.diag(M@P)-(P*M[:,None]).T@P
        H+=1e-12*np.eye(len(y))+np.outer(n,n)/ (n@n)
        d=-np.linalg.solve(H,g)
        if -g@d<1e-26: break
        s=1.0; f0=f(y)
        while f(y+s*d)>f0+0.3*s*(g@d) and s>1e-12: s/=2
        y=y+s*d
    e=np.exp(y); W=A@e
    Pf={x:{r:e[j]/W[i] for j,r in enumerate(roles)} for i,x in enumerate(K)}
    return f(y),Pf
def h1(k,R): return R*k*math.log(k-1)+k*(k-1)*math.log(k-2)
if __name__=="__main__":
    k=int(sys.argv[1]); R=Fr(sys.argv[2])
    worst=None
    for st in structures(k):
        if st==tuple([('L',)]*k): continue
        N,roles,cls=setup(k,R,st)
        val,P=optimum(k,R,N,roles,cls)
        marg=(val-h1(k,float(R)))/(k*float(R+k-1))
        if worst is None or marg<worst[0]: worst=(marg,st)
    print(k,len(structures(k)),worst)
