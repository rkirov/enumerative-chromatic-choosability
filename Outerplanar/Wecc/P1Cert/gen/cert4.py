# Scheme 4: dual value D(omega) at integer role weights, minus the penalty of the two-hop column
# flow; all in natural-number fixed point.  Mirrors ChainP1Check.lean.
import sys, math
from fractions import Fraction as Fr
sys.path.insert(0,'/tmp/claude-1000/s/648696080771/scratchpad/p1')
from roles import structures, roles_of, inS, inT, nxt, setup, optimum
from cert3 import Rhat, LOOP, firstIn, lastOut, hasNext, isLoop, rel, massF, lidx
FB=64; F=1<<FB; NT=6
L2LO=Fr(6931471803,10**10); L2UP=Fr(6931471808,10**10)
L2LOn=(L2LO*F).numerator//(L2LO*F).denominator
L2UPn=-((-(L2UP*F).numerator)//(L2UP*F).denominator)
def cdiv(a,b): return -((-a)//b)
def LLo(n):   # LLo/F <= log n
    j=n.bit_length()-1; a=n-(1<<j); b=n+(1<<j)
    U=a*F//b; Up=U; s=0
    for i in range(NT):
        s+=2*Up//(2*i+1); Up=Up*U*U//(F*F)
    return j*L2LOn+s
def LUp(n):
    j=n.bit_length()-1; a=n-(1<<j); b=n+(1<<j)
    V=cdiv(a*F,b); Vp=V; s=0
    for i in range(NT):
        s+=cdiv(2*Vp,2*i+1); Vp=cdiv(Vp*V*V,F*F)
    s+=cdiv(9*Vp,4*(2*NT+1))
    return j*L2UPn+s
def check(k,R,st,om,via):
    """om: dict role->int; via: dict role->class key (for roles other than the first)"""
    Rn,Rd=R.numerator,R.denominator
    N=roles_of(st); roles=sorted(N); r0=roles[0]
    So=k-sum(N[r] for r in roles if inS(r)); To=k-sum(N[r] for r in roles if inT(r))
    nin=sum(N[r] for r in roles if firstIn(r))
    Om=sum(N[r]*om[r] for r in roles)
    K=[('OO',)]+[('S',r) for r in roles]+[('P',a,b) for a in roles for b in roles]
    K=[x for x in K if rel(N,roles,So,To,x)]
    def ms(x): return [] if x[0]=='OO' else ([x[1]] if x[0]=='S' else [x[1],x[2]])
    Mn={x:massF(k,R,N,So,To,nin,x)*Rd for x in K}
    for x in K: assert Mn[x].denominator==1 and Mn[x]>=0; Mn[x]=int(Mn[x])
    W={x:Om-sum(om[r] for r in ms(x)) for x in K}
    A1=sum(Mn[x]*LLo(W[x]) for x in K)
    Glo=sum(Mn[x]*F//W[x] for x in K); Ghi=sum(cdiv(Mn[x]*F,W[x]) for x in K)
    Hlo={r:0 for r in roles}; Hhi={r:0 for r in roles}
    for x in K:
        for r in ms(x): Hlo[r]+=Mn[x]*F//W[x]; Hhi[r]+=cdiv(Mn[x]*F,W[x])
    T=Rn+(k-1)*Rd
    XB={}
    for r in roles:
        lo=N[r]*T*F-om[r]*(N[r]*Ghi-Hlo[r]); hi=N[r]*T*F-om[r]*(N[r]*Glo-Hhi[r])
        XB[r]=max(abs(lo),abs(hi))
    nn=lambda x,r: N[r]-ms(x).count(r)
    pen=0; acc={}
    for r in roles[1:]:
        x=via[r]
        if not (x in K and Mn[x]>0 and nn(x,r)>0 and nn(x,r0)>0): return None,'via'
        if not om[r]*F*Mn[x]*nn(x,r)>=XB[r]*W[x]: return None,'pos'
        pen+=cdiv(XB[r]**2*W[x],F*Mn[x]*nn(x,r)*om[r])
        acc[x]=acc.get(x,0)+XB[r]
    for x,s in acc.items():
        if not om[r0]*F*Mn[x]*nn(x,r0)>=s*W[x]: return None,'pos0'
        pen+=cdiv(s*s*W[x],F*Mn[x]*nn(x,r0)*om[r0])
    A2=T*sum(N[r]*LUp(om[r]) for r in roles)
    tgt=Rn*k*LUp(k-1)+k*(k-1)*Rd*LUp(k-2)
    return Fr(A1-A2-pen-tgt,Rd*F)/(k*(R+k-1)),None
def prep(k,R,st,scale):
    N,roles,cls=setup(k,R,st)
    val,Pf=optimum(k,R,N,roles,cls)
    kap=next(iter(Pf)); ws=Pf[kap]; mx=max(ws.values())
    om={r:max(1,round(ws[r]/mx*scale)) for r in roles}
    So=k-sum(N[r] for r in roles if inS(r)); To=k-sum(N[r] for r in roles if inT(r))
    nin=sum(N[r] for r in roles if firstIn(r))
    K=[('OO',)]+[('S',r) for r in roles]+[('P',a,b) for a in roles for b in roles]
    K=[x for x in K if rel(N,roles,So,To,x)]
    def ms(x): return [] if x[0]=='OO' else ([x[1]] if x[0]=='S' else [x[1],x[2]])
    M={x:massF(k,R,N,So,To,nin,x) for x in K}
    Om=sum(N[r]*om[r] for r in roles)
    W={x:Om-sum(om[r] for r in ms(x)) for x in K}
    nn=lambda x,r: N[r]-ms(x).count(r)
    r0=roles[0]; via={}
    for r in roles[1:]:
        cand=[x for x in K if nn(x,r)>0 and nn(x,r0)>0 and M[x]>0]
        via[r]=max(cand,key=lambda x: min(M[x]*nn(x,r)*om[r],M[x]*nn(x,r0)*om[r0])/W[x])
    return om,via
if __name__=="__main__":
    k=int(sys.argv[1]); R=Rhat(k); scale=int(sys.argv[2])
    sts=structures(k)
    sel=sts if len(sys.argv)<4 else sts[int(sys.argv[3])::int(sys.argv[4])]
    worst=None; bad=0
    for st in sel:
        if st==tuple([LOOP]*k): continue
        om,via=prep(k,R,st,scale)
        mg,why=check(k,R,st,om,via)
        if mg is None or mg<=0: bad+=1; print("BAD",st,mg,why); continue
        if worst is None or mg<worst[0]: worst=(mg,st)
    print(k,scale,len(sel),"bad",bad,"worst",float(worst[0]),worst[1])
