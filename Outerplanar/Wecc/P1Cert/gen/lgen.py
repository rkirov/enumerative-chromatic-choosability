# mirror of the Lean enumeration `gen (TyL k) k` (order included) and the budget filter
import sys
sys.path.insert(0,'/tmp/claude-1000/s/648696080771/scratchpad/p1')
def TyL(k):
    out=[(0,True,True)]
    for n in range(1,k+1):
        out+= [(n,False,False),(n,False,True),(n,True,False),(n,True,True)]
    return out
def size(t): return 1 if t[0]==0 else t[0]
def gen(ts,left):
    if not ts: return [[]] if left==0 else []
    t=ts[0]; out=[]
    for j in range(left//size(t)+1):
        for st in gen(ts[1:],left-j*size(t)):
            out.append(st if j==0 else [(t,j)]+st)
    return out
def budget_ok(k,st):
    nS=0;nF=0
    for (t,mu) in st:
        n,a,b=t
        if n==0: nS+=mu
        else:
            nS+=mu*(n-1+(1 if b else 0)); nF+=mu*(1 if a else 0)
    return nS+nF<=k
def genF(k): return [st for st in gen(TyL(k),k) if budget_ok(k,st)]
def to_py(st):
    # Lean st -> python structure tuple (sorted list of comp types)
    out=[]
    for (t,mu) in st:
        n,a,b=t
        c=('L',) if n==0 else ('P',n,1 if a else 0,1 if b else 0)
        out+=[c]*mu
    return tuple(sorted(out))
if __name__=="__main__":
    from roles import structures
    for k in range(5,9):
        g=gen(TyL(k),k); f=genF(k)
        S=set(structures(k)); F=set(to_py(st) for st in f)
        print(k,len(g),len(f),len(S),F==S)
