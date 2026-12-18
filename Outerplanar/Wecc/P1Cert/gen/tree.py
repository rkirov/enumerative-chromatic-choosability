import sys
sys.path.insert(0,'/tmp/claude-1000/s/648696080771/scratchpad/p1')
from lgen import TyL, size, gen, budget_ok
LEAF=60
def okst(k,st): return budget_ok(k,st) and st!=[((0,True,True),k)]
def build(k):
    ts=TyL(k)
    def node(i,left,pre):
        g=gen(ts[i:],left)
        if len(g)<=LEAF:
            valid=[pre+st for st in g if okst(k,pre+st)]
            return ('leaf',i,left,pre,valid)
        t=ts[i]; ch=[]
        for j in range(left//size(t)+1):
            ch.append(node(i+1,left-j*size(t),pre if j==0 else pre+[(t,j)]))
        return ('node',i,left,pre,t,ch)
    return node(0,k,[])
def leaves(n):
    if n[0]=='leaf': yield n
    else:
        for c in n[5]: yield from leaves(c)
if __name__=="__main__":
    from lgen import genF
    for k in range(5,9):
        T=build(k); L=list(leaves(T))
        flat=[s for l in L for s in l[4]]
        F=[s for s in genF(k) if s!=[((0,True,True),k)]]
        print(k,len(L),"leaves",len(flat),flat==F, max(len(l[4]) for l in L))
