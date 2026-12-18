# Emit P1c certificate modules aligned to a split tree of the enumeration (see ChainP1Cov.lean).
import sys, os, time
sys.path.insert(0,'/tmp/claude-1000/s/648696080771/scratchpad/p1')
from cert4 import Rhat
from gen_lean import record, wwrap, HDR, ROOT
from tree import build, leaves
from lgen import size
CH=50
def b(x): return 'true' if x else 'false'
def stlit(st):
    if not st: return "([] : SType)"
    return "[" + ", ".join(f"(({t[0]}, {b(t[1])}, {b(t[2])}), {mu})" for (t,mu) in st) + "]"
def tlit(t): return f"({t[0]}, {b(t[1])}, {b(t[2])})"
def main(k):
    R=Rhat(k); T=build(k); L=list(leaves(T))
    # pack leaves into chunks
    chunks=[]; cur=[]; cnt=0
    for l in L:
        if cur and cnt+len(l[4])>CH:
            chunks.append(cur); cur=[]; cnt=0
        cur.append(l); cnt+=len(l[4])
    if cur: chunks.append(cur)
    leafname={}
    hdr=HDR.replace("import Outerplanar.Wecc.ChainP1Check","import Outerplanar.Wecc.ChainP1Cov")
    worst=1.0; base=0
    for ci,ch in enumerate(chunks):
        recs=[s for l in ch for s in l[4]]; m=len(recs)
        out=hdr.replace('{k}',str(k)).replace('{a}',str(base)).replace('{b}',str(base+m-1))
        for ri,st in enumerate(recs):
            lines,mg=record(k,R,st); worst=min(worst,mg)
            lines[0]="  "+lines[0].lstrip()[1:]; lines[-1]=lines[-1][:-1]
            out+=f"/-- Certificate {base+ri}. -/\ndef r{ci:02d}_{ri:02d} : SType × List ℕ × List (ℕ × ℕ) :=\n  ("
            out+="\n".join(lines).lstrip()+")\n\n"
            out+=(f"theorem ok{ci:02d}_{ri:02d} : StCert {k} {R.numerator} {R.denominator} r{ci:02d}_{ri:02d}.1\n"
                  f"    r{ci:02d}_{ri:02d}.2.1 r{ci:02d}_{ri:02d}.2.2 := by\n  decide +kernel\n\n")
        out+=f"/-- Certificates {base}–{base+m-1}. -/\n"
        out+=f"def d{ci:02d} : List (SType × List ℕ × List (ℕ × ℕ)) :=\n"
        out+=wwrap("["+", ".join(f"r{ci:02d}_{i:02d}" for i in range(m))+"]",2)+"\n\n"
        def nest(i):
            return "(forall_mem_nil_of _)" if i==m else f"(forall_mem_cons_of ok{ci:02d}_{i:02d} {nest(i+1)})"
        out+=(f"theorem ok{ci:02d} : ∀ c ∈ d{ci:02d}, StCert {k} {R.numerator} {R.denominator} "
              f"c.1 c.2.1 c.2.2 :=\n"+wwrap(nest(0)[1:-1],2)+"\n\n")
        for li,l in enumerate(ch):
            _,i,left,pre,valid=l
            name=f"cov{ci:02d}_{li:02d}"; leafname[id(l)]=(name,ci)
            out+=f"theorem {name} :\n"+wwrap(f"Cov {k} ((TyL {k}).drop {i}) {left} {stlit(pre)} (d{ci:02d}.map (·.1)) := by",4)+"\n  decide +kernel\n\n"
        out+=f"end Outerplanar.Wecc.P1K{k}\n"
        open(f"{ROOT}/K{k}_{ci:02d}.lean",'w').write(out)
        base+=m
    n=len(chunks)
    open(f"{ROOT}/K{k}.lean",'w').write(assembly(k,R,n,base,T,leafname))
    print(k,base,"structures",n,"chunks",len(L),"leaves; worst margin",worst)
def assembly(k,R,n,cnt,T,leafname):
    def nest(i): return f"d{i:02d}" if i==n-1 else f"d{i:02d} ++ ({nest(i+1)})"
    def nestok(i): return f"ok{i:02d}" if i==n-1 else f"forall_mem_append_of ok{i:02d} ({nestok(i+1)})"
    imps="".join(f"import Outerplanar.Wecc.P1Cert.K{k}_{i:02d}\n" for i in range(n))
    s=f"""/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.ChainP1Small
{imps}
/-!
# Proposition P1c, `k = {k}`

The {cnt} certificates (the structures of `genF {k}` but the loops) cover the enumeration (`cov`,
assembled from the pieces `cov…` of the certificate modules by `cov_split`), so
`ChainSI {k} 0 (ρ² (1 + ε₀))` (`chainSI_{k}`), with `ρ² (1 + ε₀) = {R.numerator}/{R.denominator}`.

## Provenance

Proposition P1c of `ai_research_notes/k24free/FABLE_CHAINS.md` (Lemma D, §2.2, refereed CORRECT
in `ai_research_notes/k24free/REFEREE_CHAINS.md`).

Formalized by Claude.
-/

namespace Outerplanar.Wecc.P1K{k}

open Outerplanar.Wecc

/-- All certificates. -/
def data : CertData :=
{wwrap(nest(0),2)}

theorem ok : ∀ c ∈ data, StCert {k} {R.numerator} {R.denominator} c.1 c.2.1 c.2.2 :=
{wwrap(nestok(0),2)}

"""
    for i in range(n):
        s+=(f"theorem sub{i:02d} : ∀ x ∈ d{i:02d}.map (·.1), x ∈ data.map (·.1) := by\n"
            f"  intro x hx\n  simp only [data, List.map_append, List.mem_append]\n  simp [hx]\n\n")
    cnt_nodes=[0]
    def emit(node):
        # returns a term proving the node's Cov statement (for data.map)
        if node[0]=='leaf':
            name,ci=leafname[id(node)]
            return f"cov_mono sub{ci:02d} {name}"
        _,i,left,pre,t,ch=node
        terms=[emit(c) for c in ch]
        cnt_nodes[0]+=1; nm=f"node{cnt_nodes[0]:03d}"
        J=len(ch)
        body=f"theorem {nm} :\n"+wwrap(f"Cov {k} ((TyL {k}).drop {i}) {left} {stlit(pre)} (data.map (·.1)) :=",4)+"\n"
        body+=f"  cov_split {tlit(t)} rfl fun j hj => match j, hj with\n"
        for j,tm in enumerate(terms):
            body+=wwrap(f"| {j}, _ => {tm}",2)+"\n"
        body+=f"  | n + {J}, h => absurd h (by simp [tySize])\n\n"
        nonlocal_out.append(body)
        return nm
    nonlocal_out=[]
    root=emit(T)
    s+="".join(nonlocal_out)
    s+=f"""theorem cov : Cov {k} ((TyL {k}).drop 0) {k} [] (data.map (·.1)) := {root}

end Outerplanar.Wecc.P1K{k}

namespace Outerplanar.Wecc

/-- **Proposition P1c, `k = {k}`.** -/
theorem chainSI_{k} : ChainSI {k} 0 (rho {k} ^ 2 * (1 + eps0 {k})) := by
  have e : rho {k} ^ 2 * (1 + eps0 {k}) = (({R.numerator} : ℕ) : ℝ) / ({R.denominator} : ℕ) := by
    norm_num [rho, eps0]
  rw [e]
  exact chainSI_of_data (by norm_num) (by norm_num) (by norm_num) P1K{k}.data P1K{k}.cov
    P1K{k}.ok

end Outerplanar.Wecc
"""
    return s
if __name__=="__main__":
    main(int(sys.argv[1]))
