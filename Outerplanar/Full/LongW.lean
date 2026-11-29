/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.LongWCov
import Outerplanar.Full.LongTail

/-!
# Long faces with one W side (milestone M8, component C9)

**`c9_closed`** — a face with `m ≥ 3` interior vertices whose sides are all D1 or DX except one side
in W gives S(3) on its root edge. With `p` sides before the W side and `q = m - p` after it:

* if `p ≥ 4` and `(p, q) ≠ (4, 0)`, or `q ≥ 4` and `(q, p) ≠ (4, 0)`: the analytic tail
  (`c9_tail`, with the vertex marginal `20/9` of W at both ends, `WSq.vert20`, `WSq.colVert20`);
* otherwise `(p, q)` is one of the twelve ordered small pairs: certificates (`c9_small`,
  `c9_cover`).

Component C9 of `ai_research_notes/OUTERPLANAR_FULL_3ECC_2026-11-28.md` (agy, 2026-11-28
interactive session; refereed in `coord/tasks/R10-ref-logic/REPORT.md`). Formal statements new to
this project; formalized by Claude.
-/

namespace Outerplanar.Full

open Finset

/-- A D1 or DX side dominates `K` in aligned enumerations. -/
theorem kDom_of_unloaded {S T : Finset ℕ} {F : ℕ → ℕ → ℝ} {A : ℝ} (hS : S.card = 3)
    (hT : T.card = 3) (hA : 0 ≤ A) (h : Dominant S T F A ∨ DomX S T F A) : KDom S T F A := by
  rcases h with h | h
  · exact Dominant.kDom h
  · exact h.kDom hS hT hA

/-- **Component C9: a long face with one W side and D1/DX sides gives S(3).** -/
theorem c9_closed {m : ℕ} (hm : 3 ≤ m) {Lu Lv : Finset ℕ} {Li : Fin m → Finset ℕ}
    (hLu : Lu.card = 3) (hLv : Lv.card = 3) (hLi : ∀ j, (Li j).card = 3)
    {E : Fin (m + 1) → ℕ → ℕ → ℝ} (hE0 : ∀ j c d, 0 ≤ E j c d) {A : Fin (m + 1) → ℝ}
    (hA : ∀ j, 0 < A j) (p : Fin (m + 1))
    (hW : WSq (pathList Lu Lv Li p.castSucc) (pathList Lu Lv Li p.succ) (E p) (A p))
    (hU : ∀ j, j ≠ p →
      Dominant (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j) ∨
        DomX (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j)) :
    HexB Lu Lv (faceSum Li (fun _ _ => 1) E) (faceConst3 m * ∏ j, A j) 3 := by
  have hK : ∀ j, j ≠ p →
      KDom (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j) :=
    fun j hj => kDom_of_unloaded (pathList_card3 hLu hLv hLi _) (pathList_card3 hLu hLv hLi _)
      (hA j).le (hU j hj)
  have hmq : p.val + (m - p.val) = m := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp p.isLt)
  by_cases ht : (4 ≤ p.val ∧ ¬ (p.val = 4 ∧ m - p.val = 0)) ∨
      (4 ≤ m - p.val ∧ ¬ (m - p.val = 4 ∧ p.val = 0))
  · exact c9_tail hLu hLv hLi hE0 hA p (hW.vert20 (hA p)) (hW.colVert20 (hA p)) hK ht
  · refine c9_small hLu hLv hLi hE0 hA p hW hK (c9_cover (by rw [hmq]; exact hm) ?_)
    clear hW hK hU hE0 hA hLi
    omega

end Outerplanar.Full
