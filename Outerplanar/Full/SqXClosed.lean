/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.SqXT1
import Outerplanar.Full.SqXT23
import Outerplanar.Full.SqXT23Cov
import Outerplanar.Full.SqLoaded

/-!
# The automaton closes on triangles and squares (milestone M7)

**`sq_closed`** — the square closure of the four-state automaton with the concrete W
(`(autoSys wSq_spec).RuleSound ATag.auto 2`): components C2 (`sq0_closed`), C3 (`sq1_closed`),
C4 (`sq2_closed`), C5 (`sq3_closed`), C6-T2 (`sqT2_close`) and C6-T3 (`sqT3_close`), split by the
states of the three sides. With **`tri_closed_wsq`** (C1 and C6-T1, `Outerplanar/Full/SqXT1.lean`),
**`autoClosed_le_two`**: the face closure for all faces of length at most four.

The automaton proof is agy's (2026-11-28 interactive session,
`ai_research_notes/OUTERPLANAR_FULL_3ECC_2026-11-28.md`); the six-families are
Bradshaw–Masařík–Stacho (J. Graph Theory 2022, Theorem 3.2). Formal statements new to this
project; formalized by Claude.
-/

namespace Outerplanar.Full

open Finset

section square

variable {Lu Lv : Finset ℕ} {Li : Fin 2 → Finset ℕ} {E : Fin 3 → ℕ → ℕ → ℝ} {A : Fin 3 → ℝ}

theorem one_loaded (hLu : Lu.card = 3) (hLv : Lv.card = 3) (hLi : ∀ j, (Li j).card = 3)
    (hE0 : ∀ j c d, 0 ≤ E j c d) (hA : ∀ j, 0 < A j) (p : Fin 3)
    (hU : ∀ j, j ≠ p →
      Dominant (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j) ∨
        DomX (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j))
    (hL : WSq (pathList Lu Lv Li p.castSucc) (pathList Lu Lv Li p.succ) (E p) (A p) ∨
      HexB (pathList Lu Lv Li p.castSucc) (pathList Lu Lv Li p.succ) (E p) (A p) 3) :
    AutoCls WSq Lu Lv (faceSum Li (fun _ _ => 1) E) (faceConst3 2 * ∏ j, A j) := by
  rcases hL with hw | hs
  · refine sqT2_close t2exc h1_cov t2al_cov t2ad_cov p hLu hLv hLi hE0 hA
      (by rwa [pathList_sqL, pathList_sqL] at hw) fun j hj => ?_
    have := hU j hj
    rwa [pathList_sqL, pathList_sqL] at this
  · exact sq1_closed p Lu Lv Li hLu hLv hLi E hE0 A hA hU hs

theorem two_loaded (hLu : Lu.card = 3) (hLv : Lv.card = 3) (hLi : ∀ j, (Li j).card = 3)
    (hE0 : ∀ j c d, 0 ≤ E j c d) (hA : ∀ j, 0 < A j) (q : Fin 3)
    (hq : Dominant (pathList Lu Lv Li q.castSucc) (pathList Lu Lv Li q.succ) (E q) (A q) ∨
      DomX (pathList Lu Lv Li q.castSucc) (pathList Lu Lv Li q.succ) (E q) (A q))
    (hL : ∀ j, j ≠ q →
      WSq (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j) ∨
        HexB (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j) 3) :
    AutoCls WSq Lu Lv (faceSum Li (fun _ _ => 1) E) (faceConst3 2 * ∏ j, A j) := by
  classical
  by_cases hs : ∀ j, j ≠ q →
      HexB (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j) 3
  · exact Or.inr (Or.inr (Or.inr (sq2_closed q Lu Lv Li hLu hLv hLi E hE0 A hA hq hs)))
  · push_neg at hs
    obtain ⟨j1, hj1, hn⟩ := hs
    have hw := (hL j1 hj1).resolve_right hn
    obtain ⟨ht1, ht2, -⟩ := thd_facts q j1 hj1
    have h3 : HexB (sqL Lu Lv Li (thd q j1).castSucc) (sqL Lu Lv Li (thd q j1).succ)
        (E (thd q j1)) (A (thd q j1)) (200 / 81) := by
      rw [← pathList_sqL, ← pathList_sqL]
      rcases hL _ ht1 with h | h
      · exact h.hex (hA _).le
      · exact h.anti (hA _).le (by norm_num)
    exact sqT3_close t3exc h1_cov t3al_cov t3ad_cov q j1 hj1 hLu hLv hLi hE0 hA
      (by rwa [pathList_sqL, pathList_sqL] at hw) (by rwa [pathList_sqL, pathList_sqL] at hq) h3

end square

/-- **The square closure of the automaton** (components C2–C5 and C6-T2/T3). -/
theorem sq_closed : (autoSys wSq_spec).RuleSound ATag.auto 2 fun _ => ATag.auto := by
  intro Lu Lv Li hLu hLv hLi E hE0 A hA hE
  change ∀ j, AutoCls WSq _ _ (E j) (A j) at hE
  change AutoCls WSq Lu Lv (faceSum Li (fun _ _ => 1) E) (faceConst3 2 * ∏ j, A j)
  classical
  have hL : ∀ j, ¬ (Dominant (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j) ∨
      DomX (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j)) →
      WSq (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j) ∨
        HexB (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j) 3 := by
    intro j hj
    rcases hE j with h | h | h | h
    · exact absurd (Or.inl h) hj
    · exact absurd (Or.inr h) hj
    · exact Or.inl h
    · exact Or.inr h
  have h200 : ∀ j, ¬ (Dominant (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j) ∨
      DomX (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j)) →
      HexB (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j) (200 / 81) := by
    intro j hj
    rcases hL j hj with h | h
    · exact h.hex (hA j).le
    · exact h.anti (hA j).le (by norm_num)
  by_cases h0 : Dominant (pathList Lu Lv Li (0 : Fin 3).castSucc) (pathList Lu Lv Li (0 : Fin 3).succ)
      (E 0) (A 0) ∨ DomX (pathList Lu Lv Li (0 : Fin 3).castSucc) (pathList Lu Lv Li (0 : Fin 3).succ)
      (E 0) (A 0) <;>
  by_cases h1 : Dominant (pathList Lu Lv Li (1 : Fin 3).castSucc) (pathList Lu Lv Li (1 : Fin 3).succ)
      (E 1) (A 1) ∨ DomX (pathList Lu Lv Li (1 : Fin 3).castSucc) (pathList Lu Lv Li (1 : Fin 3).succ)
      (E 1) (A 1) <;>
  by_cases h2 : Dominant (pathList Lu Lv Li (2 : Fin 3).castSucc) (pathList Lu Lv Li (2 : Fin 3).succ)
      (E 2) (A 2) ∨ DomX (pathList Lu Lv Li (2 : Fin 3).castSucc) (pathList Lu Lv Li (2 : Fin 3).succ)
      (E 2) (A 2)
  · exact sq0_closed Lu Lv Li hLu hLv hLi E hE0 A hA fun j => by fin_cases j <;> assumption
  · exact one_loaded hLu hLv hLi hE0 hA 2 (fun j hj => by fin_cases j <;> first | assumption | exact absurd rfl hj) (hL 2 h2)
  · exact one_loaded hLu hLv hLi hE0 hA 1 (fun j hj => by fin_cases j <;> first | assumption | exact absurd rfl hj) (hL 1 h1)
  · exact two_loaded hLu hLv hLi hE0 hA 0 h0 fun j hj => by
      fin_cases j
      · exact absurd rfl hj
      · exact hL 1 h1
      · exact hL 2 h2
  · exact one_loaded hLu hLv hLi hE0 hA 0 (fun j hj => by fin_cases j <;> first | assumption | exact absurd rfl hj) (hL 0 h0)
  · exact two_loaded hLu hLv hLi hE0 hA 1 h1 fun j hj => by
      fin_cases j
      · exact hL 0 h0
      · exact absurd rfl hj
      · exact hL 2 h2
  · exact two_loaded hLu hLv hLi hE0 hA 2 h2 fun j hj => by
      fin_cases j
      · exact hL 0 h0
      · exact hL 1 h1
      · exact absurd rfl hj
  · exact Or.inr (Or.inr (Or.inr (sq3_closed Lu Lv Li hLu hLv hLi E hE0 A hA fun j => by
      fin_cases j
      · exact h200 0 h0
      · exact h200 1 h1
      · exact h200 2 h2)))

/-- **The face closure for faces of length three and four** (`m = 1, 2`). -/
theorem autoClosed_le_two (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ 2) :
    (autoSys wSq_spec).RuleSound ATag.auto m fun _ => ATag.auto := by
  interval_cases m
  · exact tri_closed_wsq
  · exact sq_closed

end Outerplanar.Full
