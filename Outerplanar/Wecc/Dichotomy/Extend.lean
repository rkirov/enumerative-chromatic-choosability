/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Calibration
import Outerplanar.Wecc.Dichotomy.Messages

/-!
# Common extensions of two colours

`commonExtension_edgeProd`: the support of a product of fewer than `k / 6` admissible matrices
allows any two colours at a site to be accompanied by the same choices at all other sites. The
sites are treated one after another. A row or column of an admissible matrix has at most three
zeros (`Adm.card_row_zero`, `Adm.card_col_zero`), so every matrix forbids at most six colours at
the current site, three for each of the two configurations.

This is the hypothesis `CommonExtension` of `reduced_marginal_unique`.

## Provenance

`Outerplanar/Wecc/MinorDichotomy.md`, §3.3, refereed in
`ai_research_notes/REFEREE_MINOR_DICHOTOMY.md`. Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k]

theorem card_zero_le {φ : Fin k → ℝ} (h : ∑ j, |φ j - 1| ≤ 3) :
    (univ.filter fun j => φ j = 0).card ≤ 3 := by
  have h1 : ((univ.filter fun j => φ j = 0).card : ℝ) ≤ ∑ j, |φ j - 1| := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine le_trans (Finset.sum_le_sum (g := fun j => |φ j - 1|) fun j hj => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _)
    rw [(Finset.mem_filter.mp hj).2]; norm_num
  exact_mod_cast h1.trans h

theorem Adm.card_row_zero {M : Fin k → Fin k → ℝ} (h : Adm k M) (i : Fin k) :
    (univ.filter fun j => M i j = 0).card ≤ 3 := card_zero_le (h.row_dev i)

theorem Adm.card_col_zero {M : Fin k → Fin k → ℝ} (h : Adm k M) (j : Fin k) :
    (univ.filter fun i => M i j = 0).card ≤ 3 := card_zero_le (h.col_dev j)

/-- The colours at `w` forbidden by the edge `e` when the other sites are coloured by `x`. -/
noncomputable def bad (P : V × V → Fin k → Fin k → ℝ) (w : V) (x : V → Fin k) (e : V × V) :
    Finset (Fin k) :=
  univ.filter fun t => (e.1 = w ∧ P e t (x e.2) = 0) ∨ (e.2 = w ∧ P e (x e.1) t = 0)

theorem card_bad_le {P : V × V → Fin k → Fin k → ℝ} {e : V × V} (hP : Adm k (P e))
    (hne : e.1 ≠ e.2) (w : V) (x : V → Fin k) : (bad P w x e).card ≤ 3 := by
  by_cases h : e.1 = w
  · refine le_trans (Finset.card_le_card fun t ht => ?_) (hP.card_col_zero (x e.2))
    rcases (Finset.mem_filter.mp ht).2 with h' | h'
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'.2⟩
    · exact absurd (h.trans h'.1.symm) hne
  · refine le_trans (Finset.card_le_card fun t ht => ?_) (hP.card_row_zero (x e.1))
    rcases (Finset.mem_filter.mp ht).2 with h' | h'
    · exact absurd h'.1 h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'.2⟩

theorem pos_update {P : V × V → Fin k → Fin k → ℝ} {e : V × V} (hP : Adm k (P e))
    (hne : e.1 ≠ e.2) {w : V} {x : V → Fin k} {t : Fin k} (ht : t ∉ bad P w x e)
    (h : e.1 ≠ w → e.2 ≠ w → 0 < P e (x e.1) (x e.2)) :
    0 < P e (Function.update x w t e.1) (Function.update x w t e.2) := by
  have ht' : ¬ ((e.1 = w ∧ P e t (x e.2) = 0) ∨ (e.2 = w ∧ P e (x e.1) t = 0)) := fun h' =>
    ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
  push Not at ht'
  by_cases h1 : e.1 = w
  · have h2 : e.2 ≠ w := fun h' => hne (h1.trans h'.symm)
    rw [Function.update_of_ne h2, h1, Function.update_self]
    exact lt_of_le_of_ne (hP.nonneg _ _) (ht'.1 h1).symm
  · by_cases h2 : e.2 = w
    · rw [Function.update_of_ne h1, h2, Function.update_self]
      exact lt_of_le_of_ne (hP.nonneg _ _) (ht'.2 h2).symm
    · rw [Function.update_of_ne h1, Function.update_of_ne h2]
      exact h h1 h2

/-- The greedy step, for the edges inside a set of sites. -/
theorem exists_extension {F : Finset (V × V)} {P : V × V → Fin k → Fin k → ℝ}
    (hP : ∀ e ∈ F, Adm k (P e)) (hne : ∀ e ∈ F, e.1 ≠ e.2) (hk : 6 * F.card < k) (i : V)
    (c d : Fin k) (W : Finset V) :
    ∃ x y : V → Fin k, x i = c ∧ y i = d ∧ (∀ j, j ≠ i → x j = y j) ∧
      ∀ e ∈ F, e.1 ∈ insert i W → e.2 ∈ insert i W →
        0 < P e (x e.1) (x e.2) ∧ 0 < P e (y e.1) (y e.2) := by
  induction W using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => c, Function.update (fun _ => c) i d, rfl, Function.update_self _ _ _,
      fun j hj => by rw [Function.update_of_ne hj], fun e he h1 h2 => ?_⟩
    rw [insert_empty_eq, Finset.mem_singleton] at h1 h2
    exact absurd (h1.trans h2.symm) (hne e he)
  | insert w W hw ih =>
    obtain ⟨x, y, hx, hy, hxy, hpos⟩ := ih
    by_cases hwi : w = i
    · refine ⟨x, y, hx, hy, hxy, ?_⟩
      rw [hwi, Finset.insert_idem]; exact hpos
    have hcard : (F.biUnion fun e => bad P w x e ∪ bad P w y e).card
        < (univ : Finset (Fin k)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      refine lt_of_le_of_lt (Finset.card_biUnion_le_card_mul _ _ 6 fun e he => ?_)
        (by rw [mul_comm]; exact hk)
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add
        (card_bad_le (hP e he) (hne e he) w x) (card_bad_le (hP e he) (hne e he) w y))
    obtain ⟨t, -, ht⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have ht' : ∀ e ∈ F, t ∉ bad P w x e ∧ t ∉ bad P w y e := fun e he =>
      ⟨fun h => ht (Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_union_left _ h⟩),
        fun h => ht (Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_union_right _ h⟩)⟩
    refine ⟨Function.update x w t, Function.update y w t,
      by rw [Function.update_of_ne (Ne.symm hwi), hx],
      by rw [Function.update_of_ne (Ne.symm hwi), hy], fun j hj => ?_, fun e he h1 h2 => ?_⟩
    · by_cases hjw : j = w
      · rw [hjw, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hjw, Function.update_of_ne hjw, hxy j hj]
    · have hm : ∀ v, v ∈ insert i (insert w W) → v ≠ w → v ∈ insert i W := by
        intro v hv hvw
        rw [Finset.insert_comm] at hv
        exact (Finset.mem_insert.mp hv).resolve_left hvw
      exact ⟨pos_update (hP e he) (hne e he) (ht' e he).1 fun h3 h4 =>
          (hpos e he (hm _ h1 h3) (hm _ h2 h4)).1,
        pos_update (hP e he) (hne e he) (ht' e he).2 fun h3 h4 =>
          (hpos e he (hm _ h1 h3) (hm _ h2 h4)).2⟩

/-- **Common extensions** for the support of a product of few admissible matrices. -/
theorem commonExtension_edgeProd {F : Finset (V × V)} {P : V × V → Fin k → Fin k → ℝ}
    (hP : ∀ e ∈ F, Adm k (P e)) (hne : ∀ e ∈ F, e.1 ≠ e.2) (hk : 6 * F.card < k) :
    CommonExtension (edgeProd F P) := by
  intro i c d
  obtain ⟨x, y, hx, hy, hxy, h⟩ := exists_extension hP hne hk i c d univ
  have hu : ∀ v, v ∈ insert i (univ : Finset V) := fun v =>
    Finset.mem_insert_of_mem (Finset.mem_univ v)
  exact ⟨x, y, Finset.prod_pos fun e he => (h e he (hu _) (hu _)).1,
    Finset.prod_pos fun e he => (h e he (hu _) (hu _)).2, hx, hy, hxy⟩

end Outerplanar.Wecc.Dichotomy
