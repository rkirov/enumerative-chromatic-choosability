/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Top.Wide

/-!
# The pair weights at a wide vertex

The analogue of the estimates of `Site.lean` when the interaction is only bounded by `log h`. The weights are
taken at a scale `Λ` which is much larger than `h`. In the pair weight of the logarithm the differences marked
at `u` then get the small factor `8 * h / Λ` (`Wide.pw_log_le`), so that most of the weight deleted by averaging
out `u` is a gain.

## Provenance

`Outerplanar/Wecc/LogTopological.md`, §4 (Codex). Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k]
  {F : (V → Fin k) → ℝ} {S N : Finset V} {u i j : V} {M : V → Fin k → Fin k → ℝ} {q : ℕ} {h : ℝ}
  {s : Fin k → ℝ} {Λ : ℕ} [NeZero Λ]

/-- The single weights at `u`: the pair weight and the matrix. -/
noncomputable def sw (Λ : ℕ) (F : (V → Fin k) → ℝ) (N : Finset V) (u i : V) : ℝ :=
  pwu Λ u F i + if i ∈ N then (6 * Λ / k : ℝ) else 0

theorem sw_nonneg (i : V) : 0 ≤ sw Λ F N u i :=
  add_nonneg (pwu_nonneg i) (by split_ifs <;> positivity)

/-- The pair weights after averaging out `u`. -/
theorem pw_nxt_le (Λ : ℕ) (F : (V → Fin k) → ℝ) (M : V → Fin k → Fin k → ℝ) (N : Finset V) (u i j : V) :
    pw Λ (nxt u F M N) i j ≤ pw Λ F i j - pw₃ Λ u F i j
      + pw Λ (fun x => Real.log (site u (den (una F) u) (fac u F M N) x)) i j := by
  set l := fun x => Real.log (site u (den (una F) u) (fac u F M N) x) with hl
  set A := Real.log (𝔼 j, Real.exp (una F u j))
  have h1 : wt₂ (arr Λ ∅ (nxt u F M N)) i j
      ≤ wt₂ (arr Λ ∅ (eu u F)) i j + (0 + wt₂ (arr Λ ∅ l) i j) := by
    rw [← wt₂_arr_const (Λ := Λ) (R := ∅) (V := V) (k := k) A i j, ← wt₂_add, ← wt₂_add]
    exact wt₂_mono (fun T => (arr_add _ _ T).trans (add_le_add_right (arr_add _ _ T) _)) i j
  have h3 := pw_eu (Λ := Λ) (F := F) (u := u) i j
  have h2 := div_le_div_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) Λ)
  rw [zero_add, add_div] at h2
  unfold pw at h3 ⊢
  linarith

namespace Wide

variable (H : Wide u S F M N q h)
include H

theorem typ (hout : ∑ i, pwu Λ u F i + q * (4 / k + 6 * Λ / k : ℝ) ≤ 1 / 2) :
    wt₀ (arr Λ {u} (fac u F M N)) ≤ 2 * h ∧ (∀ i, wt₁ (arr Λ {u} (fac u F M N)) i ≤ 2 * h * sw Λ F N u i) ∧
      ∀ i j, i ≠ j → wt₂ (arr Λ {u} (fac u F M N)) i j
        ≤ 2 * h * (pw₃ Λ u F i j + sw Λ F N u i * sw Λ F N u j) := by
  have hR : ({u} : Finset V).card ≤ 1 := by simp
  have h0 : wt₀ (arr Λ {u} (inter u F)) ≤ Real.log h + ∑ i, pwu Λ u F i :=
    (wt₀_le_sum (arr_nonneg _ _)).trans
      (add_le_add (arr_empty_le H.sup) (sum_le_sum fun i _ => wt₁_inter i))
  have h1 : Typ Λ {u} (fun x => Real.exp (inter u F x)) (Real.log h + ∑ i, pwu Λ u F i) (pwu Λ u F)
      (pw₃ Λ u F) := Typ.exp hR h0 wt₁_inter fun i j _ => wt₂_inter i j
  have h2 : Typ Λ {u} (fun x : V → Fin k => ∏ j ∈ N, M j (x u) (x j))
      (∑ _j ∈ N, (4 / k + 6 * Λ / k : ℝ)) (fun i => if i ∈ N then (6 * Λ / k : ℝ) else 0) fun _ _ => 0 := by
    have h := Typ.prod (Λ := Λ) (R := {u}) (by simp) N fun j hj =>
      Typ.mat_scale (V := V) (H.adm j hj) (u := u) (j := j) fun e => H.notMem (e ▸ hj)
    have hA : (fun i => ∑ j ∈ N, if i = j then (6 * Λ / k : ℝ) else 0)
        = fun i => if i ∈ N then (6 * Λ / k : ℝ) else 0 := by
      funext i; rw [sum_ite_eq]
    simpa only [sum_const_zero, hA] using h
  have h3 := h1.mul hR h2
  simp only [add_zero] at h3
  have he : Real.exp (Real.log h + ∑ i, pwu Λ u F i + ∑ _j ∈ N, (4 / k + 6 * Λ / k : ℝ)) ≤ 2 * h := by
    have hN : (N.card : ℝ) ≤ q := by exact_mod_cast H.card
    have e1 : (N.card : ℝ) * (4 / k + 6 * Λ / k) ≤ q * (4 / k + 6 * Λ / k) :=
      mul_le_mul_of_nonneg_right hN (by positivity)
    rw [sum_const, nsmul_eq_mul, add_assoc, Real.exp_add, Real.exp_log H.pos, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ H.pos.le
    refine (Real.exp_le_exp.mpr (show _ ≤ (1 / 2 : ℝ) by linarith)).trans ?_
    have h := Real.abs_exp_sub_one_sub_id_le (x := 1 / 2) (by norm_num [abs_of_pos])
    have := (abs_le.mp h).2
    norm_num at this ⊢
    linarith
  exact ⟨h3.h0.trans he, fun i => (h3.h1 i).trans (mul_le_mul_of_nonneg_right he (sw_nonneg i)),
    fun i j hij => (h3.h2 i j hij).trans (mul_le_mul_of_nonneg_right he
      (add_nonneg (pw₃_nonneg _ _ _ _) (mul_nonneg (sw_nonneg i) (sw_nonneg j))))⟩

/-- **The pair weights of the logarithm.** -/
theorem pw_log_le (hs0 : ∀ i, 0 ≤ s i) (hs2 : ∀ i, s i ≤ 2)
    (hI : ∀ x, |site u s (fac u F M N) x - 1| ≤ 1 / 32)
    (hout : 4 * h * (∑ i, pwu Λ u F i + q * (4 / k + 6 * Λ / k : ℝ)) ≤ 7 / 32) (hij : i ≠ j) :
    pw Λ (fun x => Real.log (site u s (fac u F M N) x)) i j
      ≤ (8 * h * pw₃ Λ u F i j + 264 * h ^ 2 * (sw Λ F N u i * sw Λ F N u j)) / Λ := by
  have hh := H.one_le
  have hP : 0 ≤ ∑ i, pwu Λ u F i := sum_nonneg fun i _ => pwu_nonneg i
  have hq : 0 ≤ q * (4 / k + 6 * Λ / k : ℝ) := by positivity
  have hout' : ∑ i, pwu Λ u F i + q * (4 / k + 6 * Λ / k : ℝ) ≤ 1 / 2 := by nlinarith
  obtain ⟨-, t1, t2⟩ := H.typ hout'
  set J := fac u F M N
  set ω := arr Λ ∅ fun x => site u s J x + -1 with hω
  have hω0 : ∀ B, 0 ≤ ω B := arr_nonneg ∅ _
  have harr : ∀ B, B ≠ ∅ → ω B ≤ 2 * arr Λ {u} J B := fun B hB => by
    refine (arr_add _ _ B).trans ?_
    rw [arr_const _ hB, add_zero]
    exact arr_site hs0 hs2 _ B
  have w1 : ∀ i, wt₁ ω i ≤ 4 * (h * sw Λ F N u i) := fun i => by
    have h1 : wt₁ ω i ≤ wt₁ (fun B => 2 * arr Λ {u} J B) i := by
      refine sum_le_sum fun B _ => ?_
      rcases eq_or_ne B ∅ with rfl | hB
      · simp [memb]
      · exact mul_le_mul_of_nonneg_right (harr B hB) (memb_nonneg _ _)
    rw [wt₁_mul] at h1
    linarith [t1 i]
  have w2 : wt₂ ω i j ≤ 4 * (h * pw₃ Λ u F i j + (h * sw Λ F N u i) * (h * sw Λ F N u j)) := by
    have h1 : wt₂ ω i j ≤ wt₂ (fun B => 2 * arr Λ {u} J B) i j := by
      refine sum_le_sum fun B _ => ?_
      rcases eq_or_ne B ∅ with rfl | hB
      · simp [memb]
      · exact mul_le_mul_of_nonneg_right (harr B hB) (mul_nonneg (memb_nonneg _ _) (memb_nonneg _ _))
    rw [wt₂_mul] at h1
    have h2 := t2 i j hij
    have h3 : h * (sw Λ F N u i * sw Λ F N u j) ≤ h * (h * (sw Λ F N u i * sw Λ F N u j)) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (mul_nonneg (sw_nonneg i) (sw_nonneg j)) hh)
        (by linarith)
    linarith
  have w0 : wt₀ ω ≤ 1 / 4 := by
    refine (wt₀_le_sum hω0).trans ?_
    have h1 : ω ∅ ≤ 1 / 32 := arr_empty_le fun x => by rw [← sub_eq_add_neg]; exact hI x
    have h2 := sum_le_sum fun i (_ : i ∈ (univ : Finset V)) => w1 i
    have h3 : ∑ i, (if i ∈ N then (6 * Λ / k : ℝ) else 0) ≤ q * (4 / k + 6 * Λ / k : ℝ) := by
      rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
      refine mul_le_mul (by exact_mod_cast H.card) ?_ (by positivity) (Nat.cast_nonneg q)
      have : (0 : ℝ) ≤ 4 / k := by positivity
      linarith
    rw [← mul_sum, ← mul_sum] at h2
    unfold sw at h2
    rw [sum_add_distrib] at h2
    have h4 := mul_le_mul_of_nonneg_left (add_le_add_right h3 (∑ i, pwu Λ u F i)) (show 0 ≤ 4 * h by linarith)
    linarith
  have h1 := (wt₂_arr_log w0 i j).trans (Quadratic.log_pair hω0 w0 i j (w1 i) (w1 j) w2)
  have e1 : (fun x => Real.log (1 + (site u s J x + -1))) = fun x => Real.log (site u s J x) := by
    funext x; congr 1; ring
  rw [e1] at h1
  refine div_le_div_of_nonneg_right (h1.trans (le_of_eq (by ring))) (Nat.cast_nonneg Λ)

end Wide

end Outerplanar.Wecc.Dichotomy
