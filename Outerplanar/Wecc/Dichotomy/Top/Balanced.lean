/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Outerplanar.Wecc.Dichotomy.Gibbs

/-!
# Balanced fields for positive matrices

`exists_balanced_of_pos`: if all matrices are strictly positive, the partition average attains its
minimum over the centred fields, and the minimiser is balanced.

## Provenance

Standard (convex minimisation, as in matrix scaling). Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k]
  {E : Finset (V × V)} {P : V × V → Fin k → Fin k → ℝ}

theorem continuous_Zf (E : Finset (V × V)) (P : V × V → Fin k → Fin k → ℝ) :
    Continuous (Zf E P) := by
  unfold Zf gibbs field
  simp only [Fintype.expect_eq_sum_div_card]
  fun_prop

/-- For centred fields the partition average controls the size of the fields. -/
theorem exists_coercive (hP0 : ∀ e ∈ E, ∀ i j, 0 < P e i j) (K : ℝ) :
    ∃ B : ℝ, ∀ a : V → Fin k → ℝ, (∀ v, ∑ i, a v i = 0) → Zf E P a ≤ K → ∀ v i, |a v i| ≤ B := by
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  obtain ⟨x₀, hx₀⟩ := Finite.exists_min fun x : V → Fin k => edgeProd E P x
  set η := edgeProd E P x₀
  have hη : 0 < η := prod_pos fun e he => hP0 e he _ _
  set n : ℝ := (Fintype.card (V → Fin k) : ℝ) with hn
  have hn0 : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨k * (K * n / η), fun a ha hZ v i => ?_⟩
  choose m hm using fun v => Finite.exists_max (a v)
  have hm0 : ∀ v, 0 ≤ a v (m v) := fun v => by
    by_contra h
    push Not at h
    have : ∑ i, a v i < 0 := sum_neg (fun i _ => (hm v i).trans_lt h) univ_nonempty
    linarith [ha v]
  have h1 : Real.exp (a v (m v)) * η ≤ K * n := by
    have h2 : gibbs E P a m ≤ ∑ x, gibbs E P a x :=
      single_le_sum (f := gibbs E P a) (fun x _ => mul_nonneg (Real.exp_pos _).le
        (prod_nonneg fun e he => (hP0 e he _ _).le)) (mem_univ m)
    have h3 : ∑ x, gibbs E P a x = Zf E P a * n := by
      rw [Zf, Fintype.expect_eq_sum_div_card, div_mul_cancel₀ _ hn0.ne']
    have h4 : a v (m v) ≤ field a m :=
      single_le_sum (f := fun v => a v (m v)) (fun v _ => hm0 v) (mem_univ v)
    calc Real.exp (a v (m v)) * η ≤ Real.exp (field a m) * edgeProd E P m :=
          mul_le_mul (Real.exp_le_exp.mpr h4) (hx₀ m) hη.le (Real.exp_pos _).le
      _ ≤ Zf E P a * n := h3 ▸ h2
      _ ≤ K * n := mul_le_mul_of_nonneg_right hZ hn0.le
  have h5 : a v (m v) ≤ K * n / η := by
    rw [le_div_iff₀ hη]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hη.le) h1
    linarith [Real.add_one_le_exp (a v (m v))]
  have h6 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have h7 : a v (m v) ≤ k * a v (m v) := by nlinarith [hm0 v]
  have h8 : (k : ℝ) * a v (m v) ≤ k * (K * n / η) := mul_le_mul_of_nonneg_left h5 hk.le
  rw [abs_le]
  constructor
  · have h9 : ∑ j ∈ univ.erase i, a v j ≤ (univ.erase i).card • a v (m v) :=
      sum_le_card_nsmul _ _ _ fun j _ => hm v j
    have h10 := add_sum_erase univ (a v) (mem_univ i)
    rw [ha v] at h10
    have h11 : ((univ.erase i : Finset (Fin k)).card : ℝ) ≤ k := by
      exact_mod_cast (card_erase_le.trans (le_of_eq (by simp)))
    rw [nsmul_eq_mul] at h9
    have := mul_le_mul_of_nonneg_right h11 (hm0 v)
    linarith
  · linarith [hm v i]

/-- **Balanced fields exist for positive matrices.** -/
theorem exists_balanced_of_pos (hP0 : ∀ e ∈ E, ∀ i j, 0 < P e i j) : ∃ a, Balanced E P a := by
  classical
  have hg0 : ∀ a x, 0 < gibbs E P a x := fun a x =>
    mul_pos (Real.exp_pos _) (prod_pos fun e he => hP0 e he _ _)
  obtain ⟨B, hB⟩ := exists_coercive hP0 (Zf E P 0)
  let C : Set (V → Fin k → ℝ) := Set.Icc (fun _ _ => -B) (fun _ _ => B) ∩
    {a | ∀ v, ∑ i, a v i = 0}
  have hC : IsCompact C := by
    refine isCompact_Icc.inter_right ?_
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_eq (by fun_prop) continuous_const
  have h0 : (0 : V → Fin k → ℝ) ∈ C := by
    have := hB 0 (by simp) le_rfl
    refine ⟨⟨fun v i => ?_, fun v i => ?_⟩, by simp⟩
    · have := (abs_nonneg _).trans (this v i)
      simp only [Pi.zero_apply]; linarith
    · exact (abs_nonneg _).trans (this v i)
  obtain ⟨a, haC, hmin⟩ := hC.exists_isMinOn ⟨0, h0⟩ (continuous_Zf E P).continuousOn
  have hglob : ∀ b : V → Fin k → ℝ, (∀ v, ∑ i, b v i = 0) → Zf E P a ≤ Zf E P b := by
    intro b hb
    rcases le_total (Zf E P b) (Zf E P 0) with h | h
    · have := hB b hb h
      exact hmin ⟨⟨fun v i => (abs_le.mp (this v i)).1, fun v i => (abs_le.mp (this v i)).2⟩, hb⟩
    · exact (hmin h0).trans h
  have hpos : 0 < Zf E P a := expect_pos (fun x _ => hg0 a x) univ_nonempty
  -- the first-order condition
  have hcrit : ∀ v (δ : Fin k → ℝ), ∑ i, δ i = 0 → 𝔼 x, gibbs E P a x * δ (x v) = 0 := by
    intro v δ hδ
    let f : ℝ → ℝ := fun s => 𝔼 x, gibbs E P a x * Real.exp (s * δ (x v))
    have hf : ∀ s, f s = Zf E P (fun w i => a w i + if w = v then s * δ i else 0) := by
      intro s
      refine expect_congr rfl fun x _ => ?_
      have : field (fun w i => a w i + if w = v then s * δ i else 0) x = field a x + s * δ (x v) := by
        simp [field, sum_add_distrib]
      rw [gibbs, gibbs, this, Real.exp_add]; ring
    have hloc : IsLocalMin f 0 := by
      refine Filter.Eventually.of_forall fun s => ?_
      have h1 : f 0 = Zf E P a := expect_congr rfl fun x _ => by simp
      rw [h1, hf]
      refine hglob _ fun w => ?_
      rw [sum_add_distrib, haC.2 w, zero_add]
      split_ifs
      · rw [← mul_sum, hδ, mul_zero]
      · simp
    have hd : HasDerivAt f (𝔼 x, gibbs E P a x * δ (x v)) 0 := by
      simp only [f, Fintype.expect_eq_sum_div_card]
      refine HasDerivAt.div_const (HasDerivAt.fun_sum fun x _ => HasDerivAt.const_mul _ ?_) _
      have := ((hasDerivAt_id (0 : ℝ)).mul_const (δ (x v))).exp
      simpa using this
    exact hloc.hasDerivAt_eq_zero hd
  refine ⟨a, haC.2, hpos, fun v u => ?_⟩
  have h1 := hcrit v (fun i => u i - 𝔼 j, u j) (by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Fintype.expect_eq_sum_div_card, Fintype.card_fin,
      mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne k), sub_self])
  simp only [mul_sub] at h1
  rw [expect_sub_distrib, ← expect_mul, sub_eq_zero] at h1
  exact h1

end Outerplanar.Wecc.Dichotomy
