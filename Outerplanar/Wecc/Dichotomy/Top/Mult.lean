/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib.Analysis.Calculus.DSlope
import Outerplanar.Wecc.Dichotomy.Top.Expo

/-!
# Difference quotients of the exponential and the logarithm

For two functions `H`, `H'` with moment bounds of type `Typ` the quotient
`(exp H' - exp H) / (H' - H)` has the same bounds (`Typ.dslope_exp`), and likewise for the logarithm
(`Typ.dslope_log`). `Typ.telescope` writes a difference of two products as a sum of single differences with
such multipliers.

## Provenance

Part of the proof in `Outerplanar/Wecc/LinearThreshold.md`. By Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset Filter Topology
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k]
  {R : Finset V} {f g : (V → Fin k) → ℝ} {a a' : ℝ} {A A' : V → ℝ} {L L' : V → V → ℝ}

theorem arr_sum {ι : Type} (s : Finset ι) (F : ι → (V → Fin k) → ℝ) (B : Finset V) :
    arr 8 R (fun x => ∑ i ∈ s, F i x) B ≤ ∑ i ∈ s, arr 8 R (F i) B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    rcases eq_or_ne B ∅ with rfl | hB
    · exact arr_empty_le fun _ => by simp
    · exact (arr_const 0 hB).le
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (arr_add _ _ B).trans (add_le_add_right ih _)

theorem arr_single_le (u : V) (f : (V → Fin k) → ℝ) (B : Finset V) :
    arr 8 {u} f B ≤ arr 8 ∅ f B := by
  by_cases hB : Disjoint B {u}
  swap
  · rw [arr_of_not_disjoint hB]; exact arr_nonneg _ _ _
  rw [arr_of_disjoint hB, arr_empty_left]
  refine mul_le_mul_of_nonneg_left (nm_mono_of fun w => mx_le fun x y hx hy => ?_) (by positivity)
  exact abs_dif_le_mx (fun v hv => hx v (mem_union_left _ (by simpa using hv))) hy

namespace Typ

theorem nonneg_A (H : Typ 8 R f a A L) (i : V) : 0 ≤ A i :=
  nonneg_of_mul_nonneg_right ((wt₁_nonneg (arr_nonneg R f) i).trans (H.h1 i)) (Real.exp_pos a)

theorem mono (H : Typ 8 R f a A L) (ha : a ≤ a') (hA : ∀ i, A i ≤ A' i)
    (hL : ∀ i j, i ≠ j → L i j ≤ L' i j) : Typ 8 R f a' A' L' := by
  have he := Real.exp_le_exp.mpr ha
  refine ⟨H.h0.trans he, fun i => (H.h1 i).trans ?_, fun i j hij => (H.h2 i j hij).trans ?_⟩
  · exact mul_le_mul he (hA i) (H.nonneg_A i) (Real.exp_pos _).le
  · have h1 := nonneg_of_mul_nonneg_right ((wt₂_nonneg (arr_nonneg (Λ := 8) R f) i j).trans (H.h2 i j hij))
      (Real.exp_pos a)
    have h2 := mul_le_mul (hA i) (hA j) (H.nonneg_A j) ((H.nonneg_A i).trans (hA i))
    exact mul_le_mul he (by linarith [hL i j hij]) h1 (Real.exp_pos _).le

/-- Averages of functions with the same bounds. -/
theorem expect {ι : Type} [Fintype ι] [Nonempty ι] {F : ι → (V → Fin k) → ℝ}
    (H : ∀ i, Typ 8 R (F i) a A L) : Typ 8 R (fun x => 𝔼 i, F i x) a A L := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hb : ∀ B, arr 8 R (fun x => 𝔼 i, F i x) B ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i, arr 8 R (F i) B := by
    intro B
    have e : (fun x => 𝔼 i, F i x) = fun x => (Fintype.card ι : ℝ)⁻¹ * ∑ i, F i x := by
      funext x; rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
    rw [e]
    refine (arr_const_mul _ _ B).trans ?_
    rw [abs_of_pos (inv_pos.mpr hn)]
    exact mul_le_mul_of_nonneg_left (arr_sum univ F B) (inv_pos.mpr hn).le
  have key : ∀ (φ : Finset V → ℝ) (c : ℝ), (∀ B, 0 ≤ φ B) → (∀ i, ∑ B, arr 8 R (F i) B * φ B ≤ c) →
      ∑ B, arr 8 R (fun x => 𝔼 i, F i x) B * φ B ≤ c := by
    intro φ c hφ h
    calc _ ≤ ∑ B, (Fintype.card ι : ℝ)⁻¹ * (∑ i, arr 8 R (F i) B) * φ B :=
          sum_le_sum fun B _ => mul_le_mul_of_nonneg_right (hb B) (hφ B)
      _ = (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∑ B, arr 8 R (F i) B * φ B := by
          rw [sum_comm, mul_sum]
          refine sum_congr rfl fun B _ => ?_
          rw [mul_assoc, sum_mul]
      _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, c :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h i) (inv_pos.mpr hn).le
      _ = c := by rw [sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hn.ne']
  refine ⟨?_, fun i => key _ _ (memb_nonneg i) fun j => (H j).h1 i, fun i j hij =>
    key _ _ (fun B => mul_nonneg (memb_nonneg _ _) (memb_nonneg _ _)) fun l => (H l).h2 i j hij⟩
  have := key (fun _ => 1) (Real.exp a) (fun _ => zero_le_one) fun i => by
    simp only [mul_one]; exact (H i).h0
  simp only [mul_one] at this
  exact this

/-- The factors of the approximation of the exponential. -/
theorem one_add_div {H : (V → Fin k) → ℝ} (h0 : wt₀ (arr 8 R H) ≤ a)
    (h1 : ∀ i, wt₁ (arr 8 R H) i ≤ A i) (h2 : ∀ i j, i ≠ j → wt₂ (arr 8 R H) i j ≤ L i j)
    {n : ℕ} (hn : 0 < n) : Typ 8 R (fun x => 1 + H x / n) ((n : ℝ)⁻¹ * a) (fun i => (n : ℝ)⁻¹ * A i)
      fun i j => (n : ℝ)⁻¹ * L i j := by
  have ha : 0 ≤ a := (wt₀_nonneg (arr_nonneg (Λ := 8) R H)).trans h0
  have hA : ∀ i, 0 ≤ A i := fun i => (wt₁_nonneg (arr_nonneg (Λ := 8) R H) i).trans (h1 i)
  have hL : ∀ i j, i ≠ j → 0 ≤ L i j := fun i j hij =>
    (wt₂_nonneg (arr_nonneg R H) i j).trans (h2 i j hij)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hi : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  have hb : ∀ B, arr 8 R (fun x => 1 + H x / n) B
      ≤ arr 8 R (fun _ : V → Fin k => (1 : ℝ)) B + (n : ℝ)⁻¹ * arr 8 R H B := fun B => by
    refine (arr_add _ _ B).trans (add_le_add_right ?_ _)
    have := arr_const_mul (Λ := 8) (R := R) (n : ℝ)⁻¹ H B
    rw [abs_of_nonneg hi] at this
    simpa only [div_eq_inv_mul] using this
  have he : 1 ≤ Real.exp ((n : ℝ)⁻¹ * a) := Real.one_le_exp (by positivity)
  refine ⟨?_, fun i => ?_, fun i j hij => ?_⟩
  · refine (wt₀_mono hb).trans ?_
    rw [wt₀_add, wt₀_mul]
    have := mul_le_mul_of_nonneg_left h0 hi
    have := wt₀_arr_const (Λ := 8) (R := R) (V := V) (k := k) zero_le_one
    have := Real.add_one_le_exp ((n : ℝ)⁻¹ * a)
    linarith
  · refine (wt₁_mono hb i).trans ?_
    rw [wt₁_add, wt₁_mul, wt₁_arr_const, zero_add]
    exact (mul_le_mul_of_nonneg_left (h1 i) hi).trans
      (le_mul_of_one_le_left (mul_nonneg hi (hA i)) he)
  · refine (wt₂_mono hb i j).trans ?_
    rw [wt₂_add, wt₂_mul, wt₂_arr_const, zero_add]
    have e1 := mul_nonneg (mul_nonneg hi (hA i)) (mul_nonneg hi (hA j))
    have e2 := mul_nonneg hi (hL i j hij)
    exact (mul_le_mul_of_nonneg_left (h2 i j hij) hi).trans
      ((le_add_of_nonneg_right e1).trans (le_mul_of_one_le_left (add_nonneg e2 e1) he))

theorem tendsto_pow_pred (c : ℝ) :
    Tendsto (fun n : ℕ => (1 + c / (n + 1 : ℕ)) ^ n) atTop (𝓝 (Real.exp c)) := by
  have h1 := (Real.tendsto_one_add_div_pow_exp c).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n : ℕ => 1 + c / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat c).comp (tendsto_add_atTop_nat 1)
    simpa using this.const_add 1
  have h3 := h1.div h2 one_ne_zero
  rw [div_one] at h3
  refine h3.congr' ?_
  filter_upwards [h2.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn
  simp only [Function.comp_apply, Pi.div_apply]
  rw [pow_succ, mul_div_assoc, div_self hn.ne', mul_one]

/-- **The difference quotient of the exponential.** -/
theorem dslope_exp (hR : R.card ≤ 1) {H H' : (V → Fin k) → ℝ} (h0 : wt₀ (arr 8 R H) ≤ a)
    (h0' : wt₀ (arr 8 R H') ≤ a) (h1 : ∀ i, wt₁ (arr 8 R H) i ≤ A i) (h1' : ∀ i, wt₁ (arr 8 R H') i ≤ A i)
    (h2 : ∀ i j, i ≠ j → wt₂ (arr 8 R H) i j ≤ L i j)
    (h2' : ∀ i j, i ≠ j → wt₂ (arr 8 R H') i j ≤ L i j) :
    Typ 8 R (fun x => dslope Real.exp (H x) (H' x)) a A L := by
  have ha : 0 ≤ a := (wt₀_nonneg (arr_nonneg (Λ := 8) R H)).trans h0
  have hA : ∀ i, 0 ≤ A i := fun i => (wt₁_nonneg (arr_nonneg (Λ := 8) R H) i).trans (h1 i)
  have hL : ∀ i j, i ≠ j → 0 ≤ L i j := fun i j hij =>
    (wt₂_nonneg (arr_nonneg R H) i j).trans (h2 i j hij)
  refine lim (F := fun n x => 𝔼 l : Fin (n + 1),
    (1 + H' x / (n + 1 : ℕ)) ^ (l : ℕ) * (1 + H x / (n + 1 : ℕ)) ^ (n - l)) (Eventually.of_forall
      fun n => ?_) fun x => ?_
  · refine expect fun l => ?_
    have e1 := (one_add_div h0' h1' h2' n.succ_pos).pow hR (l : ℕ)
    have e2 := (one_add_div h0 h1 h2 n.succ_pos).pow hR (n - l)
    have hc : ∀ c : ℝ, 0 ≤ c →
        (l : ℕ) * (((n + 1 : ℕ) : ℝ)⁻¹ * c) + ((n - l : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ)⁻¹ * c) ≤ c := by
      intro c hc
      have h3 : ((l : ℕ) : ℝ) + ((n - l : ℕ) : ℝ) = n := by
        rw [← Nat.cast_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp l.2)]
      have h4 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      rw [← add_mul, h3, ← mul_assoc]
      refine mul_le_of_le_one_left hc ?_
      rw [← div_eq_mul_inv, div_le_one h4]; push_cast; linarith
    exact (e1.mul hR e2).mono (hc a ha) (fun i => hc _ (hA i)) fun i j hij => hc _ (hL i j hij)
  · have e : ∀ n : ℕ, 𝔼 l : Fin (n + 1),
        (1 + H' x / (n + 1 : ℕ)) ^ (l : ℕ) * (1 + H x / (n + 1 : ℕ)) ^ (n - l)
        = (∑ l ∈ range (n + 1), (1 + H' x / (n + 1 : ℕ)) ^ l * (1 + H x / (n + 1 : ℕ)) ^ (n - l))
          / (n + 1 : ℕ) := fun n => by
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin,
        Fin.sum_univ_eq_sum_range (fun l =>
          (1 + H' x / (n + 1 : ℕ)) ^ l * (1 + H x / (n + 1 : ℕ)) ^ (n - l)) (n + 1)]
    simp only [e]
    by_cases h : H' x = H x
    · rw [h, dslope_same, Real.deriv_exp]
      refine (tendsto_pow_pred (H x)).congr fun n => ?_
      have : ∀ l ∈ range (n + 1), (1 + H x / (n + 1 : ℕ)) ^ l * (1 + H x / (n + 1 : ℕ)) ^ (n - l)
          = (1 + H x / (n + 1 : ℕ)) ^ n := fun l hl => by
        rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (mem_range.mp hl))]
      rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul, mul_div_cancel_left₀]
      positivity
    · rw [dslope_of_ne _ h, slope_def_field]
      have h3 : Tendsto (fun n : ℕ => ((1 + H' x / (n + 1 : ℕ)) ^ (n + 1)
          - (1 + H x / (n + 1 : ℕ)) ^ (n + 1)) / (H' x - H x)) atTop
          (𝓝 ((Real.exp (H' x) - Real.exp (H x)) / (H' x - H x))) :=
        (((Real.tendsto_one_add_div_pow_exp (H' x)).comp (tendsto_add_atTop_nat 1)).sub
          ((Real.tendsto_one_add_div_pow_exp (H x)).comp (tendsto_add_atTop_nat 1))).div_const _
      refine h3.congr fun n => ?_
      have h4 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have h5 := (Commute.all (1 + H' x / (n + 1 : ℕ)) (1 + H x / (n + 1 : ℕ))).geom_sum₂_mul (n + 1)
      simp only [Nat.add_sub_cancel] at h5
      rw [← h5, div_eq_div_iff (sub_ne_zero.mpr h) h4.ne']
      field_simp
      ring

/-! ### The logarithm -/

theorem two_mul_le_two_pow (n : ℕ) : 2 * n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n with _ | n
    · simp
    · have : 2 ≤ 2 ^ (n + 1) := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ]; omega

theorem eight_mul_sq_le (n : ℕ) : 8 * n ^ 2 ≤ 9 * 2 ^ n := by
  rcases Nat.lt_or_ge n 3 with h | h
  · interval_cases n <;> norm_num
  · induction n, h using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => rw [pow_succ 2 n]; nlinarith

/-- **The difference quotient of the logarithm.** -/
theorem dslope_log {h h' : (V → Fin k) → ℝ} {κ : V → ℝ} (h0 : wt₀ (arr 8 ∅ h) ≤ 1 / 4)
    (h0' : wt₀ (arr 8 ∅ h') ≤ 1 / 4) (h1 : ∀ i, wt₁ (arr 8 ∅ h) i ≤ 4 * κ i)
    (h1' : ∀ i, wt₁ (arr 8 ∅ h') i ≤ 4 * κ i)
    (h2 : ∀ i j, i ≠ j → wt₂ (arr 8 ∅ h) i j ≤ 4 * (L i j + κ i * κ j))
    (h2' : ∀ i j, i ≠ j → wt₂ (arr 8 ∅ h') i j ≤ 4 * (L i j + κ i * κ j))
    (hL : ∀ i j, i ≠ j → 0 ≤ L i j) :
    Typ 8 ∅ (fun x => dslope Real.log (1 + h x) (1 + h' x)) (1 / 3) (fun i => 24 * κ i)
      fun i j => 16 * L i j := by
  have hκ : ∀ i, 0 ≤ κ i := fun i => by linarith [h1 i, wt₁_nonneg (arr_nonneg (Λ := 8) ∅ h) i]
  have hR : (∅ : Finset V).card ≤ 1 := by simp
  have e4 : Real.exp (-Real.log 4) = 1 / 4 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have t : ∀ {h : (V → Fin k) → ℝ}, wt₀ (arr 8 ∅ h) ≤ 1 / 4 → (∀ i, wt₁ (arr 8 ∅ h) i ≤ 4 * κ i) →
      (∀ i j, i ≠ j → wt₂ (arr 8 ∅ h) i j ≤ 4 * (L i j + κ i * κ j)) →
      Typ 8 ∅ h (-Real.log 4) (fun i => 16 * κ i) fun i j => 16 * L i j := by
    intro h h0 h1 h2
    refine ⟨by rw [e4]; exact h0, fun i => ?_, fun i j hij => ?_⟩ <;> rw [e4]
    · linarith [h1 i]
    · linarith [h2 i j hij, mul_nonneg (hκ i) (hκ j)]
  have hx : ∀ {h : (V → Fin k) → ℝ}, wt₀ (arr 8 ∅ h) ≤ 1 / 4 → ∀ x, |h x| ≤ 1 / 4 := fun {h} h4 x => by
    refine (abs_le_nm x).trans (le_trans ?_ h4)
    refine le_trans (le_of_eq ?_) (single_le_sum (fun T _ => arr_nonneg (Λ := 8) ∅ h T) (mem_univ ∅))
    rw [arr_empty_left, card_empty, pow_zero, one_mul]
  -- the terms of the double series
  let q : ℕ → (V → Fin k) → ℝ := fun n x => 𝔼 l : Fin (n + 1), h' x ^ (l : ℕ) * h x ^ (n - l)
  have hq : ∀ n, Typ 8 ∅ (q n) (n * -Real.log 4) (fun i => n * (16 * κ i)) fun i j => n * (16 * L i j) := by
    intro n
    refine expect fun l => ?_
    have hn : ((l : ℕ) : ℝ) + ((n - l : ℕ) : ℝ) = n := by
      rw [← Nat.cast_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp l.2)]
    have := ((t h0' h1' h2').pow hR (l : ℕ)).mul hR ((t h0 h1 h2).pow hR (n - l))
    simp only [← add_mul, hn] at this
    exact this
  have hexp : ∀ n : ℕ, Real.exp (n * -Real.log 4) = (1 / 4) ^ n := fun n => by
    rw [Real.exp_nat_mul, e4]
  let s : ℕ → ℝ := fun n => (-1) ^ n
  let F : ℕ → (V → Fin k) → ℝ := fun m x => ∑ n ∈ range m, s n * q n x
  have hF : ∀ m B, arr 8 ∅ (F m) B ≤ ∑ n ∈ range m, arr 8 ∅ (q n) B := fun m B => by
    refine (arr_sum _ _ B).trans (sum_le_sum fun n _ => (arr_const_mul _ _ B).trans (le_of_eq ?_))
    simp [s]
  have key : ∀ m (φ : Finset V → ℝ), (∀ B, 0 ≤ φ B) →
      ∑ B, arr 8 ∅ (F m) B * φ B ≤ ∑ n ∈ range m, ∑ B, arr 8 ∅ (q n) B * φ B := by
    intro m φ hφ
    rw [sum_comm]
    refine sum_le_sum fun B _ => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hF m B) (hφ B)
  have g2 : ∀ m, ∑ n ∈ range m, ((1 : ℝ) / 2) ^ n ≤ 2 := fun m => sum_geometric_two_le m
  have c1 : ∀ n : ℕ, (1 / 4 : ℝ) ^ n * n ≤ 1 / 2 * (1 / 2) ^ n := fun n => by
    have h3 : (2 * n : ℝ) ≤ 2 ^ n := by exact_mod_cast two_mul_le_two_pow n
    have h4 : (1 / 4 : ℝ) ^ n = (1 / 2) ^ n * (1 / 2) ^ n := by rw [← mul_pow]; norm_num
    have h5 : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
    have h6 : (0 : ℝ) ≤ (1 / 2) ^ n * (1 / 2) ^ n := by positivity
    rw [h4]
    have h7 : (1 / 2 : ℝ) ^ n * (1 / 2) ^ n * 2 ^ n = (1 / 2) ^ n := by rw [mul_assoc, h5, mul_one]
    linarith [mul_le_mul_of_nonneg_left h3 h6]
  have c2 : ∀ n : ℕ, (1 / 4 : ℝ) ^ n * n ^ 2 ≤ 9 / 8 * (1 / 2) ^ n := fun n => by
    have h3 : (8 * n ^ 2 : ℝ) ≤ 9 * 2 ^ n := by exact_mod_cast eight_mul_sq_le n
    have h4 : (1 / 4 : ℝ) ^ n = (1 / 2) ^ n * (1 / 2) ^ n := by rw [← mul_pow]; norm_num
    have h5 : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
    have h6 : (0 : ℝ) ≤ (1 / 2) ^ n * (1 / 2) ^ n := by positivity
    rw [h4]
    have h7 : (1 / 2 : ℝ) ^ n * (1 / 2) ^ n * 2 ^ n = (1 / 2) ^ n := by rw [mul_assoc, h5, mul_one]
    linarith [mul_le_mul_of_nonneg_left h3 h6]
  have he : (4 / 3 : ℝ) ≤ Real.exp (1 / 3) := by linarith [Real.add_one_le_exp (1 / 3 : ℝ)]
  refine lim (F := F) (Eventually.of_forall fun m => ⟨?_, fun i => ?_, fun i j hij => ?_⟩) fun x => ?_
  · have h3 := key m (fun _ => 1) fun _ => zero_le_one
    simp only [mul_one] at h3
    refine h3.trans (le_trans ?_ he)
    have h4 : ∀ m, ∑ n ∈ range m, ((1 : ℝ) / 4) ^ n ≤ 4 / 3 * (1 - (1 / 4) ^ m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [sum_range_succ, pow_succ]; linarith
    refine (sum_le_sum fun n _ => (hq n).h0.trans (hexp n).le).trans ((h4 m).trans ?_)
    linarith [show (0 : ℝ) ≤ (1 / 4) ^ m by positivity]
  · refine (key m _ (memb_nonneg i)).trans ?_
    have h5 : ∀ n ∈ range m, ∑ B, arr 8 ∅ (q n) B * memb i B ≤ 8 * κ i * (1 / 2) ^ n := fun n _ => by
      refine ((hq n).h1 i).trans ?_
      rw [hexp]
      have := mul_le_mul_of_nonneg_left (c1 n) (show 0 ≤ 16 * κ i by linarith [hκ i])
      linarith
    refine (sum_le_sum h5).trans ?_
    rw [← mul_sum]
    have h6 := mul_le_mul_of_nonneg_left (g2 m) (show 0 ≤ 8 * κ i by linarith [hκ i])
    have h7 := mul_le_mul_of_nonneg_right he (show 0 ≤ 24 * κ i by linarith [hκ i])
    linarith [hκ i]
  · refine (key m _ fun B => mul_nonneg (memb_nonneg _ _) (memb_nonneg _ _)).trans ?_
    have hκκ := mul_nonneg (hκ i) (hκ j)
    have h5 : ∀ n ∈ range m, ∑ B, arr 8 ∅ (q n) B * (memb i B * memb j B)
        ≤ (8 * L i j + 288 * (κ i * κ j)) * (1 / 2) ^ n := fun n _ => by
      refine ((hq n).h2 i j hij).trans ?_
      rw [hexp]
      have e1 := mul_le_mul_of_nonneg_left (c1 n) (show 0 ≤ 16 * L i j by linarith [hL i j hij])
      have e2 := mul_le_mul_of_nonneg_left (c2 n) (show 0 ≤ 256 * (κ i * κ j) by linarith)
      have e3 : (1 / 4 : ℝ) ^ n * (n * (16 * L i j) + n * (16 * κ i) * (n * (16 * κ j)))
          = 16 * L i j * ((1 / 4) ^ n * n) + 256 * (κ i * κ j) * ((1 / 4) ^ n * n ^ 2) := by ring
      rw [e3]; linarith
    refine (sum_le_sum h5).trans ?_
    rw [← mul_sum]
    have h6 := mul_le_mul_of_nonneg_left (g2 m)
      (show 0 ≤ 8 * L i j + 288 * (κ i * κ j) by linarith [hL i j hij])
    have h8 : 0 ≤ 16 * L i j + 24 * κ i * (24 * κ j) := by nlinarith [hL i j hij]
    have h7 := mul_le_mul_of_nonneg_right he h8
    have h9 := hL i j hij
    nlinarith
  · -- the limit
    have hs : ∀ {c : ℝ}, |c| ≤ 1 / 4 →
        HasSum (fun n : ℕ => (-1) ^ n / ((n : ℝ) + 1) * c ^ (n + 1)) (Real.log (1 + c)) := by
      intro c hc
      have h3 := (Real.hasSum_pow_div_log_of_abs_lt_one (x := -c)
        (by rw [abs_neg]; linarith)).neg
      rw [neg_neg, sub_neg_eq_add] at h3
      refine h3.congr_fun fun n => ?_
      rw [neg_pow c (n + 1), pow_succ (-1 : ℝ) n]
      ring
    have hq' : ∀ n, q n x = (∑ l ∈ range (n + 1), h' x ^ l * h x ^ (n - l)) / ((n : ℝ) + 1) := fun n => by
      change 𝔼 l : Fin (n + 1), h' x ^ (l : ℕ) * h x ^ (n - l) = _
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin,
        Fin.sum_univ_eq_sum_range (fun l => h' x ^ l * h x ^ (n - l)) (n + 1)]
      push_cast; rfl
    have ha := hx h0 x
    have ha' := hx h0' x
    have hp : (0 : ℝ) < 1 + h x := by linarith [(abs_le.mp ha).1]
    suffices H : HasSum (fun n => s n * q n x) (dslope Real.log (1 + h x) (1 + h' x)) from
      H.tendsto_sum_nat
    by_cases hh : h' x = h x
    · rw [hh, dslope_same, Real.deriv_log]
      have h3 := hasSum_geometric_of_abs_lt_one (r := -h x) (by rw [abs_neg]; linarith)
      rw [sub_neg_eq_add] at h3
      refine h3.congr_fun fun n => ?_
      have : ∀ l ∈ range (n + 1), h x ^ l * h x ^ (n - l) = h x ^ n := fun l hl => by
        rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (mem_range.mp hl))]
      have h5 : ((n : ℝ) + 1) ≠ 0 := by positivity
      change (-1) ^ n * q n x = _
      rw [hq', hh, sum_congr rfl this, sum_const, card_range, nsmul_eq_mul, neg_pow (h x) n]
      push_cast
      rw [mul_div_cancel_left₀ _ h5]
    · rw [dslope_of_ne _ (fun e => hh (add_left_cancel e)), slope_def_field,
        add_sub_add_left_eq_sub]
      refine (((hs ha').sub (hs ha)).div_const (h' x - h x)).congr_fun fun n => ?_
      have h4 : h' x - h x ≠ 0 := sub_ne_zero.mpr hh
      have h5 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have h6 := (Commute.all (h' x) (h x)).geom_sum₂_mul (n + 1)
      simp only [Nat.add_sub_cancel] at h6
      change (-1) ^ n * q n x = _
      rw [hq', ← mul_sub, ← h6]
      field_simp

/-! ### Differences of products -/

/-- **A difference of two products as a sum of single differences.** -/
theorem telescope (hR : R.card ≤ 1) {ι : Type} [DecidableEq ι] (N : Finset ι)
    {p r : ι → (V → Fin k) → ℝ} {a : ℝ} {A : ι → V → ℝ} (ha : 0 ≤ a) (hA : ∀ l i, 0 ≤ A l i)
    (hp : ∀ l ∈ N, Typ 8 R (p l) a (A l) fun _ _ => 0)
    (hr : ∀ l ∈ N, Typ 8 R (r l) a (A l) fun _ _ => 0) :
    ∃ w : ι → (V → Fin k) → ℝ,
      (∀ x, ∏ l ∈ N, p l x - ∏ l ∈ N, r l x = ∑ l ∈ N, (p l x - r l x) * w l x) ∧
      ∀ l ∈ N, Typ 8 R (w l) (∑ _l ∈ N, a) (fun i => ∑ l ∈ N, A l i) fun _ _ => 0 := by
  induction N using Finset.induction_on with
  | empty => exact ⟨fun _ _ => 0, fun x => by simp, by simp⟩
  | insert m N hm ih =>
    obtain ⟨w, h1, h2⟩ := ih (fun l hl => hp l (mem_insert_of_mem hl))
      fun l hl => hr l (mem_insert_of_mem hl)
    have hmN : ∀ l ∈ N, l ≠ m := fun l hl e => hm (e ▸ hl)
    refine ⟨fun l x => if l = m then ∏ l ∈ N, p l x else r m x * w l x, fun x => ?_, fun l hl => ?_⟩
    · rw [prod_insert hm, prod_insert hm, sum_insert hm]
      have : ∑ l ∈ N, (p l x - r l x) * (if l = m then ∏ l ∈ N, p l x else r m x * w l x)
          = r m x * ∑ l ∈ N, (p l x - r l x) * w l x := by
        rw [mul_sum]
        refine sum_congr rfl fun l hl => ?_
        rw [ite_eq_right (hmN l hl)]; ring
      rw [this, ← h1]
      simp only [ite_true]; ring
    · by_cases hlm : l = m
      · subst hlm
        simp only [ite_true]
        have h3 := prod hR N fun j hj => hp j (mem_insert_of_mem hj)
        refine h3.mono ?_ (fun i => ?_) fun i j _ => ?_
        · rw [sum_insert hm]; linarith
        · rw [sum_insert hm]; linarith [hA l i]
        · simp
      · simp only [hlm, ite_false]
        have h3 := (hr m (mem_insert_self _ _)).mul hR (h2 l ((mem_insert.mp hl).resolve_left hlm))
        simp only [add_zero] at h3
        rw [sum_insert hm]
        simpa only [sum_insert hm] using h3

end Typ

end Outerplanar.Wecc.Dichotomy
