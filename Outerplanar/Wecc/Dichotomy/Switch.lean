/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Local
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The switched edge matrices

For a set `S` of indices, `swM S` is the matrix `k / (k - 1)` off the diagonal and `0` on it,
changed by one switch of size `1/16` for every index of `S`: the diagonal entry at `i ∈ S` becomes
`1/16` and the change is compensated uniformly off the diagonal. We use the closed form of the sum
of the switches. `edgeM ψ S` moves the diagonal to the graph of the permutation `ψ`; it is the
matrix of an edge whose lists are matched by `ψ` and disagree exactly at the indices of `S`.

For `k ≥ 64`:

* `swM_adm`, `edgeM_adm`: the matrices are admissible;
* `edgeM_ne_zero`: they vanish only at matched pairs outside `S`;
* `sum_abs_edgeM_sub_le`: the total change from the ordinary matrix is at most
  `(5/16) |S| + 4 #{i | ψ i ≠ i}`;
* `gain_edgeM`: the total entropy gain against any cavity within `1/10` of one is at least
  `|S| / 16`.

## Provenance

`Outerplanar/Wecc/MinorDichotomy.md`, §5, refereed in
`ai_research_notes/REFEREE_MINOR_DICHOTOMY.md`; the closed form and the constants `5/16`, `4` are
adaptations for the formalization. Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset

variable {k : ℕ} [NeZero k]

/-- The indicator of `S`. -/
def ind (S : Finset (Fin k)) (i : Fin k) : ℝ := if i ∈ S then 1 else 0

theorem ind_nonneg (S : Finset (Fin k)) (i : Fin k) : 0 ≤ ind S i := by
  rw [ind]; split_ifs <;> norm_num

theorem ind_le_one (S : Finset (Fin k)) (i : Fin k) : ind S i ≤ 1 := by
  rw [ind]; split_ifs <;> norm_num

theorem sum_ind (S : Finset (Fin k)) : ∑ i, ind S i = S.card := by
  simp [ind]

/-- The size of the compensation, `(1/16) / (k - 2)`. -/
noncomputable def swb (k : ℕ) : ℝ := (1 / 16) / ((k : ℝ) - 2)

/-- The off-diagonal value of the switched matrix. -/
noncomputable def swOff (S : Finset (Fin k)) (i l : Fin k) : ℝ :=
  (k : ℝ) / (k - 1) + swb k * (S.card / ((k : ℝ) - 1) - ind S i - ind S l)

/-- The switched matrix, with the matching on the diagonal. -/
noncomputable def swM (S : Finset (Fin k)) (i l : Fin k) : ℝ :=
  if i = l then 1 / 16 * ind S i else swOff S i l

theorem swM_comm (S : Finset (Fin k)) (i l : Fin k) : swM S i l = swM S l i := by
  rw [swM, swM]
  by_cases h : i = l
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), swOff, swOff]; ring

section Bounds

variable (hk : 64 ≤ k)
include hk

theorem hk' : (64 : ℝ) ≤ k := by exact_mod_cast hk

theorem swb_pos : 0 < swb k := by
  have := hk' hk
  exact div_pos (by norm_num) (by linarith)

/-- `swb k * k ≤ 1/15`. -/
theorem swb_mul_le : swb k * k ≤ 1 / 15 := by
  have := hk' hk
  rw [swb, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  linarith

theorem ratio_le : (k : ℝ) / (k - 1) ≤ 1 + (3 / 2) / k := by
  have := hk' hk
  rw [div_le_iff₀ (by linarith)]
  have : (3 / 2 : ℝ) / k * k = 3 / 2 := by field_simp
  have h2 : (3 / 2 : ℝ) / k ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  nlinarith

theorem one_le_ratio : (1 : ℝ) ≤ (k : ℝ) / (k - 1) := by
  have := hk' hk
  rw [le_div_iff₀ (by linarith)]; linarith

theorem ratio_le' : (k : ℝ) / (k - 1) ≤ 64 / 63 := by
  have := hk' hk
  rw [div_le_iff₀ (by linarith)]; linarith

theorem card_div_nonneg (S : Finset (Fin k)) : 0 ≤ (S.card : ℝ) / ((k : ℝ) - 1) := by
  have := hk' hk
  exact div_nonneg (Nat.cast_nonneg _) (by linarith)

theorem card_div_le (S : Finset (Fin k)) :
    (S.card : ℝ) / ((k : ℝ) - 1) * k ≤ 64 / 63 * S.card := by
  have := ratio_le' hk
  have h0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  calc (S.card : ℝ) / ((k : ℝ) - 1) * k = (k : ℝ) / (k - 1) * S.card := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right this h0

theorem swOff_pos (S : Finset (Fin k)) (i l : Fin k) : 1 / 2 ≤ swOff S i l := by
  have h1 := one_le_ratio hk
  have h2 := swb_pos hk
  have h3 := swb_mul_le hk
  have h4 := card_div_nonneg hk S
  have h5 := ind_le_one S i
  have h6 := ind_le_one S l
  have h7 := hk' hk
  have h8 : swb k ≤ 1 / 4 := by nlinarith
  rw [swOff]
  nlinarith [mul_nonneg h2.le h4, mul_nonneg h2.le (sub_nonneg.mpr h5),
    mul_nonneg h2.le (sub_nonneg.mpr h6)]

theorem card_le_k (S : Finset (Fin k)) : (S.card : ℝ) ≤ k := by
  have := Finset.card_le_univ S
  rw [Fintype.card_fin] at this
  exact_mod_cast this

theorem swOff_le (S : Finset (Fin k)) (i l : Fin k) :
    swOff S i l ≤ (k : ℝ) / (k - 1) + swb k * (S.card / ((k : ℝ) - 1)) := by
  have h2 := swb_pos hk
  rw [swOff]
  nlinarith [mul_nonneg h2.le (ind_nonneg S i), mul_nonneg h2.le (ind_nonneg S l)]

theorem swOff_le' (S : Finset (Fin k)) (i l : Fin k) : swOff S i l ≤ 1 + 4 / k := by
  have h7 := hk' hk
  have h0 : (0 : ℝ) < k := by linarith
  refine (swOff_le hk S i l).trans ?_
  have h1 := ratio_le hk
  have h2 := swb_mul_le hk
  have h3 := card_div_le hk S
  have h4 := card_le_k hk S
  have h5 : (S.card : ℝ) / ((k : ℝ) - 1) ≤ 64 / 63 := by
    have : (S.card : ℝ) / ((k : ℝ) - 1) * k ≤ 64 / 63 * k := by linarith
    exact le_of_mul_le_mul_right this h0
  have h6 : swb k ≤ (1 / 15) / k := by rw [le_div_iff₀ h0]; exact h2
  have h8 : swb k * (S.card / ((k : ℝ) - 1)) ≤ (1 / 15) / k * (64 / 63) :=
    mul_le_mul h6 h5 (card_div_nonneg hk S) (by positivity)
  have e1 : (4 : ℝ) / k = 4 * (1 / k) := by ring
  have e2 : (3 / 2 : ℝ) / k = 3 / 2 * (1 / k) := by ring
  have e3 : (1 : ℝ) / 15 / k * (64 / 63) = 64 / 945 * (1 / k) := by ring
  have : (0 : ℝ) < 1 / k := by positivity
  rw [e1]; rw [e2] at h1; rw [e3] at h8
  linarith

/-- Row sums. -/
theorem swM_row (S : Finset (Fin k)) (i : Fin k) : ∑ l, swM S i l = k := by
  have h7 := hk' hk
  have h1 : (k : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (k : ℝ) - 2 ≠ 0 := by linarith
  have hsp : ∀ l, swM S i l = swOff S i l + if i = l then 1 / 16 * ind S i - swOff S i i else 0 := by
    intro l
    rw [swM]
    by_cases h : i = l
    · subst h; simp
    · simp [h]
  simp only [hsp]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)]
  simp only [swOff, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ind, swb]
  field_simp
  ring

/-- A pointwise bound for the deviation from one. -/
theorem abs_swM_sub_one_le (S : Finset (Fin k)) (i l : Fin k) :
    |swM S i l - 1| ≤ (if i = l then 1 else 0)
      + ((3 / 2) / k + swb k * (S.card / ((k : ℝ) - 1) + ind S i + ind S l)) := by
  have h7 := hk' hk
  have hb := swb_pos hk
  have hc := card_div_nonneg hk S
  have hi := ind_nonneg S i
  have hl := ind_nonneg S l
  have h0 : 0 ≤ (3 / 2) / (k : ℝ) := by positivity
  rw [swM]
  by_cases h : i = l
  · rw [ite_eq_left h, ite_eq_left h, abs_le]
    have := ind_le_one S i
    have : 0 ≤ swb k * (S.card / ((k : ℝ) - 1) + ind S i + ind S l) := by positivity
    constructor <;> linarith
  · rw [ite_eq_right h, ite_eq_right h, zero_add, swOff, abs_le]
    have h1 := ratio_le hk
    have h2 := one_le_ratio hk
    have := mul_nonneg hb.le hc
    have := mul_nonneg hb.le hi
    have := mul_nonneg hb.le hl
    constructor <;> nlinarith

theorem swM_row_dev (S : Finset (Fin k)) (i : Fin k) : ∑ l, |swM S i l - 1| ≤ 3 := by
  have h7 := hk' hk
  refine (Finset.sum_le_sum fun l _ => abs_swM_sub_one_le hk S i l).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, sum_ind, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h1 : (k : ℝ) * ((3 / 2) / k) = 3 / 2 := by field_simp
  have h2 := swb_mul_le hk
  have h3 := card_div_le hk S
  have h4 := card_le_k hk S
  have h5 := ind_le_one S i
  have hb := swb_pos hk
  have h6 : (k : ℝ) * (S.card / ((k : ℝ) - 1)) + k * ind S i + S.card ≤ 4 * k := by
    nlinarith
  have := mul_le_mul_of_nonneg_left h6 hb.le
  linarith

theorem swM_adm (S : Finset (Fin k)) : Adm k (swM S) := by
  have hn : ∀ i j, 0 ≤ swM S i j := by
    intro i j
    rw [swM]
    split_ifs
    · exact mul_nonneg (by norm_num) (ind_nonneg _ _)
    · linarith [swOff_pos hk S i j]
  have hl : ∀ i j, swM S i j ≤ 1 + 4 / k := by
    intro i j
    rw [swM]
    split_ifs
    · have := ind_le_one S i
      have : (0 : ℝ) ≤ 4 / k := by positivity
      linarith
    · exact swOff_le' hk S i j
  refine ⟨hn, hl, swM_row hk S, fun j => ?_, swM_row_dev hk S, fun j => ?_⟩
  · simp only [swM_comm S _ j]; exact swM_row hk S j
  · simp only [swM_comm S _ j]; exact swM_row_dev hk S j

theorem swM_ne_zero {S : Finset (Fin k)} {i l : Fin k} (h : i = l → i ∈ S) : swM S i l ≠ 0 := by
  rw [swM]
  split_ifs with h1
  · simp [ind, h h1]
  · linarith [swOff_pos hk S i l]

/-- The total change of the matrix. -/
theorem sum_abs_swM_sub_le (S : Finset (Fin k)) :
    ∑ i, ∑ l, |swM S i l - swM ∅ i l| ≤ 5 / 16 * S.card := by
  have h7 := hk' hk
  have hb := swb_pos hk
  have hc := card_div_nonneg hk S
  have hpt : ∀ i l, |swM S i l - swM ∅ i l| ≤ (if i = l then 1 / 16 * ind S i else 0)
      + swb k * (S.card / ((k : ℝ) - 1) + ind S i + ind S l) := by
    intro i l
    have hi := ind_nonneg S i
    have hl := ind_nonneg S l
    have h1 := mul_nonneg hb.le hc
    have h2 := mul_nonneg hb.le hi
    have h3 := mul_nonneg hb.le hl
    have he : ∀ i, ind (∅ : Finset (Fin k)) i = 0 := fun i => by simp [ind]
    rw [swM, swM]
    by_cases h : i = l
    · simp only [ite_eq_left h, he, mul_zero, sub_zero]
      rw [abs_of_nonneg (by linarith)]
      nlinarith
    · simp only [ite_eq_right h, swOff, he, Finset.card_empty, Nat.cast_zero, zero_div, sub_zero,
        mul_zero, add_zero, add_sub_cancel_left, zero_add]
      rw [abs_le]; constructor <;> nlinarith
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => hpt i l).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, sum_ind, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h2 := swb_mul_le hk
  have h3 := card_div_le hk S
  have hs : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have h6 : (k : ℝ) * (S.card / ((k : ℝ) - 1)) + S.card + S.card ≤ 193 / 63 * S.card := by
    linarith
  have h8 := mul_le_mul_of_nonneg_left h6 (mul_nonneg hb.le (by linarith : (0 : ℝ) ≤ k))
  have h9 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 193 / 63 * S.card)
  nlinarith

omit [NeZero k] hk in
theorem log_sixteen : (8 / 3 : ℝ) ≤ -Real.log (1 / 16) := by
  have h : Real.log (1 / 16) = -(4 * Real.log 2) := by
    rw [one_div, Real.log_inv, show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  rw [h]
  have := Real.log_two_gt_d9
  linarith

/-- **The entropy gain of the switches.** -/
theorem gain_swM (S : Finset (Fin k)) {Ce : Fin k → Fin k → ℝ}
    (hC : ∀ i j, |Ce i j - 1| ≤ 1 / 10) :
    (S.card : ℝ) / 16 ≤ ∑ i, ∑ l,
      swM S i l * (Real.log ((k : ℝ) / (k - 1)) - Real.log (swM S i l)) * Ce i l := by
  have h7 := hk' hk
  have hb := swb_pos hk
  have hc := card_div_nonneg hk S
  have ha1 := one_le_ratio hk
  set α : ℝ := (k : ℝ) / (k - 1) with hα
  have hpt : ∀ i l, (if i = l then 3 / 20 * ind S i else 0)
      - 5 / 4 * (swb k * (S.card / ((k : ℝ) - 1)))
      ≤ swM S i l * (Real.log α - Real.log (swM S i l)) * Ce i l := by
    intro i l
    obtain ⟨hC1, hC2⟩ := abs_le.mp (hC i l)
    have hx0 := mul_nonneg hb.le hc
    rw [swM]
    by_cases h : i = l
    · simp only [ite_eq_left h]
      by_cases hS : i ∈ S
      · have : ind S i = 1 := by simp [ind, hS]
        rw [this, mul_one, mul_one]
        have h1 := log_sixteen
        have h2 := Real.log_nonneg ha1
        have h3 : (8 / 3 : ℝ) ≤ Real.log α - Real.log (1 / 16) := by linarith
        nlinarith
      · have : ind S i = 0 := by simp [ind, hS]
        rw [this]; simp only [mul_zero, zero_mul]; linarith
    · simp only [ite_eq_right h]
      have hp := swOff_pos hk S i l
      have hp0 : 0 < swOff S i l := by linarith
      have hle := swOff_le hk S i l
      have hle' := swOff_le' hk S i l
      have h4k : (4 : ℝ) / k ≤ 1 / 16 := by rw [div_le_iff₀ (by linarith)]; linarith
      rcases le_total (swOff S i l) α with hx | hx
      · have : Real.log (swOff S i l) ≤ Real.log α := Real.log_le_log hp0 hx
        have : 0 ≤ swOff S i l * (Real.log α - Real.log (swOff S i l)) * Ce i l :=
          mul_nonneg (mul_nonneg hp0.le (by linarith)) (by linarith)
        linarith
      · set q := swOff S i l with hq
        set y := swb k * (S.card / ((k : ℝ) - 1)) with hy
        have h1 : Real.log q - Real.log α ≤ y := by
          rw [← Real.log_div hp0.ne' (by linarith : α ≠ 0)]
          refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
          rw [div_sub_one (by linarith : α ≠ 0), div_le_iff₀ (by linarith)]
          nlinarith
        have h2 : 0 ≤ Real.log q - Real.log α :=
          sub_nonneg.mpr (Real.log_le_log (by linarith) hx)
        have h3 : q * Ce i l ≤ 5 / 4 := by nlinarith
        have h4 : 0 ≤ q * Ce i l := mul_nonneg hp0.le (by linarith)
        have h5 : (q * Ce i l) * (Real.log q - Real.log α) ≤ 5 / 4 * y :=
          mul_le_mul h3 h1 h2 (by norm_num)
        nlinarith
  refine le_trans ?_ (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => hpt i l)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, sum_ind, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h2 := swb_mul_le hk
  have h3 := card_div_le hk S
  have hs : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ k := by linarith
  have h8 := mul_le_mul h2 h3 (mul_nonneg hc hk0) (by norm_num)
  nlinarith

end Bounds

/-! ### Transport to a matching -/

/-- The matrix of an edge whose lists are matched by `ψ`, with a switch at every index of `S`. -/
noncomputable def edgeM (ψ : Equiv.Perm (Fin k)) (S : Finset (Fin k)) (i j : Fin k) : ℝ :=
  swM S i (ψ.symm j)

theorem edgeM_adm (hk : 64 ≤ k) (ψ : Equiv.Perm (Fin k)) (S : Finset (Fin k)) :
    Adm k (edgeM ψ S) := by
  have h := swM_adm hk S
  refine ⟨fun i j => h.nonneg _ _, fun i j => h.le _ _, fun i => ?_, fun j => h.col _,
    fun i => ?_, fun j => h.col_dev _⟩
  · rw [← h.row i]; exact Equiv.sum_comp ψ.symm (swM S i)
  · exact (Equiv.sum_comp ψ.symm fun l => |swM S i l - 1|).trans_le (h.row_dev i)

/-- The matrix vanishes only at matched pairs outside `S`. -/
theorem edgeM_ne_zero (hk : 64 ≤ k) {ψ : Equiv.Perm (Fin k)} {S : Finset (Fin k)} {i j : Fin k}
    (h : j = ψ i → i ∈ S) : edgeM ψ S i j ≠ 0 :=
  swM_ne_zero hk fun hij => h (by rw [hij]; simp)

theorem sum_abs_move_le (hk : 64 ≤ k) (ψ : Equiv.Perm (Fin k)) (i : Fin k) :
    ∑ j, |swM ∅ i (ψ.symm j) - swM ∅ i j| ≤ 4 * if ψ i ≠ i then 1 else 0 := by
  by_cases hi : ψ i = i
  · have : ∀ j, |swM ∅ i (ψ.symm j) - swM ∅ i j| = 0 := by
      intro j
      by_cases h : i = j
      · subst h
        rw [show ψ.symm i = i by rw [Equiv.symm_apply_eq, hi], sub_self, abs_zero]
      · have h' : i ≠ ψ.symm j := fun h2 => h (by rw [← hi, h2]; simp)
        rw [swM, swM, ite_eq_right h, ite_eq_right h', swOff, swOff]
        simp [ind]
    simp [this, hi]
  · have h1 := ratio_le' hk
    have h2 := one_le_ratio hk
    have hpt : ∀ j, |swM ∅ i (ψ.symm j) - swM ∅ i j|
        ≤ 2 * (if ψ i = j then 1 else 0) + 2 * (if i = j then 1 else 0) := by
      intro j
      have hiff : i = ψ.symm j ↔ ψ i = j := Equiv.eq_symm_apply ψ
      have e : ∀ l, swM (∅ : Finset (Fin k)) i l = if i = l then 0 else (k : ℝ) / (k - 1) := by
        intro l; rw [swM, swOff]; simp [ind]
      rw [e, e, if_congr hiff rfl rfl, abs_le]
      split_ifs with ha hc hc
      · exact absurd (ha.trans hc.symm) hi
      all_goals constructor <;> linarith
    refine (Finset.sum_le_sum fun j _ => hpt j).trans ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, ne_eq, hi, not_false_eq_true]
    norm_num

/-- **The total change** from the ordinary matrix. -/
theorem sum_abs_edgeM_sub_le (hk : 64 ≤ k) (ψ : Equiv.Perm (Fin k)) (S : Finset (Fin k)) :
    ∑ i, ∑ j, |swM ∅ i j - edgeM ψ S i j|
      ≤ 5 / 16 * S.card + 4 * (univ.filter fun i => ψ i ≠ i).card := by
  have h1 : ∀ i, ∑ j, |swM ∅ i j - edgeM ψ S i j|
      ≤ ∑ l, |swM S i l - swM ∅ i l| + 4 * if ψ i ≠ i then 1 else 0 := by
    intro i
    refine le_trans ?_ (add_le_add le_rfl (sum_abs_move_le hk ψ i))
    rw [← Equiv.sum_comp ψ.symm (fun l => |swM S i l - swM ∅ i l|), ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [edgeM, abs_sub_comm]
    exact abs_sub_le _ _ _
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]
  exact add_le_add (sum_abs_swM_sub_le hk S) le_rfl

/-- **The entropy gain of an edge.** -/
theorem gain_edgeM (hk : 64 ≤ k) (ψ : Equiv.Perm (Fin k)) (S : Finset (Fin k))
    {Ce : Fin k → Fin k → ℝ} (hC : ∀ i j, |Ce i j - 1| ≤ 1 / 10) :
    (S.card : ℝ) / 16 ≤ ∑ i, ∑ j,
      edgeM ψ S i j * (Real.log ((k : ℝ) / (k - 1)) - Real.log (edgeM ψ S i j)) * Ce i j := by
  refine (gain_swM hk S (Ce := fun i l => Ce i (ψ l)) fun i l => hC i (ψ l)).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp ψ.symm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [edgeM, Equiv.apply_symm_apply]

end Outerplanar.Wecc.Dichotomy
