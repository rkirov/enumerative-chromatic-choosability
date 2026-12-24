/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Weights on finite sets of vertices

For a weight `ω` on the finite subsets of `V`: the total weight `wt₀`, the weight `wt₁ i` of the sets
containing `i` and the weight `wt₂ i j` of the sets containing `i` and `j`; the convolution `convW`
over unions, and the bounds for these numbers for a convolution and for the powers `pwW ω n`.

## Provenance

Formalized by Claude for `Outerplanar/Wecc/TopologicalDichotomy.md`; used for
`Outerplanar/Wecc/QuadraticTopological.md`, §5 (Codex).
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {ω ω' : Finset V → ℝ}

/-- The product of two weights. -/
noncomputable def convW (ω ω' : Finset V → ℝ) (T : Finset V) : ℝ :=
  ∑ p : Finset V × Finset V with p.1 ∪ p.2 = T, ω p.1 * ω' p.2

theorem sum_convW (ω ω' F : Finset V → ℝ) :
    ∑ T, convW ω ω' T * F T = ∑ T₁, ∑ T₂, ω T₁ * ω' T₂ * F (T₁ ∪ T₂) := by
  simp only [convW, sum_mul]
  rw [← Fintype.sum_prod_type' fun T₁ T₂ => ω T₁ * ω' T₂ * F (T₁ ∪ T₂)]
  rw [← sum_fiberwise univ (fun p : Finset V × Finset V => p.1 ∪ p.2)]
  refine sum_congr rfl fun T _ => sum_congr rfl fun p hp => ?_
  rw [(mem_filter.mp hp).2]

/-! ### Pair and single weights -/

/-- Membership as a real number. -/
def memb (i : V) (T : Finset V) : ℝ := if i ∈ T then 1 else 0

theorem memb_nonneg (i : V) (T : Finset V) : 0 ≤ memb i T := by unfold memb; split_ifs <;> norm_num

theorem memb_union (i : V) (T₁ T₂ : Finset V) : memb i (T₁ ∪ T₂) ≤ memb i T₁ + memb i T₂ := by
  unfold memb
  by_cases h1 : i ∈ T₁ <;> by_cases h2 : i ∈ T₂ <;> simp [h1, h2]

/-- Total weight. -/
noncomputable def wt₀ (ω : Finset V → ℝ) : ℝ := ∑ T, ω T

/-- Weight of the scopes containing `i`. -/
noncomputable def wt₁ (ω : Finset V → ℝ) (i : V) : ℝ := ∑ T, ω T * memb i T

/-- Weight of the scopes containing `i` and `j`. -/
noncomputable def wt₂ (ω : Finset V → ℝ) (i j : V) : ℝ := ∑ T, ω T * (memb i T * memb j T)

theorem wt₁_nonneg (hω : ∀ T, 0 ≤ ω T) (i : V) : 0 ≤ wt₁ ω i :=
  sum_nonneg fun T _ => mul_nonneg (hω T) (memb_nonneg _ _)

theorem wt₂_nonneg (hω : ∀ T, 0 ≤ ω T) (i j : V) : 0 ≤ wt₂ ω i j :=
  sum_nonneg fun T _ => mul_nonneg (hω T) (mul_nonneg (memb_nonneg _ _) (memb_nonneg _ _))

theorem wt₀_mono (h : ∀ T, ω T ≤ ω' T) : wt₀ ω ≤ wt₀ ω' := sum_le_sum fun T _ => h T

theorem wt₁_mono (h : ∀ T, ω T ≤ ω' T) (i : V) : wt₁ ω i ≤ wt₁ ω' i :=
  sum_le_sum fun T _ => mul_le_mul_of_nonneg_right (h T) (memb_nonneg _ _)

theorem wt₂_mono (h : ∀ T, ω T ≤ ω' T) (i j : V) : wt₂ ω i j ≤ wt₂ ω' i j :=
  sum_le_sum fun T _ => mul_le_mul_of_nonneg_right (h T) (mul_nonneg (memb_nonneg _ _) (memb_nonneg _ _))

theorem convW_mono (hω : ∀ T, 0 ≤ ω T) {ω'' : Finset V → ℝ} (h : ∀ T, ω' T ≤ ω'' T) (T : Finset V) :
    convW ω ω' T ≤ convW ω ω'' T :=
  sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (h p.2) (hω p.1)

theorem wt₀_convW : wt₀ (convW ω ω') = wt₀ ω * wt₀ ω' := by
  have := sum_convW ω ω' fun _ => 1
  simp only [mul_one] at this
  rw [wt₀, this, wt₀, wt₀, sum_mul_sum]

theorem wt₁_convW (hω : ∀ T, 0 ≤ ω T) (hω' : ∀ T, 0 ≤ ω' T) (i : V) :
    wt₁ (convW ω ω') i ≤ wt₁ ω i * wt₀ ω' + wt₀ ω * wt₁ ω' i := by
  rw [wt₁, sum_convW, wt₁, wt₀, wt₀, wt₁, sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun T₁ _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun T₂ _ => ?_
  have := mul_le_mul_of_nonneg_left (memb_union i T₁ T₂) (mul_nonneg (hω T₁) (hω' T₂))
  linarith

theorem wt₂_convW (hω : ∀ T, 0 ≤ ω T) (hω' : ∀ T, 0 ≤ ω' T) (i j : V) :
    wt₂ (convW ω ω') i j ≤ wt₂ ω i j * wt₀ ω' + wt₀ ω * wt₂ ω' i j
      + (wt₁ ω i * wt₁ ω' j + wt₁ ω j * wt₁ ω' i) := by
  rw [wt₂, sum_convW, wt₂, wt₀, wt₀, wt₂, wt₁, wt₁, wt₁, wt₁, sum_mul_sum, sum_mul_sum,
    sum_mul_sum, sum_mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun T₁ _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun T₂ _ => ?_
  have h1 := mul_le_mul (memb_union i T₁ T₂) (memb_union j T₁ T₂) (memb_nonneg _ _)
    (add_nonneg (memb_nonneg _ _) (memb_nonneg _ _))
  have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (hω T₁) (hω' T₂))
  linarith

/-! ### Powers and the logarithm -/

/-- The weights of the powers. -/
noncomputable def pwW (ω : Finset V → ℝ) : ℕ → Finset V → ℝ
  | 0 => ω
  | n + 1 => convW ω (pwW ω n)

theorem pwW_nonneg (hω : ∀ T, 0 ≤ ω T) : ∀ n T, 0 ≤ pwW ω n T
  | 0, T => hω T
  | n + 1, _ => sum_nonneg fun _ _ => mul_nonneg (hω _) (pwW_nonneg hω n _)

theorem wt₀_nonneg (hω : ∀ T, 0 ≤ ω T) : 0 ≤ wt₀ ω := sum_nonneg fun T _ => hω T

theorem wt₀_pwW (hω : ∀ T, 0 ≤ ω T) (h4 : wt₀ ω ≤ 1 / 4) (n : ℕ) :
    wt₀ (pwW ω n) ≤ (1 / 4) ^ (n + 1) := by
  induction n with
  | zero => simpa [pwW] using h4
  | succ n ih =>
    rw [pwW, wt₀_convW, pow_succ' _ (n + 1)]
    exact mul_le_mul h4 ih (wt₀_nonneg (pwW_nonneg hω n)) (by norm_num)

theorem quarter_pow_le (n : ℕ) : ((1 : ℝ) / 4) ^ (n + 1) ≤ 1 / 4 * (1 / 2) ^ n := by
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) n) (by norm_num)

theorem wt₁_pwW (hω : ∀ T, 0 ≤ ω T) (h4 : wt₀ ω ≤ 1 / 4) (i : V) (n : ℕ) :
    wt₁ (pwW ω n) i ≤ (1 / 2) ^ n * wt₁ ω i := by
  induction n with
  | zero => simp [pwW]
  | succ n ih =>
    have h1 := wt₁_convW hω (pwW_nonneg hω n) i
    have ha := wt₁_nonneg hω i
    have h2 := mul_le_mul_of_nonneg_left ((wt₀_pwW hω h4 n).trans (quarter_pow_le n)) ha
    have h3 : wt₀ ω * wt₁ (pwW ω n) i ≤ 1 / 4 * ((1 / 2) ^ n * wt₁ ω i) :=
      mul_le_mul h4 ih (wt₁_nonneg (pwW_nonneg hω n) i) (by norm_num)
    rw [pwW, pow_succ]
    linarith

theorem wt₂_pwW (hω : ∀ T, 0 ≤ ω T) (h4 : wt₀ ω ≤ 1 / 4) (i j : V) (n : ℕ) :
    wt₂ (pwW ω n) i j ≤ (1 / 2) ^ n * (wt₂ ω i j + 8 * (wt₁ ω i * wt₁ ω j)) := by
  have ha := wt₁_nonneg hω i
  have hb := wt₁_nonneg hω j
  have hs := wt₂_nonneg hω i j
  have hab := mul_nonneg ha hb
  induction n with
  | zero => simp only [pwW, pow_zero, one_mul]; linarith
  | succ n ih =>
    have h1 := wt₂_convW hω (pwW_nonneg hω n) i j
    have h2 := mul_le_mul_of_nonneg_left ((wt₀_pwW hω h4 n).trans (quarter_pow_le n)) hs
    have h3 : wt₀ ω * wt₂ (pwW ω n) i j
        ≤ 1 / 4 * ((1 / 2) ^ n * (wt₂ ω i j + 8 * (wt₁ ω i * wt₁ ω j))) :=
      mul_le_mul h4 ih (wt₂_nonneg (pwW_nonneg hω n) i j) (by norm_num)
    have h5 := mul_le_mul_of_nonneg_left (wt₁_pwW hω h4 j n) ha
    have h6 := mul_le_mul_of_nonneg_left (wt₁_pwW hω h4 i n) hb
    rw [pwW, pow_succ]
    linarith

theorem pwW_le (hω : ∀ T, 0 ≤ ω T) (h4 : wt₀ ω ≤ 1 / 4) (n : ℕ) (T : Finset V) :
    pwW ω n T ≤ (1 / 2) ^ n := by
  have h1 : pwW ω n T ≤ wt₀ (pwW ω n) :=
    single_le_sum (f := pwW ω n) (fun T _ => pwW_nonneg hω n T) (mem_univ T)
  have h2 : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
  linarith [wt₀_pwW hω h4 n, quarter_pow_le n]

theorem hasSum_half : HasSum (fun n : ℕ => ((1 : ℝ) / 2) ^ n) 2 := hasSum_geometric_two

end Outerplanar.Wecc.Dichotomy
