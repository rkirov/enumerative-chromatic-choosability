/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import GridGen.Seven.Bounds

/-!
# Marginal bounds used by the column tests

Conditioning on intervening colours splits a path into independent sides. If the endpoint
has four choices or more and the relative weights lie in [3,4], its squared probability
norm is at most 49/192. The two-side estimate uses no normalization or division.
-/

namespace GridGen.Seven
open Finset
variable {α : Type*} [DecidableEq α] {A B : Finset α} {x y : α → ℝ}

/-- At a site with two sides each relative weight is between 9 and 16.
An atom among at least five choices therefore has probability at most 4/13. -/
theorem atom_le (hn : 5 ≤ A.card) (hx : ∀ i ∈ A, 9 ≤ x i ∧ x i ≤ 16)
    {i : α} (hi : i ∈ A) : 13 * x i ≤ 4 * ∑ j ∈ A, x j := by
  have h := sum_le_sum (s := A.erase i) (f := fun _ => (9 : ℝ))
    fun j hj => (hx j (mem_of_mem_erase hj)).1
  have hm : 4 ≤ ((A.erase i).card : ℝ) := by
    exact_mod_cast (show 4 ≤ (A.erase i).card by rw [card_erase_of_mem hi]; omega)
  rw [sum_const, nsmul_eq_mul] at h
  rw [← add_sum_erase A _ hi]
  linarith [(hx i hi).2]

omit [DecidableEq α] in
theorem norm_le (hn : 4 ≤ A.card) (hx : ∀ i ∈ A, 3 ≤ x i ∧ x i ≤ 4) :
    192 * (∑ i ∈ A, x i ^ 2) ≤ 49 * (∑ i ∈ A, x i) ^ 2 := by
  have h : (∑ i ∈ A, x i ^ 2) ≤ ∑ i ∈ A, (7 * x i - 12) := by
    refine sum_le_sum fun i hi => ?_
    nlinarith [(hx i hi).1, (hx i hi).2]
  have hm : (4 : ℝ) ≤ A.card := by exact_mod_cast hn
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h
  nlinarith only [h, hm, sq_nonneg (7 * (∑ i ∈ A, x i) - 96)]

/-- Equality probability of two independent endpoints, including unequal supports. -/
theorem coincidence_le (ha : 4 ≤ A.card) (hb : 4 ≤ B.card)
    (hx : ∀ i ∈ A, 3 ≤ x i ∧ x i ≤ 4) (hy : ∀ i ∈ B, 3 ≤ y i ∧ y i ≤ 4) :
    192 * (∑ i ∈ A ∩ B, x i * y i) ≤ 49 * (∑ i ∈ A, x i) * (∑ i ∈ B, y i) := by
  let X := ∑ i ∈ A, x i
  let Y := ∑ i ∈ B, y i
  have hX : 0 < X := sum_pos (fun i hi => by linarith [(hx i hi).1]) (card_pos.mp (by omega))
  have hY : 0 < Y := sum_pos (fun i hi => by linarith [(hy i hi).1]) (card_pos.mp (by omega))
  have h : ∑ i ∈ A ∩ B, (2 * X * Y) * (x i * y i) ≤
      ∑ i ∈ A ∩ B, (Y ^ 2 * x i ^ 2 + X ^ 2 * y i ^ 2) :=
    sum_le_sum fun i _ => by nlinarith only [sq_nonneg (Y * x i - X * y i)]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at h
  have hx' := (sum_le_sum_of_subset_of_nonneg (s := A ∩ B) (t := A)
    (f := fun i => x i ^ 2) inter_subset_left (fun _ _ _ => sq_nonneg _))
  have hy' := (sum_le_sum_of_subset_of_nonneg (s := A ∩ B) (t := B)
    (f := fun i => y i ^ 2) inter_subset_right (fun _ _ _ => sq_nonneg _))
  have he : 192 * (∑ i ∈ A ∩ B, x i ^ 2) ≤ 49 * X ^ 2 := by
    exact le_trans (mul_le_mul_of_nonneg_left hx' (by norm_num)) (norm_le ha hx)
  have hf : 192 * (∑ i ∈ A ∩ B, y i ^ 2) ≤ 49 * Y ^ 2 := by
    exact le_trans (mul_le_mul_of_nonneg_left hy' (by norm_num)) (norm_le hb hy)
  apply le_of_mul_le_mul_left _ (show 0 < X * Y from mul_pos hX hY)
  change X * Y * _ ≤ X * Y * (49 * X * Y)
  linarith only [h, mul_le_mul_of_nonneg_left he (sq_nonneg Y),
    mul_le_mul_of_nonneg_left hf (sq_nonneg X)]

end GridGen.Seven
