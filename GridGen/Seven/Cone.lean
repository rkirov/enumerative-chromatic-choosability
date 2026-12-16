/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import GridGen.Seven.Checks

namespace GridGen.Seven
open Finset

theorem mat_nonneg (i j : Orbit) : 0 ≤ mat i j := Int.natCast_nonneg _

theorem Enclosed.nonneg {v : Vec} {d : Phase} (h : Enclosed d v) (i : Orbit) : 0 ≤ v i := by
  have h₁ := mul_nonneg (show 0 ≤ lo d i by linarith [(rangeChecks d i).1]) h.1
  have h₂ := (h.2 i).1
  unfold scale at h₂
  linarith

theorem Enclosed.linear {v : Vec} {d : Phase} (h : Enclosed d v)
    (c : Vec) (hc : 0 ≤ floorSum d c) : 0 ≤ ∑ j, c j * v j := by
  have hle : floorSum d c * v 0 ≤ scale * ∑ j, c j * v j := by
    rw [floorSum, sum_mul, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rcases le_total 0 (c j) with h₀ | h₀
    · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) h.1).trans ?_
      linarith only [mul_le_mul_of_nonneg_left (h.2 j).1 h₀]
    · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) h.1).trans ?_
      linarith only [mul_le_mul_of_nonpos_left (h.2 j).2 h₀]
  have hh := le_trans (mul_nonneg hc h.1) hle
  unfold scale at hh
  linarith

theorem Enclosed.next {v : Vec} {d : Phase} (h : Enclosed d v) :
    Enclosed (advance d) (step v) := by
  refine ⟨sum_nonneg fun i _ => mul_nonneg (mat_nonneg _ _) (h.nonneg i), fun i => ?_⟩
  have hl := h.linear _ (transitionChecks d i).1
  have hu := h.linear _ (transitionChecks d i).2
  simp only [below, above, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum] at hl hu
  exact ⟨sub_nonneg.mp hl, sub_nonneg.mp hu⟩

theorem future_enclosed : ∀ n, Enclosed (phase n) (future n)
  | 0 => by
    refine ⟨by simp [future], fun i => ?_⟩
    simp [future, phase, (initialChecks i).1, (initialChecks i).2]
  | n+1 => (future_enclosed n).next

/-- Uniform continuation weights within a factor 100/93 at every horizon. -/
theorem future_ratio (n : ℕ) (i j : Orbit) : 93 * future n j ≤ 100 * future n i := by
  have h := future_enclosed n
  have hl := (mul_le_mul_of_nonneg_right (rangeChecks _ i).1 h.1).trans (h.2 i).1
  have hu := (h.2 j).2.trans (mul_le_mul_of_nonneg_right (rangeChecks _ j).2 h.1)
  unfold scale at hl hu
  linarith

end GridGen.Seven
