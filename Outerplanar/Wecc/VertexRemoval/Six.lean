/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.VertexRemoval.Scalar

/-!
# Entropy estimates for the triangle extension at six colours and up

See `Outerplanar/Wecc/VertexRemovalSix.md`. Write `n = k - 3`. On a row of size `n`,
`v` is the ratio of an entry to the uniform mass `1/n`. The total increase equals
the total decrease. Each larger row earns enough entropy to pay for both parts.
-/

namespace Outerplanar.Wecc.VertexRemoval.Six

open Real Finset

private theorem loss_bound {v : ℝ} (hv : 0 < v) (hv' : v ≤ 4) :
    v * log v - (v - 1) ≤ 2 * (v - 1) ^ 2 / (2 + v) := by
  have h := log_le_moebius (x := 1/2) (by norm_num) (by norm_num) hv (by linarith)
  calc
    _ ≤ v * ((1 + 1/2) * (v - 1) / (1 + 1/2 * v)) - (v - 1) :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left h hv.le) _
    _ = _ := by field_simp; ring

/-- Loss for one entry that receives mass. -/
theorem receiver {n v : ℝ} (hn : 3 ≤ n) (hv : 1 ≤ v) (hv' : v ≤ 1 + 2 / (n + 1)) :
    v * log v - (v - 1) ≤ 4 / (3*n + 5) * (v - 1) := by
  have hn' : 0 < n := by linarith
  have hv0 : 0 < v := by linarith
  have h : (v - 1) * (n + 1) ≤ 2 :=
    (le_div_iff₀ (by positivity : 0 < n + 1)).mp (by linarith)
  apply (loss_bound hv0 (by nlinarith)).trans
  rw [show 2 * (v - 1) ^ 2 / (2 + v) = 2 * (v - 1) / (2 + v) * (v - 1) by ring]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hv)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- Loss for one entry that gives up mass. -/
theorem donor {n v : ℝ} (hn : 3 ≤ n) (hv : 2 / (n + 1) ≤ v) (hv' : v ≤ 1) :
    v * log v - (v - 1) ≤ (n - 1) / (n + 2) * (1 - v) := by
  have hn' : 0 < n := by linarith
  have hv0 : 0 < v := lt_of_lt_of_le (by positivity) hv
  rw [div_le_iff₀ (by positivity)] at hv
  apply (loss_bound hv0 (by linarith)).trans
  rw [show 2 * (v - 1) ^ 2 / (2 + v) = 2 * (1 - v) / (2 + v) * (1 - v) by ring]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hv')
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem rates {n : ℝ} (hn : 3 ≤ n) :
    4 / (3*n + 5) + (n - 1) / (n + 2) < 3*n / (3*n + 4) := by
  have hn' : 0 < n := by linarith
  field_simp
  nlinarith [sq_nonneg (n - 3)]

/-- Entropy gain of a uniform row with at most two extra entries. -/
theorem gain {n m : ℝ} (hn : 3 ≤ n) (hm : n ≤ m) (hm' : m ≤ n + 2) :
    3*n / (3*n + 4) * ((m - n) / n) ≤ log m - log n := by
  have hn' : 0 < n := by linarith
  have hm0 : 0 < m := by linarith
  have h := log_le_moebius (x := 1/2) (by norm_num) (by norm_num)
    (div_pos hn' hm0) (by rw [← mul_div_assoc, div_le_iff₀ hm0]; linarith)
  rw [log_div hn'.ne' hm0.ne'] at h
  calc
    _ ≤ -((1 + 1/2) * (n/m - 1) / (1 + 1/2 * (n/m))) := by
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hm')]
    _ ≤ _ := by linarith

end Outerplanar.Wecc.VertexRemoval.Six
