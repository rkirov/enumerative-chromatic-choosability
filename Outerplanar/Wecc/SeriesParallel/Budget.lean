/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# Accounting for pair discrepancies on a tree of triangles

The finite incidence argument in §§3–4 of the accompanying research proof.
No running intersection hypothesis is needed for this part. The inputs are
the local message and entropy estimates, not a graph-level ECC assumption.
-/

namespace Outerplanar.Wecc.SeriesParallel

open Finset

/-- Transfer a fill-edge discrepancy across one triangle. -/
theorem triangle_charge {x y a b c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≤ 2) (hy' : y ≤ 2) (hb : 0 ≤ b) (hc : 0 ≤ c) (ha : a ≤ b+c) :
    x*y*a ≤ 2*(x*b+y*c) := by
  linarith only [mul_le_mul_of_nonneg_left ha (mul_nonneg hx hy),
    mul_le_mul_of_nonneg_left hy' (mul_nonneg hx hb),
    mul_le_mul_of_nonneg_left hx' (mul_nonneg hy hc)]

variable {E T : Type} [Fintype E] [Fintype T] [DecidableEq E]

/-- Sum local charges with at most d visits per edge. -/
lemma incidence_le (edges : T → Finset E) (d : ℝ)
    (hdeg : ∀ e, ((univ.filter fun t => e ∈ edges t).card : ℝ) ≤ d)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    (∑ t, ∑ e ∈ edges t, w e) ≤ d * ∑ e, w e := by
  have eq (t : T) : (∑ e ∈ edges t, w e) =
      ∑ e, if e ∈ edges t then w e else 0 := by
    rw [sum_ite_mem, univ_inter]
  simp_rw [eq]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hdeg e) (hw e)

omit [Fintype E] in
/-- Within a triangle each neighbour pays twice, once to each other edge. -/
lemma triangle_twice (s : Finset E) (hs : s.card = 3) (w : E → ℝ) :
    ∑ e ∈ s, ∑ j ∈ s.erase e, w j = 2 * ∑ j ∈ s, w j := by
  have eq : ∀ e ∈ s, ∑ j ∈ s.erase e, w j = (∑ j ∈ s, w j) - w e :=
    fun e he => eq_sub_of_add_eq (sum_erase_add _ _ he)
  rw [sum_congr rfl eq, sum_sub_distrib, sum_const, hs, nsmul_eq_mul]
  norm_num
  ring

/-- Discrepancies on fill edges are controlled by those on real edges.
Here w is B times list difference, r is list difference on real edges and
zero elsewhere. The local hypothesis follows from (4) and triangle_charge. -/
theorem total_charge (edges : T → Finset E) (d k : ℝ)
    (hsize : ∀ t, (edges t).card = 3)
    (hdeg : ∀ e, ((univ.filter fun t => e ∈ edges t).card : ℝ) ≤ d)
    (hd : 1 ≤ d) (hk : 4096*d ≤ k)
    (w r : E → ℝ) (hw : ∀ e, 0 ≤ w e) (hr : ∀ e, 0 ≤ r e)
    (hlocal : ∀ e, k*w e ≤ 2*k*r e +
      8 * ∑ t, if e ∈ edges t then ∑ j ∈ (edges t).erase e, w j else 0) :
    (∑ e, w e) ≤ 3 * ∑ e, r e := by
  have h := sum_le_sum (s := univ) (fun e _ => hlocal e)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_comm (f := fun e t =>
    if e ∈ edges t then ∑ j ∈ (edges t).erase e, w j else 0)] at h
  have eq (t : T) :
      (∑ e, if e ∈ edges t then ∑ j ∈ (edges t).erase e, w j else 0) =
      2 * ∑ j ∈ edges t, w j := by
    rw [sum_ite_mem, univ_inter, triangle_twice _ (hsize t)]
  simp_rw [eq] at h
  rw [← mul_sum] at h
  have hi := incidence_le edges d hdeg w hw
  have hD : 0 ≤ ∑ e, r e := sum_nonneg fun e _ => hr e
  apply le_of_mul_le_mul_left _ (by linarith : 0 < k-16*d)
  linarith only [h, hi, mul_nonneg (show 0 ≤ k-48*d by linarith) hD]

/-- End of the entropy comparison, retaining the strictness margin. -/
theorem entropy_gain (edges : T → Finset E) (d k : ℝ)
    (hsize : ∀ t, (edges t).card = 3)
    (hdeg : ∀ e, ((univ.filter fun t => e ∈ edges t).card : ℝ) ≤ d)
    (hd : 1 ≤ d) (hk : 4096*d ≤ k)
    (w r gain : E → ℝ) (loss : T → ℝ) (hw : ∀ e, 0 ≤ w e) (hr : ∀ e, 0 ≤ r e)
    (hlocal : ∀ e, k*w e ≤ 2*k*r e +
      8 * ∑ t, if e ∈ edges t then ∑ j ∈ (edges t).erase e, w j else 0)
    (hg : ∀ e, r e ≤ 16*k^2*gain e)
    (hl : ∀ t, k^3*loss t ≤ 14 * ∑ e ∈ edges t, (6*w e+r e/4)) :
    (∑ e, r e) / (8192*k^2) ≤ (∑ e, gain e) - ∑ t, loss t := by
  have hW := total_charge edges d k hsize hdeg hd hk w r hw hr hlocal
  have hD : 0 ≤ ∑ e, r e := sum_nonneg fun e _ => hr e
  have hG := sum_le_sum (s := univ) (fun e _ => hg e)
  rw [← mul_sum] at hG
  have hL := sum_le_sum (s := univ) (fun t _ => hl t)
  rw [← mul_sum, ← mul_sum] at hL
  have hi := incidence_le edges d hdeg (fun e => 6*w e + r e/4)
    (fun e => by have := hw e; have := hr e; linarith)
  simp only [div_eq_mul_inv] at hi hL
  rw [sum_add_distrib, ← mul_sum, ← sum_mul] at hi
  simp only [← div_eq_mul_inv] at hi hL
  have hk0 : 0 < k := by linarith
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hk0
  linarith only [mul_le_mul_of_nonneg_left hG hk0.le, hL, hi,
    mul_le_mul_of_nonneg_left hW (by linarith : 0 ≤ d),
    mul_nonneg (sub_nonneg.mpr hk) hD]

end Outerplanar.Wecc.SeriesParallel

#print axioms Outerplanar.Wecc.SeriesParallel.entropy_gain
