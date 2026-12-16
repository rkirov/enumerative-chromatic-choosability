/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.K2n

/-! A boundary of the plain strip argument. On identical hub and middle lists
with constant weights, any R > 1 forces every colour to be fixed. This is the
one-vertex obstruction relevant to the triangle labellings in FABLE_R17B_PRISM. -/
namespace Outerplanar.Wecc
open Finset

theorem si_one_uniform_forces_fixed {k : ℕ} (hk : 3 ≤ k) {R : ℝ} (hR : 1 < R)
    {τ : ℕ → ℕ} (hτ : Set.MapsTo τ (range k : Finset ℕ) (range k : Finset ℕ))
    (h : SI k R (range k) (range k) τ (oneW (range k) (fun _ => 1))
      (k - 1) (k - 2) 1) : ∀ c ∈ range k, τ c = c := by
  let f := fun c d => Real.log (oneW (range k) (fun _ => 1) c d)
  let D := Real.log ((k : ℝ) - 1)
  let A := Real.log ((k : ℝ) - 2)
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hlt : A < D := Real.log_lt_log (by linarith) (by linarith)
  have he (c : ℕ) (hc : c ∈ range k) (d : ℕ) (hd : d ∈ range k) :
      f c d = if c = d then D else A := by
    unfold f
    rw [oneW_const hc hd]
    split <;> rfl
  have row (c : ℕ) (hc : c ∈ range k) :
      f c (τ c) + ∑ d ∈ range k with d ≠ τ c, f c d = D + (k - 1 : ℝ) * A := by
    rw [filter_ne', add_sum_erase _ _ (hτ hc), ← add_sum_erase _ _ hc, he c hc c hc, ite_eq_left rfl]
    have off : ∀ d ∈ (range k).erase c, f c d = A := fun d hd => by
      rw [he c hc d (mem_of_mem_erase hd), ite_eq_right (ne_of_mem_erase hd).symm]
    rw [sum_congr rfl off, sum_const, nsmul_eq_mul, card_erase_of_mem hc, card_range,
      Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  intro c hc
  by_contra hn
  have strict : ∑ a ∈ range k, f a (τ a) < (k : ℝ) * D := by
    have t : ∑ a ∈ range k, f a (τ a) < ∑ _a ∈ range k, D := by
      refine sum_lt_sum ?_ ⟨c, hc, ?_⟩
      · intro a ha
        rw [he a ha _ (hτ ha)]
        split <;> first | exact le_rfl | exact hlt.le
      · rw [he c hc _ (hτ hc), ite_eq_right (Ne.symm hn)]
        exact hlt
    simpa only [sum_const, card_range, nsmul_eq_mul] using t
  have hsum := sum_congr (show range k = range k from rfl) row
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hsum
  have hpos : 0 < lamA k R := by
    have : 0 < R + k - 1 := by linarith
    have : 0 < (k : ℝ) := by linarith
    unfold lamA
    positivity
  have p := mul_lt_mul_of_pos_left strict (mul_pos (sub_pos.mpr hR) hpos)
  unfold SI at h
  rw [Real.log_one] at h
  unfold f D A at hsum
  unfold f D at p
  linarith only [h, p, congrArg (fun z => lamA k R * z) hsum]

end Outerplanar.Wecc
