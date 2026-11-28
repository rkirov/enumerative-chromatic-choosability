/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Kernel

/-!
# Integer Gibbs certificates

The soundness of the pure-integer Gibbs certificates of the full outerplanar 3-ECC proof (agy,
2026-11-28 interactive session; `ai_research_notes/OUTERPLANAR_FULL_3ECC_2026-11-28.md`, the
verifier `verify_exact_int_gibbs` of `outerplanar_1even_2026-11-28/cert_full_outerplanar_exact.py`),
in the aggregated form of `kernel_bound` (`Outerplanar/Kernel.lean`): the paths of a face are
grouped by their root cell `i` and their loaded cell `y`, `T i y` is the total weight of a group and
`f i y` its mass.

* `gibbs_pow` — if `F i ≥ ∑ y, T i y · w y`, every row of `f` has mass `r`, the loaded cells satisfy
  `∏ y, w y ^ (col y) ≥ P`, and `(∏ f^f) · Q ≤ r^(r |ι|) (∏ T^f) · P`, then `Q ≤ (∏ i, F i)^r`.

Formal statement new to this project; formalized by Claude.
-/

namespace Outerplanar.Full

open Finset

/-- **The Gibbs bound with uniform rows.** -/
theorem gibbs_pow {ι κ : Type*} [Fintype ι] [Fintype κ] (F : ι → ℝ) (w : κ → ℝ)
    (hw : ∀ y, 0 ≤ w y) (T f : ι → κ → ℕ) (hF : ∀ i, ∑ y, (T i y : ℝ) * w y ≤ F i) (r : ℕ)
    (hrow : ∀ i, ∑ y, f i y = r) (P Q : ℝ) (hP : P ≤ ∏ y, w y ^ (∑ i, f i y))
    (hnum : (∏ i, ∏ y, ((f i y : ℕ) : ℝ) ^ f i y) * Q
      ≤ (r : ℝ) ^ (r * Fintype.card ι) * (∏ i, ∏ y, ((T i y : ℕ) : ℝ) ^ f i y) * P) :
    Q ≤ (∏ i, F i) ^ r := by
  have kb := kernel_bound F w hw T f hF
  simp only [hrow] at kb
  rw [prod_const, card_univ, ← pow_mul, mul_comm r, prod_pow] at kb
  have hT0 : 0 ≤ ∏ i, ∏ y, ((T i y : ℕ) : ℝ) ^ f i y := by positivity
  have hff : 0 < ∏ i, ∏ y, ((f i y : ℕ) : ℝ) ^ f i y :=
    prod_pos fun i _ => prod_pos fun y _ => by
      rcases (f i y).eq_zero_or_pos with h | h
      · simp [h]
      · exact pow_pos (by exact_mod_cast h) _
  have hr0 : (0 : ℝ) ≤ (r : ℝ) ^ (Fintype.card ι * r) := by positivity
  have key : (∏ i, ∏ y, ((f i y : ℕ) : ℝ) ^ f i y) * Q
      ≤ (∏ i, ∏ y, ((f i y : ℕ) : ℝ) ^ f i y) * (∏ i, F i) ^ r := by
    calc _ ≤ (r : ℝ) ^ (r * Fintype.card ι) * (∏ i, ∏ y, ((T i y : ℕ) : ℝ) ^ f i y) * P := hnum
      _ ≤ (r : ℝ) ^ (Fintype.card ι * r) * (∏ i, ∏ y, ((T i y : ℕ) : ℝ) ^ f i y)
          * ∏ y, w y ^ (∑ i, f i y) := by
        rw [mul_comm r]
        exact mul_le_mul_of_nonneg_left hP (mul_nonneg hr0 hT0)
      _ ≤ _ := kb
  exact le_of_mul_le_mul_left key hff

end Outerplanar.Full
