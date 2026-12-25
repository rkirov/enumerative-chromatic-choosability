/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Top.Dens

/-!
# Final estimates for the proposed linear ordinary-minor threshold

The local cluster estimates of `LinearMinor.md` are hypotheses of the
absorption lemma. The second estimate bounds one derivative contribution
even at a hard zero of the retained edge. No graph theorem is claimed here.
-/

namespace Outerplanar.Wecc.Dichotomy.PairBudget

open Finset
open scoped BigOperators

/-- Absorb the two rows of the local comparison, uniformly in tree depth.
D is already divided by the square of the alphabet size. -/
theorem absorb {U V D A ε : ℝ}
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hd : 0 ≤ D) (ha : 1 ≤ A)
    (he : 0 ≤ ε) (hsmall : 8 * A * ε ≤ 1)
    (hfield : V ≤ ε * D + A * U + ε * V)
    (hpair : U ≤ ε * (D + U + V)) :
    U ≤ 2 * ε * D ∧ U + V ≤ 8 * A * ε * D := by
  have hε : ε ≤ 1/8 := by nlinarith
  have hV : V ≤ 2 * (ε * D + A * U) := by
    linarith only [hfield, mul_le_mul_of_nonneg_right hε hv, hv]
  have hU : U ≤ 2 * ε * D := by
    linarith only [hpair, mul_le_mul_of_nonneg_left hV he,
      mul_le_mul_of_nonneg_right hsmall hu, mul_le_mul_of_nonneg_right hε hu,
      mul_le_mul_of_nonneg_right hε (mul_nonneg he hd), hu]
  refine ⟨hU, ?_⟩
  linarith only [hU, hV, mul_le_mul_of_nonneg_left hU (show 0 ≤ A by linarith),
    mul_le_mul_of_nonneg_right ha (mul_nonneg he hd)]

variable {X : Type*} [Fintype X]

/-- An absolute mean estimate for a test function bounded by one. -/
lemma test_le (f w v : X → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    |(𝔼 x, f x * w x) - (𝔼 x, f x * v x)| ≤ 𝔼 x, |w x - v x| := by
  rw [← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le_expect fun x _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hf x).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (hf x).2

/-- A ratio with the original normalization, without dividing by the edge factor. -/
theorem ratio_le (M P w v : X → ℝ) (hM : ∀ x, M x ∈ Set.Icc (0 : ℝ) 1)
    (hP : ∀ x, P x ∈ Set.Icc (0 : ℝ) 1)
    (hw : 1/2 ≤ 𝔼 x, P x * w x) (hv : 1/2 ≤ 𝔼 x, P x * v x)
    (hn : |𝔼 x, M x * v x| ≤ 2) :
    |(𝔼 x, M x * w x) / (𝔼 x, P x * w x) -
      (𝔼 x, M x * v x) / (𝔼 x, P x * v x)| ≤ 10 * (𝔼 x, |w x - v x|) := by
  have aux (a b c d s : ℝ) (hc : 1/2 ≤ c) (hd : 1/2 ≤ d) (hb : |b| ≤ 2)
      (hab : |a-b| ≤ s) (hcd : |c-d| ≤ s) : |a/c - b/d| ≤ 10*s := by
    have cp : 0 < c := by linarith
    have dp : 0 < d := by linarith
    have hs : 0 ≤ s := (abs_nonneg _).trans hab
    have h1 : |(a-b)/c| ≤ 2*s := by
      rw [abs_div, abs_of_pos cp, div_le_iff₀ cp]
      nlinarith
    have h2 : |b*(c-d)/(c*d)| ≤ 8*s := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos cp dp), div_le_iff₀ (mul_pos cp dp)]
      have hq : 1/4 ≤ c*d := by nlinarith
      linarith only [mul_le_mul hb hcd (abs_nonneg _) (by norm_num),
        mul_le_mul_of_nonneg_left hq hs]
    rw [show a/c-b/d = (a-b)/c - b*(c-d)/(c*d) by field_simp; ring]
    exact (abs_sub _ _).trans (by linarith)
  exact aux _ _ _ _ _ hw hv hn (test_le M w v hM) (test_le P w v hP)

end Outerplanar.Wecc.Dichotomy.PairBudget

#print axioms Outerplanar.Wecc.Dichotomy.PairBudget.absorb
#print axioms Outerplanar.Wecc.Dichotomy.PairBudget.ratio_le
