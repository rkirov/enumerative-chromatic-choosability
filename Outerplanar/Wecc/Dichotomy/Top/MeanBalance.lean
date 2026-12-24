/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Top.Dens

/-!
# One-site balancing from average deviations

Section 3 of `LogTopological.md`. The row estimate uses the actual pin marginal,
which may have dependent coordinates. The column estimate is uniform in the pins.

Argument and formalization by Codex.
-/

namespace Outerplanar.Wecc.Dichotomy

open Finset
open scoped BigOperators

/-- Here `i` is the site label and `x` is the entire vector of pins. The density
`ν` is relative to uniform. Only its nonnegativity and the displayed moments
are needed. -/
theorem mean_balance {A X : Type*} [Fintype A] [Nonempty A] [Fintype X]
    {s : A → ℝ} {K : A → X → ℝ} {ν I : X → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hs1 : 𝔼 i, s i = 1)
    (hK : ∀ i x, 0 ≤ K i x) (hν : ∀ x, 0 ≤ ν x)
    (hI : ∀ x, I x = 𝔼 i, s i * K i x) (hpos : ∀ x, 0 < I x)
    (hbal : ∀ i, (𝔼 x, ν x * (s i * K i x / I x)) = 1)
    (hrow : ∀ i, |(𝔼 x, ν x * K i x) - 1| ≤ 1/64)
    (hcol : ∀ x, (𝔼 i, |K i x - 1|) ≤ 1/64) :
    (∀ i, 1/2 ≤ s i ∧ s i ≤ 2) ∧ (∀ x, |I x - 1| ≤ 1/32) := by
  obtain ⟨m, -, hm⟩ := exists_max_image univ s univ_nonempty
  have hc (x : X) : |I x - 1| ≤ s m * (1/64) := by
    have he : I x - 1 = 𝔼 i, s i * (K i x - 1) := by
      simp only [mul_sub, mul_one, expect_sub_distrib, hs1, hI]
    rw [he]
    refine (abs_expect_le _ _).trans ?_
    calc
      _ ≤ 𝔼 i, s m * |K i x - 1| := expect_le_expect fun i _ => by
        rw [abs_mul, abs_of_nonneg (hs i)]
        exact mul_le_mul_of_nonneg_right (hm i (mem_univ i)) (abs_nonneg _)
      _ ≤ _ := by rw [← mul_expect]; exact mul_le_mul_of_nonneg_left (hcol x) (hs m)
  let p := fun i x => ν x * (s i * K i x / I x)
  have hp (i : A) (x : X) : 0 ≤ p i x :=
    mul_nonneg (hν x) (div_nonneg (mul_nonneg (hs i) (hK i x)) (hpos x).le)
  have he (i : A) : (𝔼 x, p i x * I x) = s i * (𝔼 x, ν x * K i x) := by
    rw [mul_expect]
    refine expect_congr rfl fun x _ => ?_
    unfold p
    rw [mul_assoc, div_mul_cancel₀ _ (hpos x).ne']
    ring
  have hb (i : A) : (𝔼 x, p i x) = 1 := hbal i
  have hm2 : s m ≤ 2 := by
    have hu : (𝔼 x, p m x * I x) ≤ 𝔼 x, p m x * (1 + s m * (1/64)) :=
      expect_le_expect fun x _ => mul_le_mul_of_nonneg_left
        (by linarith only [(abs_le.mp (hc x)).2]) (hp m x)
    rw [he, ← expect_mul, hb] at hu
    nlinarith only [hu, mul_le_mul_of_nonneg_left (abs_le.mp (hrow m)).1 (hs m)]
  have hi (x : X) : |I x - 1| ≤ 1/32 := (hc x).trans (by linarith)
  refine ⟨fun i => ⟨?_, (hm i (mem_univ i)).trans hm2⟩, hi⟩
  have hl : (𝔼 x, p i x * (1 - 1/32)) ≤ 𝔼 x, p i x * I x :=
    expect_le_expect fun x _ => mul_le_mul_of_nonneg_left
      (by linarith only [(abs_le.mp (hi x)).1]) (hp i x)
  rw [he, ← expect_mul, hb] at hl
  nlinarith only [hl, mul_le_mul_of_nonneg_left (abs_le.mp (hrow i)).2 (hs i)]

end Outerplanar.Wecc.Dichotomy
