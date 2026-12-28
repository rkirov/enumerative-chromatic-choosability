/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Scalar certificates for seven-colour vertex removal

The interval argument of §5 in `Outerplanar/Wecc/VertexRemovalSeven.md`. Each branch has
a concave derivative. The two nearby test points bracket its first stationary point.
-/

namespace Outerplanar.Wecc.VertexRemoval.Seven

open Set

/-- Reduce nonnegativity on `(0,R]` to tests at `r`, `s` and `R`. The derivative may turn
negative again to the right of `s`. -/
theorem nonneg_of_concave_deriv {J g : ℝ → ℝ} {r s R : ℝ}
    (hJ : ∀ x ∈ Ioc 0 R, HasDerivAt J (g x) x)
    (hg : ConcaveOn ℝ (Ioc 0 R) g)
    (hr : 0 < r) (hrs : r < s) (hs : s ≤ R)
    (hgr : g r ≤ 0) (hgs : 0 ≤ g s)
    (hleft : 0 ≤ J r + g r * (s - r)) (hright : 0 ≤ J R)
    {x : ℝ} (hx : x ∈ Ioc 0 R) : 0 ≤ J x := by
  have rmem : r ∈ Ioc 0 R := ⟨hr, hrs.le.trans hs⟩
  have smem : s ∈ Ioc 0 R := ⟨hr.trans hrs, hs⟩
  have mvt : ∀ {a b : ℝ}, 0 < a → a < b → b ≤ R →
      ∃ c ∈ Ioo a b, g c * (b - a) = J b - J a := by
    intro a b ha hab hb
    have h : ∀ y ∈ Icc a b, HasDerivAt J (g y) y :=
      fun y hy => hJ y ⟨ha.trans_le hy.1, hy.2.trans hb⟩
    obtain ⟨c, hc, eq⟩ := exists_hasDerivAt_eq_slope J g hab
      (fun y hy => (h y hy).continuousAt.continuousWithinAt)
      (fun y hy => h y (Ioo_subset_Icc_self hy))
    exact ⟨c, hc, (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp eq⟩
  have hmid : ∀ y ∈ Icc r s, 0 ≤ J y := by
    intro y hy
    rcases hy.1.eq_or_lt with h | h
    · rw [← h]
      linarith [mul_nonpos_of_nonpos_of_nonneg hgr (sub_nonneg.mpr hrs.le)]
    obtain ⟨c, hc, eq⟩ := mvt hr h (hy.2.trans hs)
    have hgc : g r ≤ g c := by
      by_cases hcs : g c ≤ g s
      · exact hg.left_le_of_le_right'' rmem smem hc.1.le (hc.2.trans_le hy.2) hcs
      · exact hgr.trans (hgs.trans (le_of_not_ge hcs))
    linarith [mul_le_mul_of_nonneg_right hgc (sub_nonneg.mpr h.le),
      mul_le_mul_of_nonpos_left (sub_le_sub_right hy.2 r) hgr]
  rcases lt_or_ge x r with h | h
  · obtain ⟨c, hc, eq⟩ := mvt hx.1 h rmem.2
    have hgc := hg.left_le_of_le_right'' ⟨hx.1.trans hc.1, hc.2.le.trans rmem.2⟩
      smem hc.2.le hrs (hgr.trans hgs)
    linarith [hmid r ⟨le_rfl, hrs.le⟩,
      mul_nonpos_of_nonpos_of_nonneg (hgc.trans hgr) (sub_nonneg.mpr h.le)]
  rcases le_or_gt x s with hxs | hsx
  · exact hmid x ⟨h, hxs⟩
  rcases hx.2.eq_or_lt with hxr | hxr
  · exact hxr.symm ▸ hright
  obtain ⟨c, hc, eqc⟩ := mvt smem.1 hsx hx.2
  rcases le_or_gt 0 (g c) with hgc | hgc
  · linarith [hmid s ⟨hrs.le, le_rfl⟩,
      mul_nonneg hgc (sub_nonneg.mpr hsx.le)]
  obtain ⟨d, hd, eqd⟩ := mvt hx.1 hxr le_rfl
  have hgd := hg.right_le_of_le_left'' smem ⟨hx.1.trans hd.1, hd.2.le⟩
    hc.1 (hc.2.trans hd.1).le (hgc.le.trans hgs)
  linarith [mul_nonpos_of_nonpos_of_nonneg (hgd.trans hgc.le) (sub_nonneg.mpr hxr.le)]

private theorem convex_ratio {R c : ℝ} {f : ℝ → ℝ} (hc : 0 ≤ c)
    (hp : ∀ x ∈ Ioc 0 R, 0 < f x)
    (haff : ∀ x y a b : ℝ, a + b = 1 → f (a * x + b * y) = a * f x + b * f y) :
    ConvexOn ℝ (Ioc 0 R) (fun x => c / f x) := by
  refine ⟨convex_Ioc 0 R, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := hp _ (convex_Ioc (𝕜 := ℝ) 0 R hx hy ha hb hab)
  simp only [smul_eq_mul, haff x y a b hab] at h ⊢
  have hx' := hp x hx
  have hy' := hp y hy
  field_simp
  have hsq : 0 ≤ a * b * c * (f x - f y) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg ha hb) hc) (sq_nonneg _)
  linear_combination hsq - (a + b + 1) * c * f x * f y * hab

open Real

/-- Normal form of one branch after expanding the logarithms. The constant `k` can
include logarithms of rationals as well as the allowed loss in the table. -/
noncomputable def branch (A B C D E a k x : ℝ) : ℝ :=
  A * x - B * log x + C * log (1 - 3 * x) + D * log (1 - 2 * x) + E * log (a - x) + k

noncomputable def slope (A B C D E a x : ℝ) : ℝ :=
  A - B / x - 3 * C / (1 - 3 * x) - 2 * D / (1 - 2 * x) - E / (a - x)

/-- Certificate for any of the 29 scalar tests. The last four inequalities are the
rational slope and logarithmic endpoint checks. -/
theorem branch_nonneg {A B C D E a k r s R : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hR : 3 * R < 1) (ha : R < a)
    (hr : 0 < r) (hrs : r < s) (hs : s ≤ R)
    (hgr : slope A B C D E a r ≤ 0) (hgs : 0 ≤ slope A B C D E a s)
    (hleft : 0 ≤ branch A B C D E a k r + slope A B C D E a r * (s - r))
    (hright : 0 ≤ branch A B C D E a k R)
    {x : ℝ} (hx : x ∈ Ioc 0 R) : 0 ≤ branch A B C D E a k x := by
  have p3 : ∀ y ∈ Ioc 0 R, 0 < 1 - 3 * y := fun y hy => by linarith [hy.2]
  have p2 : ∀ y ∈ Ioc 0 R, 0 < 1 - 2 * y := fun y hy => by linarith [hy.2]
  have pa : ∀ y ∈ Ioc 0 R, 0 < a - y := fun y hy => by linarith [hy.2]
  refine nonneg_of_concave_deriv ?_ ?_ hr hrs hs hgr hgs hleft hright hx
  · intro y hy
    have dy := hasDerivAt_id' y
    have d1 := (dy.log hy.1.ne').const_mul B
    have d3 := ((((dy.const_mul 3).const_sub 1).log (p3 y hy).ne').const_mul C)
    have d2 := ((((dy.const_mul 2).const_sub 1).log (p2 y hy).ne').const_mul D)
    have da := (((dy.const_sub a).log (pa y hy).ne').const_mul E)
    convert (((((dy.const_mul A).sub d1).add d3).add d2).add da).add_const k using 1
    · rfl
    unfold slope
    ring
  · have h₁ := convex_ratio (f := fun x => x) hB (R := R) (fun _ h => h.1)
      (fun _ _ _ _ _ => rfl)
    have h₃ := convex_ratio (show 0 ≤ 3 * C by positivity) p3
      (fun x y u v huv => by linear_combination -huv)
    have h₂ := convex_ratio (show 0 ≤ 2 * D by positivity) p2
      (fun x y u v huv => by linear_combination -huv)
    have h₄ := convex_ratio hE pa (fun x y u v huv => by linear_combination -a * huv)
    exact ((((concaveOn_const A (convex_Ioc 0 R)).sub h₁).sub h₃).sub h₂).sub h₄

end Outerplanar.Wecc.VertexRemoval.Seven
