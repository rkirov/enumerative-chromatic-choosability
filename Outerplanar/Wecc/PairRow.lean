/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.PathCoupling
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The pair-row inequality for `k ≥ 6`

`PRHyp k s t` (`Outerplanar/Wecc/PathCoupling.lean`) asks for an H1 plan and an H2 plan whose
entropies sum to at least twice that of the constant plan. For `k ≥ 6` the one-parameter plans
of the note with `α = t / 2`, `β = s / 2` do it on the box `[0.89, 1.5625] × [0.95, 1.25]`,
which contains `I_k × [tLo k, ρ]` for every `k ≥ 6`.

* `prHyp_of_gen` — `PRHyp` from two symmetric plans (`genPlan`);
* `negMulLog_sub_ge` — the tangent bound `ent b - ent a ≥ (a - b) (1 + log b)`;
* `prHyp_big` — the one-parameter plans on the box, for `k ≥ 6`; the margin is bounded by
  tangent-line estimates of `ent` and `log`, which leave a rational inequality in `(s, t)` with
  `1 / (k - 2) ≤ 1 / 4` (slack about `0.59`).

## Provenance

`ai_research_notes/k24free/FABLE_SI_PATHS.md`, §5.1–§5.2 (the plan families and the hand proof
for `k ≥ 12`), refereed in `ai_research_notes/k24free/REFEREE_SI_PATHS.md` (§5b). The extension
of the hand proof down to `k = 6`, on the smaller parameter box used for theta graphs, is new
here (Claude, 2026-12-14): the same estimates, with `log x ≤ x - 1` and `log x ≥ 1 - 1 / x` in
place of the note's numerical logarithms.

Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc

open Finset Real

/-- `PRHyp` from two symmetric plans. -/
theorem prHyp_of_gen {k : ℕ} {s t A p E D q u v w A' B' p' D' q' u' v' w' : ℝ}
    (h1 : PlanOK k s t (genPlan A 0 p E D q u v w))
    (h2 : PlanOK k s t (genPlan A' B' p' 0 D' q' u' v' w'))
    (he : 2 * entC k s t ≤ planEnt k (genPlan A 0 p E D q u v w)
      + planEnt k (genPlan A' B' p' 0 D' q' u' v' w')) : PRHyp k s t := by
  refine ⟨_, _, h1, by simp [genPlan], fun i hi _ => ?_, h2, by simp [genPlan], fun i hi _ => ?_,
    he⟩
  · simp [genPlan, show i ≠ 0 by omega, show i ≠ 1 by omega]
  · simp [genPlan, show i ≠ 0 by omega, show i ≠ 1 by omega]

/-- The tangent bound for `ent = negMulLog` at `b`. -/
theorem negMulLog_sub_ge {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a - b) * (1 + Real.log b) ≤ negMulLog b - negMulLog a := by
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at h
  have h2 : a * (Real.log b - Real.log a) ≤ a * (b / a - 1) := mul_le_mul_of_nonneg_left h ha.le
  have e : a * (b / a - 1) = b - a := by field_simp
  rw [e] at h2
  simp only [negMulLog]
  nlinarith

theorem negMulLog_ge_mul_one_sub {x : ℝ} (hx : 0 ≤ x) : x * (1 - x) ≤ negMulLog x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]; simp
  · have := Real.log_le_sub_one_of_pos h
    simp only [negMulLog]
    nlinarith

theorem negMulLog_ge_neg {x : ℝ} (hx : 0 < x) : -(x * (x - 1)) ≤ negMulLog x := by
  have := Real.log_le_sub_one_of_pos hx
  simp only [negMulLog]
  nlinarith

theorem log_ge_one_sub_inv {x : ℝ} (hx : 0 < x) : 1 - 1 / x ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  rw [one_div]
  linarith

/-- The rational inequality left after the estimates (at `1 / (k - 2) = 1 / 4`). -/
theorem big_poly {s t : ℝ} (hs1 : 89 / 100 ≤ s) (hs2 : s ≤ 25 / 16) (ht1 : 95 / 100 ≤ t)
    (ht2 : t ≤ 5 / 4) :
    0 ≤ (s + t) * (6931 / 10000) - (s - t / 2) * (s - 1) - (s - t / 2) ^ 2 / 2 + (t - s / 2)
      - (t - s / 2) / (s - (t - s / 2) / 4) - (t - s / 2) ^ 2 / 4 := by
  have hd : 0 < s - (t - s / 2) / 4 := by linarith
  rw [← sub_nonneg]
  have key : 0 ≤ ((s + t) * (6931 / 10000) - (s - t / 2) * (s - 1) - (s - t / 2) ^ 2 / 2
      + (t - s / 2) - (t - s / 2) ^ 2 / 4) * (s - (t - s / 2) / 4) - (t - s / 2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr hs2),
      mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr ht2),
      mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr ht1),
      mul_nonneg (sub_nonneg.mpr hs2) (sub_nonneg.mpr ht2),
      mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr ht2),
      mul_nonneg (sub_nonneg.mpr hs2) (sub_nonneg.mpr ht1)]
  have : (t - s / 2) / (s - (t - s / 2) / 4) ≤ (s + t) * (6931 / 10000) - (s - t / 2) * (s - 1)
      - (s - t / 2) ^ 2 / 2 + (t - s / 2) - (t - s / 2) ^ 2 / 4 := by
    rw [div_le_iff₀ hd]; linarith
  linarith

/-- **The pair-row inequality for `k ≥ 6`** on the box `[0.89, 1.5625] × [0.95, 1.25]`. -/
theorem prHyp_big {k : ℕ} (hk : 6 ≤ k) {s t : ℝ} (hs1 : 89 / 100 ≤ s) (hs2 : s ≤ 25 / 16)
    (ht1 : 95 / 100 ≤ t) (ht2 : t ≤ 5 / 4) : PRHyp k s t := by
  have hk' : (6 : ℝ) ≤ k := by exact_mod_cast hk
  have hc : (4 : ℝ) ≤ (k : ℝ) - 2 := by linarith
  have hc0 : (k : ℝ) - 2 ≠ 0 := by linarith
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = s - t / 2 := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = t - s / 2 := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = μ / ((k : ℝ) - 2) := ⟨_, rfl⟩
  obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = ν / ((k : ℝ) - 2) := ⟨_, rfl⟩
  have hcε : ((k : ℝ) - 2) * ε = μ := by rw [hε]; exact mul_div_cancel₀ _ hc0
  have hcε' : ((k : ℝ) - 2) * ε' = ν := by rw [hε']; exact mul_div_cancel₀ _ hc0
  have hμ0 : 0 ≤ μ := by rw [hμ]; linarith
  have hν0 : 0 ≤ ν := by rw [hν]; linarith
  have hε0 : 0 ≤ ε := by rw [hε]; exact div_nonneg hμ0 (by linarith)
  have hε'0 : 0 ≤ ε' := by rw [hε']; exact div_nonneg hν0 (by linarith)
  have hεμ : ε ≤ μ / 4 := by
    rw [hε]; exact div_le_div_of_nonneg_left hμ0 (by norm_num) hc
  have hε'ν : ε' ≤ ν / 4 := by
    rw [hε']; exact div_le_div_of_nonneg_left hν0 (by norm_num) hc
  have hε1 : ε < 1 := by rw [hμ] at hεμ; linarith
  have hε's : ε' < s := by rw [hν] at hε'ν; linarith
  have hk2 : 2 ≤ k := by omega
  have hP1 := genPlan_ok (k := k) (s := s) (t := t) hk2 (a00 := t / 2) (a01 := 0) (a0j := s + ε)
    (a10 := t / 2) (a11 := s) (a1j := 1 - ε) (ai0 := t) (ai1 := 1) (aij := 1)
    (by linarith) le_rfl (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    zero_le_one zero_le_one
    (by linear_combination hcε + hμ) (by linear_combination -hcε - hμ) (by ring) (by ring)
    (by ring) (by ring)
  have hP2 := genPlan_ok (k := k) (s := s) (t := t) hk2 (a00 := t) (a01 := s / 2) (a0j := s - ε')
    (a10 := 0) (a11 := s / 2) (a1j := 1 + ε') (ai0 := t) (ai1 := 1) (aij := 1)
    (by linarith) (by linarith) (by linarith) le_rfl (by linarith) (by linarith) (by linarith)
    zero_le_one zero_le_one
    (by linear_combination -hcε' - hν) (by linear_combination hcε' + hν) (by ring) (by ring)
    (by ring) (by ring)
  refine prHyp_of_gen hP1 hP2 ?_
  rw [genPlan_ent hk2, genPlan_ent hk2, entC]
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  -- the estimates
  have F3 := negMulLog_sub_ge (a := s) (b := s + ε) hs0 (by linarith)
  have F5 := negMulLog_sub_ge (a := s) (b := s - ε') hs0 (by linarith)
  have F4 := negMulLog_ge_mul_one_sub (x := 1 - ε) (by linarith)
  have F6 := negMulLog_ge_neg (x := 1 + ε') (by linarith)
  have F7 := Real.log_le_sub_one_of_pos (show 0 < s + ε by linarith)
  have F8 := log_ge_one_sub_inv (show 0 < s - ε' by linarith)
  have F9 := Real.log_two_gt_d9
  have hT2 : negMulLog (t / 2) = t / 2 * Real.log 2 + negMulLog t / 2 := by
    simp only [negMulLog]; rw [Real.log_div ht0.ne' two_ne_zero]; ring
  have hS2 : negMulLog (s / 2) = s / 2 * Real.log 2 + negMulLog s / 2 := by
    simp only [negMulLog]; rw [Real.log_div hs0.ne' two_ne_zero]; ring
  rw [hT2, hS2, negMulLog_zero, negMulLog_one]
  -- multiply the estimates by `k - 2`
  have hc0' : (0 : ℝ) ≤ (k : ℝ) - 2 := by linarith
  have G3 := mul_le_mul_of_nonneg_left F3 hc0'
  have G5 := mul_le_mul_of_nonneg_left F5 hc0'
  have G4 := mul_le_mul_of_nonneg_left F4 hc0'
  have G6 := mul_le_mul_of_nonneg_left F6 hc0'
  have G7 := mul_le_mul_of_nonneg_left F7 hμ0
  have G8 := mul_le_mul_of_nonneg_left F8 hν0
  have e3 : ((k : ℝ) - 2) * ((s - (s + ε)) * (1 + Real.log (s + ε)))
      = -μ * (1 + Real.log (s + ε)) := by rw [← hcε]; ring
  have e5 : ((k : ℝ) - 2) * ((s - (s - ε')) * (1 + Real.log (s - ε')))
      = ν * (1 + Real.log (s - ε')) := by rw [← hcε']; ring
  have e4 : ((k : ℝ) - 2) * ((1 - ε) * (1 - (1 - ε))) = μ * (1 - ε) := by rw [← hcε]; ring
  have e6 : ((k : ℝ) - 2) * -((1 + ε') * (1 + ε' - 1)) = -(ν * (1 + ε')) := by rw [← hcε']; ring
  rw [e3] at G3
  rw [e5] at G5
  rw [e4] at G4
  rw [e6] at G6
  -- the rational inequality
  have hpoly := big_poly hs1 hs2 ht1 ht2
  rw [← hμ, ← hν] at hpoly
  have hd : 0 < s - ν / 4 := by rw [hν]; linarith
  have hinv : ν / (s - ε') ≤ ν / (s - ν / 4) :=
    div_le_div_of_nonneg_left hν0 hd (by linarith)
  have hm1 : μ * ε ≤ μ * (μ / 4) := mul_le_mul_of_nonneg_left hεμ hμ0
  have hm2 : ν * ε' ≤ ν * (ν / 4) := mul_le_mul_of_nonneg_left hε'ν hν0
  have hL2 : (s + t) * (6931 / 10000) ≤ (s + t) * Real.log 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hinv' : ν * (1 - 1 / (s - ε')) = ν - ν / (s - ε') := by ring
  rw [hinv'] at G8
  nlinarith

end Outerplanar.Wecc
