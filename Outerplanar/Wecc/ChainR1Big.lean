/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.ChainR1Block
import Outerplanar.Wecc.ChainCH
import Outerplanar.Wecc.PairRowSmall

/-!
# (R1) for `k ≥ 12`

For `k ≥ 12`, `𝔻_k ⊆ [11/13, 11/9]` and `[t₂, ρ] ⊆ [99/100, 11/10]`. There:

* H1: the one-parameter plan with `x(0,0) = t/2`, as in `prHyp_big`, alone beats `x_C`;
* H2: the one-parameter plan with `x(0,1) = s/2` alone beats `x_C`;
* H3⁻: the block plan of `ChainR1Block.lean` with `a = b = 5(s+t)/8`, one rectangle certificate.

Main result: `r1Hyp_big`.

## Provenance

`ai_research_notes/k24free/FABLE_CHAINS.md`, §3.3 (Proposition R1, case `k ≥ 12`), refereed CORRECT
in `ai_research_notes/k24free/REFEREE_CHAINS.md`. The paper bounds `2 s log s + 2 t log t` by its
corner value on four strips; here a tangent line and one rectangle suffice (Claude).

Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc

open Finset Real

theorem range_twelve {k : ℕ} (hk : 12 ≤ k) {s t : ℝ} (hs : s ∈ DK k)
    (ht : t ∈ Set.Icc (tLo k) (rho k)) :
    11 / 13 ≤ s ∧ s ≤ 11 / 9 ∧ 99 / 100 ≤ t ∧ t ≤ 11 / 10 := by
  have hk' : (12 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hs1, hs2⟩ := hs
  obtain ⟨ht1, ht2⟩ := ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ hs1
    rw [dLo, le_div_iff₀ (by linarith)]; linarith
  · refine hs2.trans ?_
    rw [sStar, div_le_iff₀ (by linarith)]; linarith
  · refine le_trans ?_ ht1
    rw [tLo_eq, le_div_iff₀ (by nlinarith)]; nlinarith
  · refine ht2.trans ?_
    rw [rho, div_le_iff₀ (by linarith)]; linarith

theorem genPlan_diag {a00 a01 a0j a10 a11 a1j ai0 ai1 aij : ℝ} {i : ℕ} (hi : 2 ≤ i) :
    genPlan a00 a01 a0j a10 a11 a1j ai0 ai1 aij i i = 0 := by
  simp [genPlan, show i ≠ 0 by omega, show i ≠ 1 by omega]

theorem h1_poly {s t : ℝ} (hs1 : 11 / 13 ≤ s) (hs2 : s ≤ 11 / 9) (ht1 : 99 / 100 ≤ t)
    (ht2 : t ≤ 11 / 10) :
    0 ≤ t * (6931 / 10000) - (s - t / 2) * (s - 1) - (s - t / 2) ^ 2 / 5 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr hs2),
    mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr ht2),
    mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr ht1),
    mul_nonneg (sub_nonneg.mpr hs2) (sub_nonneg.mpr ht2),
    mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr ht2),
    mul_nonneg (sub_nonneg.mpr hs2) (sub_nonneg.mpr ht1)]

theorem h2_poly {s t : ℝ} (hs1 : 11 / 13 ≤ s) (hs2 : s ≤ 11 / 9) (ht1 : 99 / 100 ≤ t)
    (ht2 : t ≤ 11 / 10) :
    0 ≤ (s * (6931 / 10000) + (t - s / 2) - (t - s / 2) ^ 2 / 10) * (s - (t - s / 2) / 10)
      - (t - s / 2) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr hs2),
    mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr ht2),
    mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr ht1),
    mul_nonneg (sub_nonneg.mpr hs2) (sub_nonneg.mpr ht2),
    mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr ht2),
    mul_nonneg (sub_nonneg.mpr hs2) (sub_nonneg.mpr ht1)]

/-- **H1 for `k ≥ 12`.** -/
theorem r1_h1_big {k : ℕ} (hk : 12 ≤ k) {s t : ℝ} (hs1 : 11 / 13 ≤ s) (hs2 : s ≤ 11 / 9)
    (ht1 : 99 / 100 ≤ t) (ht2 : t ≤ 11 / 10) :
    ∃ x : ℕ → ℕ → ℝ, PlanOK k s t x ∧ x 0 1 = 0 ∧ (∀ i, 2 ≤ i → i < k → x i i = 0) ∧
      entC k s t ≤ planEnt k x := by
  have hk' : (12 : ℝ) ≤ k := by exact_mod_cast hk
  have hc : (10 : ℝ) ≤ (k : ℝ) - 2 := by linarith
  have hc0 : (k : ℝ) - 2 ≠ 0 := by linarith
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = s - t / 2 := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = μ / ((k : ℝ) - 2) := ⟨_, rfl⟩
  have hcε : ((k : ℝ) - 2) * ε = μ := by rw [hε]; exact mul_div_cancel₀ _ hc0
  have hμ0 : 0 ≤ μ := by rw [hμ]; linarith
  have hε0 : 0 ≤ ε := by rw [hε]; exact div_nonneg hμ0 (by linarith)
  have hεμ : ε ≤ μ / 10 := by
    rw [hε]; exact div_le_div_of_nonneg_left hμ0 (by norm_num) hc
  have hε1 : ε < 1 := by rw [hμ] at hεμ; linarith
  have hk2 : 2 ≤ k := by omega
  have hP1 := genPlan_ok (k := k) (s := s) (t := t) hk2 (a00 := t / 2) (a01 := 0) (a0j := s + ε)
    (a10 := t / 2) (a11 := s) (a1j := 1 - ε) (ai0 := t) (ai1 := 1) (aij := 1)
    (by linarith) le_rfl (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    zero_le_one zero_le_one
    (by linear_combination hcε + hμ) (by linear_combination -hcε - hμ) (by ring) (by ring)
    (by ring) (by ring)
  refine ⟨_, hP1, by simp [genPlan], fun i hi _ => genPlan_diag hi, ?_⟩
  rw [genPlan_ent hk2, entC]
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have F3 := negMulLog_sub_ge (a := s) (b := s + ε) hs0 (by linarith)
  have F4 := negMulLog_ge_mul_one_sub (x := 1 - ε) (by linarith)
  have F7 := Real.log_le_sub_one_of_pos (show 0 < s + ε by linarith)
  have F9 := Real.log_two_gt_d9
  have hT2 : negMulLog (t / 2) = t / 2 * Real.log 2 + negMulLog t / 2 := by
    simp only [negMulLog]; rw [Real.log_div ht0.ne' two_ne_zero]; ring
  rw [hT2, negMulLog_zero, negMulLog_one]
  have hc0' : (0 : ℝ) ≤ (k : ℝ) - 2 := by linarith
  have G3 := mul_le_mul_of_nonneg_left F3 hc0'
  have G4 := mul_le_mul_of_nonneg_left F4 hc0'
  have G7 := mul_le_mul_of_nonneg_left F7 hμ0
  have e3 : ((k : ℝ) - 2) * ((s - (s + ε)) * (1 + Real.log (s + ε)))
      = -μ * (1 + Real.log (s + ε)) := by rw [← hcε]; ring
  have e4 : ((k : ℝ) - 2) * ((1 - ε) * (1 - (1 - ε))) = μ * (1 - ε) := by rw [← hcε]; ring
  rw [e3] at G3
  rw [e4] at G4
  have hpoly := h1_poly hs1 hs2 ht1 ht2
  rw [← hμ] at hpoly
  have hm1 : μ * ε ≤ μ * (μ / 10) := mul_le_mul_of_nonneg_left hεμ hμ0
  have hL2 : t * (6931 / 10000) ≤ t * Real.log 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith

/-- **H2 for `k ≥ 12`.** -/
theorem r1_h2_big {k : ℕ} (hk : 12 ≤ k) {s t : ℝ} (hs1 : 11 / 13 ≤ s) (hs2 : s ≤ 11 / 9)
    (ht1 : 99 / 100 ≤ t) (ht2 : t ≤ 11 / 10) :
    ∃ x : ℕ → ℕ → ℝ, PlanOK k s t x ∧ x 1 0 = 0 ∧ (∀ i, 2 ≤ i → i < k → x i i = 0) ∧
      entC k s t ≤ planEnt k x := by
  have hk' : (12 : ℝ) ≤ k := by exact_mod_cast hk
  have hc : (10 : ℝ) ≤ (k : ℝ) - 2 := by linarith
  have hc0 : (k : ℝ) - 2 ≠ 0 := by linarith
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = t - s / 2 := ⟨_, rfl⟩
  obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = ν / ((k : ℝ) - 2) := ⟨_, rfl⟩
  have hcε' : ((k : ℝ) - 2) * ε' = ν := by rw [hε']; exact mul_div_cancel₀ _ hc0
  have hν0 : 0 ≤ ν := by rw [hν]; linarith
  have hε'0 : 0 ≤ ε' := by rw [hε']; exact div_nonneg hν0 (by linarith)
  have hε'ν : ε' ≤ ν / 10 := by
    rw [hε']; exact div_le_div_of_nonneg_left hν0 (by norm_num) hc
  have hε's : ε' < s := by rw [hν] at hε'ν; linarith
  have hk2 : 2 ≤ k := by omega
  have hP2 := genPlan_ok (k := k) (s := s) (t := t) hk2 (a00 := t) (a01 := s / 2) (a0j := s - ε')
    (a10 := 0) (a11 := s / 2) (a1j := 1 + ε') (ai0 := t) (ai1 := 1) (aij := 1)
    (by linarith) (by linarith) (by linarith) le_rfl (by linarith) (by linarith) (by linarith)
    zero_le_one zero_le_one
    (by linear_combination -hcε' - hν) (by linear_combination hcε' + hν) (by ring) (by ring)
    (by ring) (by ring)
  refine ⟨_, hP2, by simp [genPlan], fun i hi _ => genPlan_diag hi, ?_⟩
  rw [genPlan_ent hk2, entC]
  have hs0 : 0 < s := by linarith
  have F5 := negMulLog_sub_ge (a := s) (b := s - ε') hs0 (by linarith)
  have F6 := negMulLog_ge_neg (x := 1 + ε') (by linarith)
  have F8 := log_ge_one_sub_inv (show 0 < s - ε' by linarith)
  have F9 := Real.log_two_gt_d9
  have hS2 : negMulLog (s / 2) = s / 2 * Real.log 2 + negMulLog s / 2 := by
    simp only [negMulLog]; rw [Real.log_div hs0.ne' two_ne_zero]; ring
  rw [hS2, negMulLog_zero, negMulLog_one]
  have hc0' : (0 : ℝ) ≤ (k : ℝ) - 2 := by linarith
  have G5 := mul_le_mul_of_nonneg_left F5 hc0'
  have G6 := mul_le_mul_of_nonneg_left F6 hc0'
  have G8 := mul_le_mul_of_nonneg_left F8 hν0
  have e5 : ((k : ℝ) - 2) * ((s - (s - ε')) * (1 + Real.log (s - ε')))
      = ν * (1 + Real.log (s - ε')) := by rw [← hcε']; ring
  have e6 : ((k : ℝ) - 2) * -((1 + ε') * (1 + ε' - 1)) = -(ν * (1 + ε')) := by rw [← hcε']; ring
  rw [e5] at G5
  rw [e6] at G6
  have hpoly := h2_poly hs1 hs2 ht1 ht2
  rw [← hν] at hpoly
  have hd : 0 < s - ν / 10 := by rw [hν]; linarith
  have hinv : ν / (s - ε') ≤ ν / (s - ν / 10) :=
    div_le_div_of_nonneg_left hν0 hd (by linarith)
  have hq : ν / (s - ν / 10) ≤ s * (6931 / 10000) + ν - ν ^ 2 / 10 := by
    rw [div_le_iff₀ hd]; linarith
  have hm2 : ν * ε' ≤ ν * (ν / 10) := mul_le_mul_of_nonneg_left hε'ν hν0
  have hL2 : s * (6931 / 10000) ≤ s * Real.log 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hinv' : ν * (1 - 1 / (s - ε')) = ν - ν / (s - ε') := by ring
  rw [hinv'] at G8
  nlinarith

/-- The block certificate for `k ≥ 12` (worst corner slack 0.53). -/
theorem blk_big : ∀ s ∈ Set.Icc (11 / 13 : ℝ) (11 / 9), ∀ t ∈ Set.Icc (99 / 100 : ℝ) (11 / 10),
    (∀ j, 0 ≤ blkV s t (aff (0, 5 / 8, 5 / 8) s t) (aff (0, 5 / 8, 5 / 8) s t) j) ∧
    2 * negMulLog s + 2 * negMulLog t ≤
      ∑ j, negMulLog (blkV s t (aff (0, 5 / 8, 5 / 8) s t) (aff (0, 5 / 8, 5 / 8) s t) j) :=
  blk_rect (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _
    (smoothZ_pos _) (smoothZ_pos _) (logLo_le_log _) (logLo_le_log _)
    (blkCorner_of (3, 4, 0, 0, 0, 4) (0, 0, 2, 3, 1, 0)
      ![(4, 2, 0, 0, 0, 3), (10, 0, 0, 0, 1, 4), (4, 2, 0, 0, 0, 3), (10, 0, 0, 0, 5, 1),
        (0, 0, 1, 1, 1, 0), (9, 0, 0, 0, 6, 0), (5, 2, 0, 0, 0, 4)]
      (by intro j; fin_cases j <;> norm_num [blkV, aff])
      (by norm_num [Ub, LBent, smoothZ, logUp, logLo, blkV, aff, Fin.sum_univ_succ]))
    (blkCorner_of (3, 4, 0, 0, 0, 4) (0, 0, 2, 3, 1, 0)
      ![(5, 3, 0, 0, 0, 4), (4, 0, 0, 0, 1, 1), (5, 3, 0, 0, 0, 4), (0, 5, 0, 4, 0, 2),
        (0, 1, 0, 0, 0, 1), (10, 0, 0, 0, 5, 1), (0, 0, 1, 0, 2, 0)]
      (by intro j; fin_cases j <;> norm_num [blkV, aff])
      (by norm_num [Ub, LBent, smoothZ, logUp, logLo, blkV, aff, Fin.sum_univ_succ]))
    (blkCorner_of (3, 4, 0, 0, 0, 4) (0, 0, 2, 3, 1, 0)
      ![(0, 5, 0, 3, 0, 2), (0, 5, 0, 9, 0, 0), (0, 5, 0, 3, 0, 2), (0, 2, 2, 8, 0, 0),
        (4, 0, 1, 0, 4, 0), (8, 0, 0, 0, 4, 1), (0, 5, 0, 2, 0, 3)]
      (by intro j; fin_cases j <;> norm_num [blkV, aff])
      (by norm_num [Ub, LBent, smoothZ, logUp, logLo, blkV, aff, Fin.sum_univ_succ]))
    (blkCorner_of (3, 4, 0, 0, 0, 4) (0, 0, 2, 3, 1, 0)
      ![(0, 0, 4, 4, 3, 0), (0, 4, 2, 11, 0, 0), (0, 0, 4, 4, 3, 0), (0, 4, 0, 0, 0, 3),
        (0, 1, 0, 2, 0, 0), (0, 0, 3, 1, 4, 0), (0, 0, 3, 3, 3, 0)]
      (by intro j; fin_cases j <;> norm_num [blkV, aff])
      (by norm_num [Ub, LBent, smoothZ, logUp, logLo, blkV, aff, Fin.sum_univ_succ]))

/-- **(R1) for every `k ≥ 12`** on `𝔻_k × [t₂, ρ]`. -/
theorem r1Hyp_big {k : ℕ} (hk : 12 ≤ k) :
    ∀ s ∈ DK k, ∀ t ∈ Set.Icc (tLo k) (rho k), R1Hyp k s t := by
  intro s hs t ht
  obtain ⟨hs1, hs2, ht1, ht2⟩ := range_twelve hk hs ht
  obtain ⟨hv, he⟩ := blk_big s ⟨hs1, hs2⟩ t ⟨ht1, ht2⟩
  exact ⟨r1_h1_big hk hs1 hs2 ht1 ht2, r1_h2_big hk hs1 hs2 ht1 ht2,
    r1H3_of_block (by omega) (by linarith) (by linarith) hv he⟩

end Outerplanar.Wecc
