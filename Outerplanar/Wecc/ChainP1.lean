/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.ChainOneCore

/-!
# Theorem CH₁ for small `k`: interpolation in `R` (Lemma θ)

The strip inequality `SI_τ(R)`, multiplied by `k (R + k - 1)`, is affine in `R` (`si_iff`). So it
holds on an interval of ratios once it holds at the two ends (`si_interp`), and
`CH1Hyp k R̂` follows from the single statement `ChainSI k 0 R̂` together with Lemma CH1
(`chainSI_zero`, `R ≤ 127/100`): `ch1Hyp_of_chainSI`.

## Provenance

`ai_research_notes/k24free/FABLE_CHAINS.md`, §2.3 (Lemma θ; the affine dependence is stated there
in `θ = R/(R + k - 1)`), refereed CORRECT in `ai_research_notes/k24free/REFEREE_CHAINS.md`.

Formalized by Claude.
-/

namespace Outerplanar.Wecc

open Finset

/-- `SI_τ(R)` as an affine inequality in `R`. -/
theorem si_iff {k : ℕ} (hk : 2 ≤ k) {R : ℝ} (hR : 0 < R) {S T : Finset ℕ} {τ : ℕ → ℕ}
    {W : ℕ → ℕ → ℝ} {D A γ : ℝ} :
    SI k R S T τ W D A γ ↔
      0 ≤ R * (∑ c ∈ S, Real.log (W c (τ c)) - k * Real.log D - k * Real.log γ)
        + (∑ c ∈ S, ∑ d ∈ T with d ≠ τ c, Real.log (W c d)
          - k * ((k : ℝ) - 1) * Real.log A - k * ((k : ℝ) - 1) * Real.log γ) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  set M : ℝ := (k : ℝ) * (R + k - 1) with hM
  have hM0 : 0 < M := by rw [hM]; apply mul_pos <;> linarith
  have hl : lamA k R * M = 1 := by
    rw [lamA, hM]; field_simp; exact div_self (by linarith)
  unfold SI
  set a := ∑ c ∈ S, Real.log (W c (τ c))
  set b := ∑ c ∈ S, ∑ d ∈ T with d ≠ τ c, Real.log (W c d)
  have e1 : M * ((k : ℝ) * (R * lamA k R) * Real.log D
      + (k : ℝ) * ((k : ℝ) - 1) * lamA k R * Real.log A + Real.log γ)
      = (k : ℝ) * R * Real.log D + (k : ℝ) * ((k : ℝ) - 1) * Real.log A + M * Real.log γ := by
    linear_combination ((k : ℝ) * R * Real.log D + (k : ℝ) * ((k : ℝ) - 1) * Real.log A) * hl
  have e2 : M * ((R * lamA k R) * a + lamA k R * b) = R * a + b := by
    linear_combination (R * a + b) * hl
  constructor
  · intro h
    have := mul_le_mul_of_nonneg_left h hM0.le
    rw [e1, e2, hM] at this
    nlinarith
  · intro h
    refine le_of_mul_le_mul_left ?_ hM0
    rw [e1, e2, hM]
    nlinarith

/-- **Lemma θ**: `SI_τ` at two ratios gives it at every ratio in between. -/
theorem si_interp {k : ℕ} (hk : 2 ≤ k) {R₁ R₂ R : ℝ} (hR₁ : 0 < R₁) (h1 : R₁ ≤ R) (h2 : R ≤ R₂)
    {S T : Finset ℕ} {τ : ℕ → ℕ} {W : ℕ → ℕ → ℝ} {D A γ : ℝ}
    (H1 : SI k R₁ S T τ W D A γ) (H2 : SI k R₂ S T τ W D A γ) : SI k R S T τ W D A γ := by
  rw [si_iff hk hR₁] at H1
  rw [si_iff hk (by linarith)] at H2
  rw [si_iff hk (by linarith)]
  set α := ∑ c ∈ S, Real.log (W c (τ c)) - k * Real.log D - k * Real.log γ
  set β := ∑ c ∈ S, ∑ d ∈ T with d ≠ τ c, Real.log (W c d)
    - k * ((k : ℝ) - 1) * Real.log A - k * ((k : ℝ) - 1) * Real.log γ
  rcases eq_or_lt_of_le (h1.trans h2) with h | h
  · have : R = R₁ := le_antisymm (h ▸ h2) h1
    rw [this]; exact H1
  · have key : (R₂ - R₁) * (R * α + β) = (R₂ - R) * (R₁ * α + β) + (R - R₁) * (R₂ * α + β) := by
      ring
    have p1 := mul_nonneg (sub_nonneg.2 h2) H1
    have p2 := mul_nonneg (sub_nonneg.2 h1) H2
    have : 0 ≤ (R₂ - R₁) * (R * α + β) := by rw [key]; linarith
    exact nonneg_of_mul_nonneg_right (by linarith) (sub_pos.2 h)

/-- **Theorem CH₁ from one ratio**: `ChainSI k 0 R̂` and Lemma CH1 give `CH1Hyp k R̂`. -/
theorem ch1Hyp_of_chainSI {k : ℕ} (hk : 4 ≤ k) {Rh : ℝ}
    (h : ChainSI k 0 Rh) : CH1Hyp k Rh := by
  intro R hR0 hR
  rcases le_or_gt R (127 / 100) with h1 | h1
  · exact chainSI_zero hk hR0 h1
  · intro S T hS hT σ hσ hch L ω hL hω
    exact si_interp (by omega) (R₁ := 127 / 100) (R₂ := Rh) (by norm_num) h1.le hR
      (chainSI_zero hk (by norm_num) le_rfl S T hS hT σ hσ hch L ω hL hω)
      (h S T hS hT σ hσ hch L ω hL hω)

end Outerplanar.Wecc
