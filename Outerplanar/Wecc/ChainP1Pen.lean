/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.ChainP1Flow

/-!
# Theorem CH₁ for small `k`: size of the column repair

The flow of `ChainP1Flow` is explicit: at a role `ρ ≠ ρ₀` it is `D_ρ / (M n)` in the class
`via ρ` (`flowT_ne`), at the root it collects the defects routed through the class
(`flowT_root`). From bounds `|D_ρ| ≤ B_ρ` we get the nonnegativity of the repaired table
(`Ptab_nonneg`) and a bound on the quadratic penalty `∑_κ M_κ ∑_ρ n Δ² W / ω` (`penalty_le`).

## Provenance

The flow repair is a device of this formalization of Lemma D
(`ai_research_notes/k24free/FABLE_CHAINS.md`, §2.2; refereed CORRECT in
`ai_research_notes/k24free/REFEREE_CHAINS.md`).

Formalized by Claude.
-/

namespace Outerplanar.Wecc

open Finset Classical

section
variable {S T L : Finset ℕ} {σ : ℕ → ℕ} {ω : Role → ℝ} {k : ℕ} {R : ℝ} {ρ₀ : Role}
  {via : Role → Cls}

theorem flowT_ne {κ : Cls} {ρ : Role} (hρ : ρ ≠ ρ₀) :
    flowT S T L σ ω k R ρ₀ via κ ρ = if ρ ∈ (RLc S T L σ).erase ρ₀ ∧ via ρ = κ then
      Dv S T L σ ω k R ρ / (massF S T L σ R κ * nn S T L σ κ ρ) else 0 := by
  unfold flowT
  simp only [hρ, ↓reduceIte, sub_zero]
  rw [sum_congr rfl (fun ρ' _ => by
    rw [show (if via ρ' = κ then (if ρ = ρ' then Dv S T L σ ω k R ρ' /
      (massF S T L σ R κ * nn S T L σ κ ρ') else 0) else 0) = if ρ = ρ' then
      (if via ρ = κ then Dv S T L σ ω k R ρ / (massF S T L σ R κ * nn S T L σ κ ρ) else 0)
      else 0 by by_cases h : ρ = ρ' <;> simp [h]])]
  rw [sum_ite_eq]
  by_cases h1 : ρ ∈ (RLc S T L σ).erase ρ₀ <;> by_cases h2 : via ρ = κ <;> simp [h1, h2]

theorem flowT_root {κ : Cls} :
    flowT S T L σ ω k R ρ₀ via κ ρ₀ = -(∑ ρ' ∈ (RLc S T L σ).erase ρ₀,
      if via ρ' = κ then Dv S T L σ ω k R ρ' else 0) / (massF S T L σ R κ * nn S T L σ κ ρ₀) := by
  unfold flowT
  rw [neg_div, sum_div, ← sum_neg_distrib]
  refine sum_congr rfl fun ρ' hρ' => ?_
  have : ρ₀ ≠ ρ' := fun h => (mem_erase.1 hρ').1 h.symm
  by_cases h : via ρ' = κ <;> simp [h, this]

/-- **Nonnegativity of the repaired table.** -/
theorem Ptab_nonneg {B : Role → ℝ} (hvia : ViaOK S T L σ R ρ₀ via)
    (hB : ∀ ρ ∈ (RLc S T L σ).erase ρ₀, |Dv S T L σ ω k R ρ| ≤ B ρ)
    (hpos1 : ∀ ρ' ∈ (RLc S T L σ).erase ρ₀, B ρ' ≤
      Pst S T L σ ω (via ρ') ρ' * (massF S T L σ R (via ρ') * nn S T L σ (via ρ') ρ'))
    (hpos0 : ∀ ρ' ∈ (RLc S T L σ).erase ρ₀,
      (∑ ρ'' ∈ (RLc S T L σ).erase ρ₀, if via ρ'' = via ρ' then B ρ'' else 0) ≤
        Pst S T L σ ω (via ρ') ρ₀ * (massF S T L σ R (via ρ') * nn S T L σ (via ρ') ρ₀))
    {κ : Cls} {ρ : Role} (hP : 0 ≤ Pst S T L σ ω κ ρ) :
    0 ≤ Ptab S T L σ ω k R ρ₀ via κ ρ := by
  unfold Ptab
  by_cases hρ : ρ = ρ₀
  · subst hρ
    rw [flowT_root]
    by_cases hex : ∃ ρ' ∈ (RLc S T L σ).erase ρ, via ρ' = κ
    · obtain ⟨ρ1, hρ1, hv⟩ := hex
      obtain ⟨-, hM, -, h2⟩ := hvia ρ1 hρ1
      rw [hv] at hM h2
      have hpos := hpos0 ρ1 hρ1
      rw [hv] at hpos
      have hMn : 0 < massF S T L σ R κ * nn S T L σ κ ρ := mul_pos hM h2
      have hs : |∑ ρ' ∈ (RLc S T L σ).erase ρ, if via ρ' = κ then Dv S T L σ ω k R ρ' else 0|
          ≤ ∑ ρ'' ∈ (RLc S T L σ).erase ρ, if via ρ'' = κ then B ρ'' else 0 := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ρ' hρ' => ?_)
        split_ifs
        · exact hB ρ' hρ'
        · simp
      rw [neg_div, ← sub_eq_add_neg, sub_nonneg, div_le_iff₀ hMn]
      exact (le_abs_self _).trans (hs.trans hpos)
    · push Not at hex
      rw [sum_eq_zero (fun ρ' hρ' => ite_eq_right (hex ρ' hρ'))]
      simpa using hP
  · rw [flowT_ne hρ]
    split_ifs with h
    · obtain ⟨-, hM, h1, -⟩ := hvia ρ h.1
      have hpos := hpos1 ρ h.1
      rw [h.2] at hM h1 hpos
      have hMn : 0 < massF S T L σ R κ * nn S T L σ κ ρ := mul_pos hM h1
      have : -B ρ / (massF S T L σ R κ * nn S T L σ κ ρ) ≤
          Dv S T L σ ω k R ρ / (massF S T L σ R κ * nn S T L σ κ ρ) :=
        div_le_div_of_nonneg_right (by linarith [neg_abs_le (Dv S T L σ ω k R ρ), hB ρ h.1])
          hMn.le
      have h2 : B ρ / (massF S T L σ R κ * nn S T L σ κ ρ) ≤ Pst S T L σ ω κ ρ := by
        rw [div_le_iff₀ hMn]; exact hpos
      rw [neg_div] at this
      linarith
    · simpa using hP

/-- **The penalty of the flow.** -/
theorem penalty_le {B : Role → ℝ} (hρ₀ : ρ₀ ∈ RLc S T L σ) (hvia : ViaOK S T L σ R ρ₀ via)
    (hB : ∀ ρ ∈ (RLc S T L σ).erase ρ₀, |Dv S T L σ ω k R ρ| ≤ B ρ)
    (hω : ∀ ρ ∈ RLc S T L σ, 0 < ω ρ)
    (hW : ∀ ρ' ∈ (RLc S T L σ).erase ρ₀, 0 ≤ Wt S T L σ ω (via ρ')) :
    classSum S T L σ (fun κ => massF S T L σ R κ * ∑ ρ ∈ RLc S T L σ, nn S T L σ κ ρ *
      flowT S T L σ ω k R ρ₀ via κ ρ ^ 2 * Wt S T L σ ω κ / ω ρ) ≤
    ∑ ρ' ∈ (RLc S T L σ).erase ρ₀, (B ρ' ^ 2 * Wt S T L σ ω (via ρ') /
      (massF S T L σ R (via ρ') * nn S T L σ (via ρ') ρ' * ω ρ') +
      B ρ' * (∑ ρ'' ∈ (RLc S T L σ).erase ρ₀, if via ρ'' = via ρ' then B ρ'' else 0) *
      Wt S T L σ ω (via ρ') / (massF S T L σ R (via ρ') * nn S T L σ (via ρ') ρ₀ * ω ρ₀)) := by
  set E := (RLc S T L σ).erase ρ₀ with hE
  set Bt : Cls → ℝ := fun κ => ∑ ρ'' ∈ E, if via ρ'' = κ then B ρ'' else 0 with hBt
  have hB0 : ∀ ρ ∈ E, 0 ≤ B ρ := fun ρ h => (abs_nonneg _).trans (hB ρ h)
  have key : ∀ κ, massF S T L σ R κ * ∑ ρ ∈ RLc S T L σ, nn S T L σ κ ρ *
      flowT S T L σ ω k R ρ₀ via κ ρ ^ 2 * Wt S T L σ ω κ / ω ρ ≤
      ∑ ρ' ∈ E, (if via ρ' = κ then (B ρ' ^ 2 * Wt S T L σ ω κ /
        (massF S T L σ R κ * nn S T L σ κ ρ' * ω ρ') + B ρ' * Bt κ * Wt S T L σ ω κ /
        (massF S T L σ R κ * nn S T L σ κ ρ₀ * ω ρ₀)) else 0) := by
    intro κ
    set M := massF S T L σ R κ with hMdef
    set W := Wt S T L σ ω κ with hWdef
    have hsplit : ∀ ρ' ∈ E, (if via ρ' = κ then (B ρ' ^ 2 * W / (M * nn S T L σ κ ρ' * ω ρ') +
        B ρ' * Bt κ * W / (M * nn S T L σ κ ρ₀ * ω ρ₀)) else 0) =
        (if via ρ' = κ then B ρ' ^ 2 * W / (M * nn S T L σ κ ρ' * ω ρ') else 0) +
        (if via ρ' = κ then B ρ' * Bt κ * W / (M * nn S T L σ κ ρ₀ * ω ρ₀) else 0) := by
      intro ρ' _; split_ifs <;> simp
    rw [sum_congr rfl hsplit, sum_add_distrib, ← add_sum_erase _ _ hρ₀, mul_add, ← hE,
      add_comm (M * _)]
    refine add_le_add ?_ ?_
    · rw [mul_sum]
      refine sum_le_sum fun ρ hρ => ?_
      rw [flowT_ne (mem_erase.1 hρ).1]
      by_cases hv : via ρ = κ
      · rw [ite_eq_left ⟨hρ, hv⟩, ite_eq_left hv]
        obtain ⟨-, hM, h1, -⟩ := hvia ρ hρ
        rw [hv] at hM h1
        have hW' := hW ρ hρ
        rw [hv] at hW'
        have hωρ := hω ρ (mem_of_mem_erase hρ)
        have hD2 : Dv S T L σ ω k R ρ ^ 2 ≤ B ρ ^ 2 :=
          sq_le_sq' (by linarith [neg_abs_le (Dv S T L σ ω k R ρ), hB ρ hρ])
            (by linarith [le_abs_self (Dv S T L σ ω k R ρ), hB ρ hρ])
        have e : M * (nn S T L σ κ ρ * (Dv S T L σ ω k R ρ / (M * nn S T L σ κ ρ)) ^ 2 * W /
            ω ρ) = Dv S T L σ ω k R ρ ^ 2 * W / (M * nn S T L σ κ ρ * ω ρ) := by
          field_simp
        rw [e]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hD2 hW')
          (by positivity)
      · rw [ite_eq_right (fun h => hv h.2), ite_eq_right hv]; simp
    · rw [flowT_root]
      set sD := ∑ ρ' ∈ E, (if via ρ' = κ then Dv S T L σ ω k R ρ' else 0) with hsD
      by_cases hex : ∃ ρ1 ∈ E, via ρ1 = κ
      · obtain ⟨ρ1, hρ1, hv⟩ := hex
        obtain ⟨-, hM, -, h2⟩ := hvia ρ1 hρ1
        rw [hv] at hM h2
        have hW' := hW ρ1 hρ1
        rw [hv] at hW'
        have hω0 := hω ρ₀ hρ₀
        have hc : 0 ≤ W / (M * nn S T L σ κ ρ₀ * ω ρ₀) := by positivity
        have hR : ∑ ρ' ∈ E, (if via ρ' = κ then B ρ' * Bt κ * W / (M * nn S T L σ κ ρ₀ * ω ρ₀)
            else 0) = (∑ ρ' ∈ E, if via ρ' = κ then B ρ' else 0) * Bt κ *
            (W / (M * nn S T L σ κ ρ₀ * ω ρ₀)) := by
          rw [sum_mul, sum_mul]
          refine sum_congr rfl fun ρ' _ => ?_
          split_ifs <;> ring
        have habs : |sD| ≤ ∑ ρ' ∈ E, (if via ρ' = κ then B ρ' else 0) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ρ' hρ' => ?_)
          split_ifs
          · exact hB ρ' hρ'
          · simp
        have hs2 : sD ^ 2 ≤ (∑ ρ' ∈ E, if via ρ' = κ then B ρ' else 0) * Bt κ := by
          rw [← sq_abs, sq]
          exact mul_le_mul habs habs (abs_nonneg _) ((abs_nonneg _).trans habs)
        have e : M * (nn S T L σ κ ρ₀ * (-sD / (M * nn S T L σ κ ρ₀)) ^ 2 * W / ω ρ₀) =
            sD ^ 2 * (W / (M * nn S T L σ κ ρ₀ * ω ρ₀)) := by
          field_simp
        rw [e, hR]
        exact mul_le_mul_of_nonneg_right hs2 hc
      · push Not at hex
        have hs0 : sD = 0 := sum_eq_zero fun ρ' hρ' => ite_eq_right (hex ρ' hρ')
        rw [hs0, sum_eq_zero fun ρ' hρ' => ite_eq_right (hex ρ' hρ')]
        simp
  refine (classSum_le fun κ _ => key κ).trans (le_of_eq ?_)
  rw [classSum_sum]
  refine sum_congr rfl fun ρ' hρ' => ?_
  exact classSum_ite (hvia ρ' hρ').1 (fun κ => B ρ' ^ 2 * Wt S T L σ ω κ /
    (massF S T L σ R κ * nn S T L σ κ ρ' * ω ρ') + B ρ' * Bt κ * Wt S T L σ ω κ /
    (massF S T L σ R κ * nn S T L σ κ ρ₀ * ω ρ₀))

end

end Outerplanar.Wecc
