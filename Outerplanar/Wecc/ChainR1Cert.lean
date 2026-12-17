/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.ChainR1Rect

/-!
# The three parts of (R1), named

`R1H1`, `R1H2`, `R1H3` are the three conjuncts of `R1Hyp`; `r1Hyp_of_parts` assembles them on
`𝔻_k × [t₂, ρ]` from statements on rational boxes. Used by the per-`k` certificate files
`ChainR1K*.lean`.

## Provenance

Proposition R1 of `ai_research_notes/k24free/FABLE_CHAINS.md` §3.3, refereed CORRECT in
`ai_research_notes/k24free/REFEREE_CHAINS.md`.

Formalized by Claude.
-/

namespace Outerplanar.Wecc

/-- The H1 part of (R1). -/
def R1H1 (k : ℕ) (s t : ℝ) : Prop :=
  ∃ x : ℕ → ℕ → ℝ, PlanOK k s t x ∧ x 0 1 = 0 ∧ (∀ i, 2 ≤ i → i < k → x i i = 0) ∧
    entC k s t ≤ planEnt k x

/-- The H2 part of (R1). -/
def R1H2 (k : ℕ) (s t : ℝ) : Prop :=
  ∃ x : ℕ → ℕ → ℝ, PlanOK k s t x ∧ x 1 0 = 0 ∧ (∀ i, 2 ≤ i → i < k → x i i = 0) ∧
    entC k s t ≤ planEnt k x

/-- The H3⁻ part of (R1). -/
def R1H3 (k : ℕ) (s t : ℝ) : Prop :=
  ∃ x : ℕ → ℕ → ℝ, PlanOK k s t x ∧ x 0 1 = 0 ∧ x 1 0 = 0 ∧
    (∀ i, 3 ≤ i → i < k → x i i = 0) ∧ entC k s t ≤ planEnt k x

/-- Assembling (R1) on `𝔻_k × [t₂, ρ]` from its three parts on a rational box. -/
theorem r1Hyp_of_parts {k : ℕ} {s0 s1 t0 t1 : ℝ} (hs0 : dLo k = s0) (hs1 : sStar k = s1)
    (ht0 : tLo k = t0) (ht1 : rho k = t1)
    (h1 : ∀ s ∈ Set.Icc s0 s1, ∀ t ∈ Set.Icc t0 t1, R1H1 k s t)
    (h2 : ∀ s ∈ Set.Icc s0 s1, ∀ t ∈ Set.Icc t0 t1, R1H2 k s t)
    (h3 : ∀ s ∈ Set.Icc s0 s1, ∀ t ∈ Set.Icc t0 t1, R1H3 k s t) :
    ∀ s ∈ DK k, ∀ t ∈ Set.Icc (tLo k) (rho k), R1Hyp k s t := by
  intro s hs t ht
  rw [DK, hs0, hs1] at hs
  rw [ht0, ht1] at ht
  exact ⟨h1 s hs t ht, h2 s hs t ht, h3 s hs t ht⟩

end Outerplanar.Wecc
