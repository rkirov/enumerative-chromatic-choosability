/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.ChainP1Cov

/-!
# Theorem CH₁ for small `k`: from certificate data to the chain inequality

`chainSI_of_data`: if a list of certificates covers the enumeration `genF k` (all structures but
the loops; `Cov`) and every certificate passes `StCert`, then `ChainSI k 0 (Rn / Rd)`.

## Provenance

Proposition P1c of `ai_research_notes/k24free/FABLE_CHAINS.md` (Lemma D, §2.2, refereed CORRECT
in `ai_research_notes/k24free/REFEREE_CHAINS.md`), certified per structure.

Formalized by Claude.
-/

namespace Outerplanar.Wecc

/-- Certificate records: a structure, its role weights and its via tags. -/
abbrev CertData := List (SType × List ℕ × List (ℕ × ℕ))

theorem forall_mem_append_of {α : Type*} {P : α → Prop} {l₁ l₂ : List α}
    (h₁ : ∀ c ∈ l₁, P c) (h₂ : ∀ c ∈ l₂, P c) : ∀ c ∈ l₁ ++ l₂, P c := by
  intro c hc
  rcases List.mem_append.1 hc with h | h
  · exact h₁ c h
  · exact h₂ c h

/-- **The chain inequality from certificate data.** -/
theorem chainSI_of_data {k Rn Rd : ℕ} (hk : 4 ≤ k) (hRd : 0 < Rd) (hR1 : Rd ≤ Rn)
    (data : CertData) (hcov : Cov k ((TyL k).drop 0) k [] (data.map (·.1)))
    (hok : ∀ c ∈ data, StCert k Rn Rd c.1 c.2.1 c.2.2) :
    ChainSI k 0 ((Rn : ℝ) / Rd) := by
  have hRn : 0 < Rn := by omega
  refine chainSI_of_core hk (by positivity) ?_
  intro S T hS hT σ hσ hch L hL t _ ht _
  obtain ⟨st, hst, hE, hN⟩ := exists_genF hσ hch hS hT hL
  by_cases hl : st = allLoops k
  · subst hl
    exact core_allLoops (by omega) hS hT hL hσ hch (by positivity) hE hN t ht
  · have hm : st ∈ data.map (·.1) := mem_of_cov hcov hst hl
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hm
    exact core_of_cert (by omega) hS hT hL hσ hch hRd hR1 hE hN (hok c hc) t ht

end Outerplanar.Wecc
