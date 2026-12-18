/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.ChainP1Enum

/-!
# Theorem CH₁ for small `k`: the configuration of loops

When every colour of `L` is a loop (`S = T = L`, `σ = id`), the uniform table (role weight `1`)
meets Lemma D with equality: the classes are `{c}` of mass `k R` and weight `k − 1`, and
`{c, d}` of mass `k (k − 1)` and weight `k − 2`. `core_allLoops` proves `CoreIneq` there for every
`R ≥ 0`; the numerical certificates handle the other structures.

## Provenance

`ai_research_notes/k24free/FABLE_CHAINS.md`, §2.2 (Lemma D), refereed CORRECT in
`ai_research_notes/k24free/REFEREE_CHAINS.md`.

Formalized by Claude.
-/

namespace Outerplanar.Wecc

open Finset Classical

/-- The structure of `k` loops. -/
def allLoops (k : ℕ) : SType := [((0, true, true), k)]

section
variable {S T L : Finset ℕ} {σ : ℕ → ℕ}

theorem core_allLoops {k : ℕ} (hk : 3 ≤ k) (hS : S.card = k) (hT : T.card = k)
    (hL : L.card = k) (hσ : Set.BijOn σ (S : Set ℕ) (T : Set ℕ)) (hch : ChainType S T σ)
    {R : ℝ} (hR : 0 ≤ R) (hE : RLc S T L σ = Est (allLoops k))
    (hN : ∀ ρ, nRole S T L σ ρ = Nst (allLoops k) ρ) (t : ℕ → ℝ) (ht : ∀ e ∈ L, 0 < t e) :
    CoreIneq k R S T L σ t := by
  have hE1 : Est (allLoops k) = {loopRole} := by
    rcases k with _ | k
    · omega
    · simp [Est, allLoops, roleList]
  have hNl : nRole S T L σ loopRole = k := by
    rw [hN]; simp [Nst, multOf, loopRole, allLoops]
  have hNl' : nRole S T L σ (0, true, true, 0) = k := hNl
  have hnS : nS (Est (allLoops k)) (Nst (allLoops k)) = k := by
    rw [hE1, nS, sum_singleton, ← hN, hNl]; simp [b2n, rInS, loopRole]
  have hnT : nT (Est (allLoops k)) (Nst (allLoops k)) = k := by
    rw [hE1, nT, sum_singleton, ← hN, hNl]; simp [b2n, rInT, loopRole]
  have hSo : So S L = 0 := by have := So_add hE hN hS; omega
  have hTo : To T L = 0 := by have := To_add hσ hE hN hT; omega
  have hIn : nIn S L σ = 0 := by have := nIn_le (S := S) (L := L) (σ := σ); omega
  rw [hE1] at hE
  have hempty : (RLc S T L σ).erase loopRole = ∅ := by rw [hE, erase_singleton]
  refine core_of_flow hk hS hT hL hσ hch hR (fun _ => 1) loopRole (fun _ => .oo) (fun _ => 0)
    (fun _ _ => one_pos) (by rw [hE]; exact mem_singleton_self _) ?_ ?_ ?_ ?_ ?_ t ht
  · intro ρ h; rw [hempty] at h; exact absurd h (notMem_empty _)
  · intro ρ h; rw [hempty] at h; exact absurd h (notMem_empty _)
  · intro ρ h; rw [hempty] at h; exact absurd h (notMem_empty _)
  · intro ρ h; rw [hempty] at h; exact absurd h (notMem_empty _)
  · unfold dualV penB classSum
    rw [hempty, hE]
    simp only [sum_empty, sum_singleton, sub_zero, Real.log_one, mul_zero]
    have hW : ∀ κ, Wt S T L σ (fun _ => (1 : ℝ)) κ = k - κ.mult loopRole := by
      intro κ; unfold Wt nn; rw [hE, sum_singleton, hNl, mul_one]
    rw [hW, hW, hW]
    have h1 : massF S T L σ R .oo = 0 := by simp [massF, hSo, hTo, hIn]
    have h2 : massF S T L σ R (.sing loopRole) = k * R := by
      simp [massF, hSo, hTo, hNl', ind, rInS, rInT, rFirstIn, rHasNext, loopRole]
    have h3 : massF S T L σ R (.pair loopRole loopRole) = k * (k - 1) := by
      simp [massF, hNl', ind, rInS, rInT, rNext, loopRole]; ring
    rw [h1, h2, h3]
    simp [Cls.mult]
    exact le_of_eq (by ring)

end

end Outerplanar.Wecc
