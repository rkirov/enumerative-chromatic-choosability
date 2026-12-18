/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import Outerplanar.Minor.Defs
import TwoDegenerate.K2nSqrt.Periodic

/-!
# The necessary direction of the minor-closed ECC dichotomy

A class-wide bound at even one k ≥ 6 forces exclusion of a specific K₂,ₜ.
This is a direct application of the periodic witness estimate developed in
this project from Kaul et al., Lemma 11 (arXiv:2207.04831). No decomposition
or sufficiency claim enters this file.
-/

namespace Outerplanar

open SimpleGraph SimpleGraph.TwoDegenerate.K2nSqrt

/-- A class of graphs on small vertex types is closed under finite minors. -/
def FiniteMinorClosed (C : ∀ {V : Type}, SimpleGraph V → Prop) : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W},
    C G → IsMinor H G → C H

/-- One list size at which every finite member of a class is ECC. -/
def ClassECCAt (C : ∀ {V : Type}, SimpleGraph V → Prop) (k : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    C G → G.ECCAt k

variable {C : ∀ {V : Type}, SimpleGraph V → Prop}

/-- At a common list size k, even 4 log(2) (k−1)² + 7 suffices for exclusion.
The width variable t is an integer while the bound is real. -/
theorem excludes_K2t_of_classECCAt (hc : FiniteMinorClosed C) {k t : ℕ}
    (hk : 6 ≤ k) (he : ClassECCAt C k)
    (ht : 4*Real.log 2*((k:ℝ)-1)^2+7 ≤ t)
    {V : Type} [Fintype V] {G : SimpleGraph V} (hG : C G) :
    ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G := by
  intro h
  exact not_eccAt_near hk ht (he _ (hc hG h))

/-- The obstruction half of the proposed dichotomy. The excluded width
4(max(6,k₀)−1)² is uniform over the whole class. -/
theorem excludes_K2t_of_uniform_ecc (hc : FiniteMinorClosed C) {k₀ : ℕ}
    (he : ∀ k ≥ k₀, ClassECCAt C k) :
    ∃ t ≥ 3, ∀ {V : Type} [Fintype V] {G : SimpleGraph V}, C G →
      ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G := by
  let k := max 6 k₀
  have hk : 6 ≤ k := le_max_left _ _
  refine ⟨4*(k-1)^2, ?_, ?_⟩
  · have h : 5 ≤ k-1 := by omega
    have h' := Nat.pow_le_pow_left h 2
    omega
  · intro V _ G hG h
    exact not_eccAt_four_sq hk le_rfl (he k (le_max_right _ _) _ (hc hG h))

end Outerplanar

#print axioms Outerplanar.excludes_K2t_of_classECCAt
#print axioms Outerplanar.excludes_K2t_of_uniform_ecc
