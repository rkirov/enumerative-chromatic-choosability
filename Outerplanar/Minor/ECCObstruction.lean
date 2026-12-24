/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import Outerplanar.Minor.Defs
import TwoDegenerate.K2n.Negative
import TwoDegenerate.K2nSqrt.Periodic

/-!
# The necessary direction of the minor-closed ECC dichotomy

A class-wide bound at even one k ≥ 2 forces exclusion of some K₂,ₜ. For k ≥ 6
this is a direct application of the periodic witness estimate developed in
this project from Kaul et al., Lemma 11 (arXiv:2207.04831); for k = 3, 4, 5 the
widths 12, 26, 44 are those of `TwoDegenerate/K2n/Negative.lean` (credits there);
for k = 2 it is the classical fact that K₂,₄ is not 2-choosable
(Erdős–Rubin–Taylor). The bound k ≥ 2 is best possible: every graph is 1-ECC
(`eccAt_one`). No decomposition or sufficiency claim enters this file.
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

/-- `K₂,₄` is not 2-ECC: it is 2-colourable, but not colourable from the lists `{0,1}`, `{2,3}` on
the hubs and the four transversals on the other side. -/
theorem not_eccAt_two_K24 : ¬ (completeBipartiteGraph (Fin 2) (Fin 4)).ECCAt 2 := by
  refine not_ecc_of_colorable_of_not_choosable ?_ fun h => ?_
  · refine ⟨Coloring.mk (Sum.elim (fun _ => 0) fun _ => 1) ?_⟩
    rintro (a | a) (b | b) h <;> simp_all
  · obtain ⟨f, hf⟩ := Finset.card_pos.mp (h (Sum.elim ![{0, 1}, {2, 3}]
      ![{0, 2}, {0, 3}, {1, 2}, {1, 3}]) (by unfold IsNListAssignment; decide))
    obtain ⟨hL, hp⟩ := Finset.mem_filter.mp hf
    rw [Fintype.mem_piFinset] at hL
    have e (i : Fin 2) (j : Fin 4) : f (.inl i) ≠ f (.inr j) := hp (by simp)
    have a0 := hL (.inl 0); have a1 := hL (.inl 1)
    have b0 := hL (.inr 0); have b1 := hL (.inr 1); have b2 := hL (.inr 2); have b3 := hL (.inr 3)
    have e00 := e 0 0; have e01 := e 0 1; have e02 := e 0 2; have e03 := e 0 3
    have e10 := e 1 0; have e11 := e 1 1; have e12 := e 1 2; have e13 := e 1 3
    simp at a0 a1 b0 b1 b2 b3
    omega

/-- At every list size `k ≥ 2`, some `K₂,ₜ` is not `k`-ECC. -/
theorem exists_not_eccAt_K2t {k : ℕ} (hk : 2 ≤ k) :
    ∃ t : ℕ, ¬ (completeBipartiteGraph (Fin 2) (Fin t)).ECCAt k := by
  rcases Nat.lt_or_ge k 6 with h | h
  · interval_cases k
    · exact ⟨4, not_eccAt_two_K24⟩
    · exact ⟨12, TwoDegenerate.K2n.not_eccAt_three le_rfl⟩
    · exact ⟨26, TwoDegenerate.K2n.not_eccAt_four le_rfl⟩
    · exact ⟨44, TwoDegenerate.K2n.not_eccAt_five le_rfl⟩
  · exact ⟨_, not_eccAt_four_sq h le_rfl⟩

/-- A minor-closed class that is `k`-ECC at one `k ≥ 2` excludes some `K₂,ₜ`. -/
theorem exists_excludes_K2t_of_classECCAt (hc : FiniteMinorClosed C) {k : ℕ} (hk : 2 ≤ k)
    (he : ClassECCAt C k) :
    ∃ t : ℕ, ∀ {V : Type} [Fintype V] {G : SimpleGraph V}, C G →
      ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G := by
  obtain ⟨t, ht⟩ := exists_not_eccAt_K2t hk
  exact ⟨t, fun hG h => ht (he _ (hc hG h))⟩

/-- Every finite graph is 1-ECC, so `2 ≤ k` cannot be weakened to `1 ≤ k` above. -/
theorem eccAt_one {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.ECCAt 1 := by
  by_cases h : G.Colorable 1
  · intro L hL
    have hc : G.colConst 1 ≤ 1 := by
      refine (Finset.card_filter_le _ _).trans ?_
      simp [Fintype.card_piFinset]
    refine hc.trans (Finset.card_pos.mpr ?_)
    choose f hf using fun v => Finset.card_pos.mp (by rw [hL v]; exact Nat.one_pos)
    refine ⟨f, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hf, fun v w hvw => ?_⟩⟩
    obtain ⟨c⟩ := h
    exact absurd (Subsingleton.elim (c v) (c w)) (c.valid hvw)
  · exact ecc_of_not_colorable h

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
#print axioms Outerplanar.exists_excludes_K2t_of_classECCAt
#print axioms Outerplanar.eccAt_one
