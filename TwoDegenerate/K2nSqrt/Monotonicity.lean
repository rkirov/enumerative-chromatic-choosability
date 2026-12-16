/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import TwoDegenerate.K2nSqrt.Periodic
import TwoDegenerate.K2n.Main

/-!
# Monotonicity in the larger part of K₂,ₙ

Conjecture 8 of Kaul, Kumar, Liu, Mudrock, Rewers, Shin, Tanahara and To,
*Bounding the list color function threshold from above* (arXiv:2207.04831).
The proof for general list size was developed in this project.
-/

namespace SimpleGraph.TwoDegenerate

open Finset K2nSqrt

private lemma empty_right (k : ℕ) :
    (completeBipartiteGraph (Fin 2) (Fin 0)).ECCAt k := by
  intro L hL
  rw [K2n.colConst_K2n, col_completeBipartite_two_right]
  simp [hL (.inl 0), hL (.inl 1)]
  cases k <;> simp
  exact le_of_eq (by ring)

private lemma mono_two (n : ℕ)
    (he : (completeBipartiteGraph (Fin 2) (Fin (n+1))).ECCAt 2) :
    (completeBipartiteGraph (Fin 2) (Fin n)).ECCAt 2 := by
  cases n with
  | zero => exact empty_right _
  | succ n =>
    rw [ecc_fibres le_rfl] at he ⊢
    intro A B T ha hb ht
    by_contra! h
    have hl : (∑ a ∈ A, ∑ b ∈ B, pf T a b) < (2:ℝ)*(2-1)^(n+1) := by
      simpa [ordinary, pow_succ, show (2:ℝ)-2 = 0 by norm_num] using h
    exact below_diag le_rfl ha hb ht hl _ (Nat.le_succ _) ((ecc_fibres le_rfl).mpr he)

/-- **Conjecture 8 of Kaul et al.** At fixed list size, equality for K₂,ₙ₊₁
implies equality for K₂,ₙ. Proof developed in this project, using the exact
small-list ranges, the two-endpoint comparison and the periodic witness. -/
theorem completeBipartite_two_eccAt_of_succ {k n : ℕ}
    (he : (completeBipartiteGraph (Fin 2) (Fin (n+1))).ECCAt k) :
    (completeBipartiteGraph (Fin 2) (Fin n)).ECCAt k := by
  by_cases hk : 6 ≤ k
  · have h : n ≤ 4*(k-1)^2 := by
      by_contra! hh
      exact not_eccAt_four_sq hk (by omega : 4*(k-1)^2 ≤ n+1) he
    refine comparison hk ?_ (.inr he)
    have hc : (n:ℝ) ≤ 4*((k-1:ℕ):ℝ)^2 := by exact_mod_cast h
    rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hc
  interval_cases k
  · intro L _
    rw [K2n.colConst_K2n]
    simp
  · cases n with
    | zero => exact empty_right _
    | succ n =>
      intro L _
      rw [K2n.colConst_K2n]
      simp
  · exact mono_two n he
  · rw [completeBipartite_two_eccAt_three_iff] at he ⊢
    omega
  · rw [completeBipartite_two_eccAt_four_iff] at he ⊢
    omega
  · rw [completeBipartite_two_eccAt_five_iff] at he ⊢
    omega

/-- Downward closure at every list size, by iterating the preceding theorem. -/
theorem completeBipartite_two_eccAt_antitone {k n j : ℕ} (h : j ≤ n)
    (he : (completeBipartiteGraph (Fin 2) (Fin n)).ECCAt k) :
    (completeBipartiteGraph (Fin 2) (Fin j)).ECCAt k := by
  induction n, h using Nat.le_induction with
  | base => exact he
  | succ n _ ih => exact ih (completeBipartite_two_eccAt_of_succ he)

/-- The first failing width exists for every k ≥ 6. The interval comes from the
two-endpoint argument and the four-type witness, both evaluated in this project. -/
theorem completeBipartite_two_eccAt_cutoff {k : ℕ} (hk : 6 ≤ k) :
    ∃ N : ℕ, 2*(k-1)^2 < N ∧ N ≤ 4*(k-1)^2 ∧
      ∀ n, (completeBipartiteGraph (Fin 2) (Fin n)).ECCAt k ↔ n < N := by
  classical
  have hex : ∃ j, ¬ (completeBipartiteGraph (Fin 2) (Fin j)).ECCAt k :=
    ⟨_, not_eccAt_four_sq hk le_rfl⟩
  have hf := Nat.find_spec hex
  refine ⟨Nat.find hex, lt_of_not_ge (fun h => hf (completeBipartite_two_eccAt_twice_sq hk h)),
    Nat.find_min' hex (not_eccAt_four_sq hk le_rfl), fun n => ⟨?_, ?_⟩⟩
  · intro he
    exact lt_of_not_ge fun h => hf (completeBipartite_two_eccAt_antitone h he)
  · intro h
    exact not_not.mp (Nat.find_min hex h)

end SimpleGraph.TwoDegenerate

#print axioms SimpleGraph.TwoDegenerate.completeBipartite_two_eccAt_of_succ
#print axioms SimpleGraph.TwoDegenerate.completeBipartite_two_eccAt_antitone
#print axioms SimpleGraph.TwoDegenerate.K2nSqrt.completeBipartite_two_eccAt_twice_sq
#print axioms SimpleGraph.TwoDegenerate.K2nSqrt.not_eccAt_four_sq

#print axioms SimpleGraph.TwoDegenerate.completeBipartite_two_eccAt_cutoff
