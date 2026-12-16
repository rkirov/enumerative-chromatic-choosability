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
    rw [ecc_fibres le_rfl]
    intro A B T ha hb ht
    by_contra! h
    have hl : (∑ a ∈ A, ∑ b ∈ B, pf T a b) < (2:ℝ)*(2-1)^(n+1) := by
      simpa [ordinary, pow_succ, show (2:ℝ)-2 = 0 by norm_num] using h
    exact below_diag le_rfl ha hb ht hl _ (Nat.le_succ _) he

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

/-- The first failing width differs from 4 log(2) (k−1)² by a bounded amount.
The upper endpoint includes one unit for passing from N−1 to N. -/
theorem completeBipartite_two_eccAt_window {k : ℕ} (hk : 6 ≤ k) :
    ∃ N : ℕ, 4*Real.log 2*((k:ℝ)-1)^2-7 < N ∧ (N:ℝ) < 4*Real.log 2*((k:ℝ)-1)^2+8 ∧
      ∀ n, (completeBipartiteGraph (Fin 2) (Fin n)).ECCAt k ↔ n < N := by
  obtain ⟨N,hlo,_,hc⟩ := completeBipartite_two_eccAt_cutoff hk
  refine ⟨N, ?_, ?_, hc⟩
  · by_contra! h
    exact (lt_irrefl N) ((hc N).mp (eccAt_near hk (by linarith)))
  · by_contra! h
    refine not_eccAt_near (n := N-1) hk ?_ ((hc _).mpr (by omega))
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    linarith

private lemma not_two_four : ¬ (completeBipartiteGraph (Fin 2) (Fin 4)).ECCAt 2 := by
  let A : Finset ℕ := {0,1}
  let B : Finset ℕ := {2,3}
  let T : Fin 4 → Finset ℕ := ![{0,2},{0,3},{1,2},{1,3}]
  intro he
  have h := (ecc_fibres le_rfl).mp he A B T (by decide) (by decide) (by decide)
  have h0 : (∑ a ∈ A, ∑ b ∈ B, ∏ w, (T w \ {a,b}).card : ℕ) = 0 := by decide +kernel
  have h0' : (∑ a ∈ A, ∑ b ∈ B, pf T a b) = 0 := by
    unfold pf
    exact_mod_cast h0
  rw [h0'] at h
  norm_num [ordinary] at h

/-- Persistence for K₂,ₙ from every list size at least two. This consequence
of the bounded window and the small-list ranges is specific to this family. -/
theorem completeBipartite_two_eccAt_succ_size {k n : ℕ} (hk : 2 ≤ k)
    (he : (completeBipartiteGraph (Fin 2) (Fin n)).ECCAt k) :
    (completeBipartiteGraph (Fin 2) (Fin n)).ECCAt (k+1) := by
  by_cases h : 6 ≤ k
  · have hn : (n:ℝ) < 4*Real.log 2*((k:ℝ)-1)^2+7 :=
      lt_of_not_ge fun hn => not_eccAt_near h hn he
    refine eccAt_near (by omega : 6 ≤ k+1) ?_
    have h' : (6:ℝ) ≤ k := by exact_mod_cast h
    push_cast
    nlinarith only [hn, mul_le_mul_of_nonneg_right (show 1/2 ≤ Real.log 2 by
      linarith [Real.log_two_gt_d9]) (show (0:ℝ) ≤ 2*k-1 by linarith), h']
  interval_cases k
  · exact (completeBipartite_two_eccAt_three_iff n).mpr (by
      by_contra! hn
      exact not_two_four (completeBipartite_two_eccAt_antitone (by omega : 4 ≤ n) he))
  · exact (completeBipartite_two_eccAt_four_iff n).mpr
      (((completeBipartite_two_eccAt_three_iff n).mp he).trans (by decide))
  · exact (completeBipartite_two_eccAt_five_iff n).mpr
      (((completeBipartite_two_eccAt_four_iff n).mp he).trans (by decide))
  · have hn := (completeBipartite_two_eccAt_five_iff n).mp he
    exact completeBipartite_two_eccAt_twice_sq (by decide : 6 ≤ 5+1) (by omega)

/-- Increasing the list size and decreasing the width preserve ECC for K₂,ₙ
when k ≥ 2. The argument is from this project. -/
theorem completeBipartite_two_eccAt_mono {k l n j : ℕ} (hk : 2 ≤ k) (hl : k ≤ l) (hj : j ≤ n)
    (he : (completeBipartiteGraph (Fin 2) (Fin n)).ECCAt k) :
    (completeBipartiteGraph (Fin 2) (Fin j)).ECCAt l := by
  induction l, hl using Nat.le_induction with
  | base => exact completeBipartite_two_eccAt_antitone hj he
  | succ l hl ih => exact completeBipartite_two_eccAt_succ_size (hk.trans hl) ih

end SimpleGraph.TwoDegenerate

#print axioms SimpleGraph.TwoDegenerate.completeBipartite_two_eccAt_of_succ
#print axioms SimpleGraph.TwoDegenerate.completeBipartite_two_eccAt_antitone
#print axioms SimpleGraph.TwoDegenerate.K2nSqrt.completeBipartite_two_eccAt_twice_sq
#print axioms SimpleGraph.TwoDegenerate.K2nSqrt.not_eccAt_four_sq
#print axioms SimpleGraph.TwoDegenerate.completeBipartite_two_eccAt_cutoff
#print axioms SimpleGraph.TwoDegenerate.completeBipartite_two_eccAt_window
#print axioms SimpleGraph.TwoDegenerate.completeBipartite_two_eccAt_mono
