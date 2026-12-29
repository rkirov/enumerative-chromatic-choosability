/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.VertexRemoval.Seven

/-!
# Removing one vertex: the statement with smaller graphs

`wecc_of_pairs` and `wecc_of_pairs_seven` keep the removed vertices as isolated
vertices. Here they are really removed:

* `wecc_of_isolated`: an isolated vertex may be removed;
* `rest G z`: the graph `G - z`; `merge G z i j`: the graph `G - z` with `j` identified with `i`,
  on the vertices other than `z` and `j`;
* `wecc_of_removable`: the main theorem for these graphs.

See `Outerplanar/Wecc/VertexRemoval.md`, Theorem 1. Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.VertexRemoval

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The graph on the vertices other than `z`. -/
def off (H : SimpleGraph V) (z : V) : SimpleGraph {v // v ≠ z} := H.comap Subtype.val

instance (H : SimpleGraph V) [DecidableRel H.Adj] (z : V) : DecidableRel (off H z).Adj :=
  fun u v => inferInstanceAs (Decidable (H.Adj u v))

/-- The sum over the colourings of a graph with an isolated vertex. -/
theorem wZ_isolated (H : SimpleGraph V) [DecidableRel H.Adj] {z : V} (hz : ∀ v, ¬ H.Adj z v)
    (L : V → Finset ℕ) (ω : V → ℕ → ℝ) :
    wZ H L ω = (∑ c ∈ L z, ω z c) * wZ (off H z) (fun v => L v) (fun v => ω v) := by
  unfold wZ
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun f => (f z, fun v => f v))
    (fun x v => if h : v = z then x.1 else x.2 ⟨v, h⟩) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    rw [SimpleGraph.mem_colorings_iff] at hf
    rw [mem_product, SimpleGraph.mem_colorings_iff]
    exact ⟨hf.1 z, fun v => hf.1 v, fun u v h => hf.2 u v h⟩
  · rintro ⟨c, g⟩ hx
    rw [mem_product, SimpleGraph.mem_colorings_iff] at hx
    rw [SimpleGraph.mem_colorings_iff]
    refine ⟨fun v => ?_, fun u v huv => ?_⟩
    · by_cases h : v = z
      · subst h; simpa using hx.1
      · simpa [h] using hx.2.1 ⟨v, h⟩
    · have hu : u ≠ z := by rintro rfl; exact hz v huv
      have hv : v ≠ z := by rintro rfl; exact hz u huv.symm
      simpa [hu, hv] using hx.2.2 ⟨u, hu⟩ ⟨v, hv⟩ huv
  · intro f _
    funext v
    by_cases h : v = z
    · subst h; simp
    · simp [h]
  · rintro ⟨c, g⟩ _
    refine Prod.ext (by simp) (funext fun v => ?_)
    simp [v.2]
  · intro f _
    rw [← Finset.mul_prod_erase _ _ (mem_univ z)]
    congr 1
    refine (Finset.prod_subtype _ (fun v => by simp) fun v => ω v (f v))

/-- An isolated vertex may be removed. -/
theorem wecc_of_isolated {H : SimpleGraph V} [DecidableRel H.Adj] {z : V}
    (hz : ∀ v, ¬ H.Adj z v) {k : ℕ} (hk : 1 ≤ k) (h : WECC (off H z) k) : WECC H k := by
  intro L hL ω hω
  have h1 : (H.colConst k : ℝ) = k * (off H z).colConst k := by
    have := wZ_isolated H hz (SimpleGraph.constList V k) fun _ _ => 1
    rw [wZ_one] at this
    simp only [Finset.sum_const, SimpleGraph.constList_apply, Finset.card_range, nsmul_eq_mul,
      mul_one] at this
    rw [SimpleGraph.colConst, this]
    congr 1
    exact wZ_one (H := off H z) (SimpleGraph.constList _ k)
  have h2 := h (fun v => L v) (fun v => hL v) (fun v => ω v) fun v c hc => hω v c hc
  have hne : (L z).Nonempty := Finset.card_pos.mp (by rw [hL]; exact hk)
  have h3 := card_mul_gmean_le_sum hne (hω z)
  rw [hL] at h3
  have h4 : ∏ v, gmean (L v) (ω v)
      = gmean (L z) (ω z) * ∏ v : {v // v ≠ z}, gmean (L v) (ω v) := by
    rw [← Finset.mul_prod_erase _ _ (mem_univ z)]
    congr 1
    exact Finset.prod_subtype _ (fun v => by simp) fun v => gmean (L v) (ω v)
  rw [wZ_isolated H hz, h1, h4]
  have h5 : 0 ≤ ((off H z).colConst k : ℝ) * ∏ v : {v // v ≠ z}, gmean (L v) (ω v) :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun v _ => (gmean_pos _ _).le)
  calc (k : ℝ) * (off H z).colConst k * (gmean (L z) (ω z) * ∏ v : {v // v ≠ z}, gmean (L v) (ω v))
      = (k * gmean (L z) (ω z)) *
          (((off H z).colConst k : ℝ) * ∏ v : {v // v ≠ z}, gmean (L v) (ω v)) := by ring
    _ ≤ (∑ c ∈ L z, ω z c) *
          (((off H z).colConst k : ℝ) * ∏ v : {v // v ≠ z}, gmean (L v) (ω v)) :=
        mul_le_mul_of_nonneg_right h3 h5
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Finset.sum_nonneg fun c hc => (hω z c hc).le)

/-- `G - z` with `j` identified with `i`, on the vertices other than `z` and `j`: two vertices are
adjacent if they are in `G`, or if one of them is `i` and the other one is a neighbour of `j`. -/
def merge (G : SimpleGraph V) (z i j : V) : SimpleGraph {v // v ≠ z ∧ v ≠ j} where
  Adj u v := u ≠ v ∧ (G.Adj u v ∨ (u.1 = i ∧ G.Adj j v) ∨ (v.1 = i ∧ G.Adj j u))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim (fun h => Or.inl h.symm) fun h => Or.inr h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] (z i j : V) :
    DecidableRel (merge G z i j).Adj := fun u v => inferInstanceAs
  (Decidable (u ≠ v ∧ (G.Adj u v ∨ (u.1 = i ∧ G.Adj j v) ∨ (v.1 = i ∧ G.Adj j u))))

variable {G : SimpleGraph V} [DecidableRel G.Adj] {z : V} {E : Finset (V × V)} {k : ℕ}

theorem wecc_del (hk : 1 ≤ k) (h : WECC (off G z) k) : WECC (del G z) k := by
  refine wecc_of_isolated (H := del G z) (z := z) (fun v h => h.2.1 rfl) hk ?_
  refine WECC.iso (G := off G z) ⟨Equiv.refl _, ?_⟩ h
  intro u v
  exact ⟨fun h => h.1, fun h => ⟨h, u.2, v.2⟩⟩

theorem wecc_mrg (hk : 1 ≤ k) {i j : V} (hj : G.Adj z j) (hi : G.Adj z i) (hij : i ≠ j)
    (h : WECC (merge G z i j) k) : WECC (mrg (del G z) i j) k := by
  refine wecc_of_isolated (z := z) ?_ hk ?_
  · rintro v ⟨-, h | ⟨h, -⟩ | ⟨-, h⟩⟩
    · exact h.1.2.1 rfl
    · exact hi.ne h
    · exact h.2.2 rfl
  refine wecc_of_isolated (z := ⟨j, hj.ne'⟩) ?_ hk ?_
  · rintro v ⟨-, h | ⟨h, -⟩ | ⟨-, h⟩⟩
    · exact h.2.1 rfl
    · exact hij h.symm
    · exact h.1.ne rfl
  refine WECC.iso (G := merge G z i j)
    ⟨⟨fun v => ⟨⟨v.1, v.2.1⟩, fun e => v.2.2 (congrArg Subtype.val e)⟩,
      fun v => ⟨v.1.1, v.1.2, fun e => v.2 (Subtype.ext e)⟩, fun _ => rfl, fun _ => rfl⟩, ?_⟩ h
  intro u v
  have hu := u.2
  have hv := v.2
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨fun e => h0 (by rw [e]), ?_⟩
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h.1.1
    · exact Or.inr (Or.inl ⟨h1, h2.1⟩)
    · exact Or.inr (Or.inr ⟨h1, h2.1⟩)
  · rintro ⟨h0, h⟩
    refine ⟨fun e => h0 (Subtype.ext e), ?_⟩
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨⟨h, hu.1, hv.1⟩, hu.2, hv.2⟩
    · exact Or.inr (Or.inl ⟨h1, h2, hj.ne', hv.1⟩)
    · exact Or.inr (Or.inr ⟨h1, h2, hj.ne', hu.1⟩)

/-- **Theorem 1.** Let `z` have degree `s` in `G`, and let `E` be the set of its non-adjacent pairs of
neighbours (`Pairs G z E`): fewer than `s` pairs, each with an end that has at most two neighbours
besides `z`. If `G - z` and the graphs obtained from it by identifying one of the pairs are weighted
`k`-ECC, then so is `G`; here `1 ≤ s ≤ 2` and `k ≥ 6`, or `s = 3` and `k ≥ 7`. -/
theorem wecc_of_removable (h : Pairs G z E) (h1 : 1 ≤ G.degree z) (h3 : G.degree z ≤ 3)
    (hk : 6 ≤ k) (hk3 : G.degree z = 3 → 7 ≤ k) (hH : WECC (off G z) k)
    (hK : ∀ b ∈ E, WECC (merge G z b.1 b.2) k) : WECC G k := by
  have hk1 : 1 ≤ k := by omega
  have hH' := wecc_del hk1 hH
  have hK' := fun b hb => wecc_mrg hk1 (h.adj₂ b hb) (h.adj₁ b hb) (h.ne b hb) (hK b hb)
  by_cases h7 : G.degree z = 3 ∧ k = 7
  · obtain ⟨hd, rfl⟩ := h7
    exact Seven.wecc_of_pairs_seven h hd hH' hK'
  · exact wecc_of_pairs h (by unfold Adm; omega) hH' hK'

end Outerplanar.Wecc.VertexRemoval
