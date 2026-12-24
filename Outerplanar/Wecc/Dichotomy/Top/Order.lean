/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Decomp.Basic
import Outerplanar.Wecc.Dichotomy.Top.Menger

/-!
# An elimination order with small cells

In a graph without a subdivision of `K₂,ₜ` the vertices outside a given pair can be eliminated one
at a time such that every vertex `v`, at its turn, lies in a set `K` of `v` and eliminated vertices
with at most `2 t + 2` neighbours (`exists_elim_order`). Lists are written with the vertex eliminated
last at the head.

The point is `exists_cell`: for every nonempty `S` some set `K` with at most `2 t` neighbours meets
`S` in exactly one vertex. Take `K` of least size with at most `2 t` neighbours and meeting `S`. If
it contains two vertices of `S`, a small separator of these two cuts `K` into two smaller sets,
whose numbers of neighbours add up to at most `|N(K)| + 2 t`.

## Provenance

The order replaces the tree decomposition of Weißauer (arXiv:1702.04245) used in the first version
of `TopologicalDichotomy.md`. In the language of generalised colouring numbers it bounds the
`∞`-admissibility, a notion used by Dvořák (*A stronger structure theorem for excluded topological
minors*, arXiv:1209.0129), who relates it to clique-sums of graphs with few vertices of large degree.
Argument and formalization by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t : ℕ}

theorem exists_cell (hG : ¬ HasTopK2t G t) {S : Finset V} (hS : S.Nonempty) :
    ∃ K : Finset V, ∃ v ∈ S, v ∈ K ∧ (∀ w ∈ K, w ∈ S → w = v) ∧ (nbd G K).card ≤ 2 * t := by
  classical
  let 𝒦 : Finset (Finset V) := univ.filter fun K => (∃ v ∈ S, v ∈ K) ∧ (nbd G K).card ≤ 2 * t
  have h𝒦 : 𝒦.Nonempty := by
    obtain ⟨v, hv⟩ := hS
    refine ⟨univ, mem_filter.mpr ⟨mem_univ _, ⟨v, hv, mem_univ _⟩, ?_⟩⟩
    have : nbd G (univ : Finset V) = ∅ :=
      eq_empty_of_forall_notMem fun z hz => (mem_nbd.mp hz).1 (mem_univ _)
    simp [this]
  obtain ⟨K, hK, hmin⟩ := exists_min_image 𝒦 card h𝒦
  obtain ⟨⟨v, hvS, hvK⟩, hN⟩ := (mem_filter.mp hK).2
  refine ⟨K, v, hvS, hvK, fun w hwK hwS => ?_, hN⟩
  by_contra hwv
  obtain ⟨X, C, hX, hvC, hwC, hvX, hwX, hCX, hC⟩ := exists_pair_cut hG (Ne.symm hwv)
  set K₁ := K ∩ C
  set K₂ := (K \ C) \ X
  have hK₁ : K₁.card < K.card :=
    card_lt_card ⟨inter_subset_left, fun h => hwC (mem_inter.mp (h hwK)).2⟩
  have hK₂ : K₂.card < K.card :=
    card_lt_card ⟨sdiff_subset.trans sdiff_subset, fun h =>
      (mem_sdiff.mp (mem_sdiff.mp (h hvK)).1).2 hvC⟩
  have hw₂ : w ∈ K₂ := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hwK, hwC⟩, hwX⟩
  have hv₁ : v ∈ K₁ := mem_inter.mpr ⟨hvK, hvC⟩
  have n₁ : 2 * t < (nbd G K₁).card := by
    by_contra h
    have := hmin K₁ (mem_filter.mpr ⟨mem_univ _, ⟨v, hvS, hv₁⟩, not_lt.mp h⟩)
    omega
  have n₂ : 2 * t < (nbd G K₂).card := by
    by_contra h
    have := hmin K₂ (mem_filter.mpr ⟨mem_univ _, ⟨w, hwS, hw₂⟩, not_lt.mp h⟩)
    omega
  have s₁ : nbd G K₁ ⊆ insert w (X ∪ nbd G K ∩ C) := by
    intro z hz
    obtain ⟨hz1, a, ha, haz⟩ := mem_nbd.mp hz
    obtain ⟨haK, haC⟩ := mem_inter.mp ha
    simp only [mem_insert, mem_union, mem_inter]
    by_cases hzC : z ∈ C
    · have hzK : z ∉ K := fun h => hz1 (mem_inter.mpr ⟨h, hzC⟩)
      exact Or.inr (Or.inr ⟨mem_nbd.mpr ⟨hzK, a, haK, haz⟩, hzC⟩)
    · rcases hC a haC z hzC haz with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h.2
  have s₂ : nbd G K₂ ⊆ insert v (X ∪ nbd G K \ C) := by
    intro z hz
    obtain ⟨hz1, a, ha, haz⟩ := mem_nbd.mp hz
    obtain ⟨ha', haX⟩ := mem_sdiff.mp ha
    obtain ⟨haK, haC⟩ := mem_sdiff.mp ha'
    simp only [mem_insert, mem_union, mem_sdiff]
    by_cases hzC : z ∈ C
    · rcases hC z hzC a haC haz.symm with h | h
      · exact absurd h haX
      · exact Or.inl h.1
    · by_cases hzX : z ∈ X
      · exact Or.inr (Or.inl hzX)
      · have hzK : z ∉ K := fun h => hz1 (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h, hzC⟩, hzX⟩)
        exact Or.inr (Or.inr ⟨mem_nbd.mpr ⟨hzK, a, haK, haz⟩, hzC⟩)
  have c₁ := (card_le_card s₁).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) 1))
  have c₂ := (card_le_card s₂).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) 1))
  have c₃ := card_inter_add_card_sdiff (nbd G K) C
  omega

/-- Every vertex of the list lies in a set of itself and later entries with at most `q`
neighbours. The head is eliminated last. -/
def CellList (G : SimpleGraph V) (q : ℕ) : List V → Prop
  | [] => True
  | v :: m => CellList G q m ∧ ∃ K : Finset V, v ∈ K ∧ (∀ w ∈ K, w = v ∨ w ∈ m) ∧
      (nbd G K).card ≤ q

/-- **The elimination order.** -/
theorem exists_elim_order (hG : ¬ HasTopK2t G t) (P : Finset V) :
    ∃ l : List V, l.Nodup ∧ (∀ v, v ∈ l ↔ v ∉ P) ∧ CellList G (2 * t + P.card) l := by
  suffices H : ∀ n (m : List V), m.Nodup → (∀ v ∈ m, v ∉ P) → CellList G (2 * t + P.card) m →
      (univ.filter fun v => v ∉ P ∧ v ∉ m).card = n →
      ∃ l : List V, l.Nodup ∧ (∀ v, v ∈ l ↔ v ∉ P) ∧ CellList G (2 * t + P.card) l from
    H _ [] List.nodup_nil (by simp) trivial rfl
  intro n
  induction n with
  | zero =>
    intro m hm hP hc h0
    refine ⟨m, hm, fun v => ⟨hP v, fun hv => ?_⟩, hc⟩
    by_contra h
    have hmem : v ∈ univ.filter fun v => v ∉ P ∧ v ∉ m := mem_filter.mpr ⟨mem_univ v, hv, h⟩
    rw [card_eq_zero.mp h0] at hmem
    exact notMem_empty _ hmem
  | succ n ih =>
    intro m hm hP hc hn
    have hne : (univ.filter fun v => v ∉ P ∧ v ∉ m).Nonempty := card_pos.mp (by omega)
    obtain ⟨K, v, hv, hvK, hK, hN⟩ := exists_cell hG hne
    obtain ⟨hvP, hvm⟩ := (mem_filter.mp hv).2
    refine ih (v :: m) (List.nodup_cons.mpr ⟨hvm, hm⟩) ?_ ⟨hc, K \ P, ?_, ?_, ?_⟩ ?_
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hvP
      · exact hP w hw
    · exact mem_sdiff.mpr ⟨hvK, hvP⟩
    · intro w hw
      obtain ⟨hwK, hwP⟩ := mem_sdiff.mp hw
      by_cases hwm : w ∈ m
      · exact Or.inr hwm
      · exact Or.inl (hK w hwK (mem_filter.mpr ⟨mem_univ _, hwP, hwm⟩))
    · have : nbd G (K \ P) ⊆ nbd G K ∪ P := by
        intro z hz
        obtain ⟨hz1, a, ha, haz⟩ := mem_nbd.mp hz
        by_cases hzP : z ∈ P
        · exact mem_union_right _ hzP
        · exact mem_union_left _ (mem_nbd.mpr ⟨fun h => hz1 (mem_sdiff.mpr ⟨h, hzP⟩), a,
            (mem_sdiff.mp ha).1, haz⟩)
      exact (card_le_card this).trans ((card_union_le _ _).trans (Nat.add_le_add_right hN _))
    · have : (univ.filter fun w => w ∉ P ∧ w ∉ v :: m)
          = (univ.filter fun w => w ∉ P ∧ w ∉ m).erase v := by
        ext w; simp only [mem_filter, mem_univ, true_and, mem_erase, List.mem_cons, not_or]; tauto
      rw [this, card_erase_of_mem hv, hn, Nat.add_sub_cancel]

end Outerplanar.Wecc.Dichotomy
