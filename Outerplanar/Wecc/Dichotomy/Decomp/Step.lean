/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Decomp.Search
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# One step of the decomposition

The constants `decQ`, `decM`, `decB`, `decP`, and `exists_step`: a set `Y` with at most `decM t`
neighbours contains a nonempty set `X` of bounded size such that every component `Y'` of `Y \ X` has
at most `decM t` neighbours, and either has fewer neighbours than `Y` or sees at most one neighbour
of `Y`.

* `exists_reduce`: if `Y` has more than `2 t + 4` neighbours, a balanced separator of `nbd G Y`
  gives the first alternative.
* `exists_separate`: otherwise, for all pairs `u, v` of neighbours of `Y`, hit all connected sets of
  `Y` touching both. This gives the second alternative.

## Provenance

Paper proof: `ai_research_notes/MINOR_DICHOTOMY_STAGE3_PROOF.md`, Lemma 3 (Claude, 2026-12-22).
Balanced separators are standard (Robertson–Seymour).
Formalized by Claude.
-/

namespace Outerplanar.Wecc.Dichotomy

open Finset Relation

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t : ℕ}

/-- The size of the separators for all pairs of at most `2 t + 4` vertices. -/
def decQ (t : ℕ) : ℕ := (2 * t + 4) ^ 2 * t ^ 2

/-- The bound for the neighbourhoods. -/
def decM (t : ℕ) : ℕ := decQ t + 2

/-- The bound for the bags. -/
def decB (t : ℕ) : ℕ := decQ t + 2 * t + 5

/-- The bound for the pair multiplicity. -/
def decP (t : ℕ) : ℕ := t * decM t

/-- `X` splits `Y`: every connected subset of `Y \ X` closed up to `nbd G Y ∪ X` has at most
`decM t` neighbours, and either fewer neighbours than `Y` or at most one neighbour in `nbd G Y`. -/
def Splits (G : SimpleGraph V) (t : ℕ) (Y X : Finset V) : Prop :=
  ∀ Y' : Finset V, Y'.Nonempty → IsConn G (Y' : Set V) → Y' ⊆ Y \ X → nbd G Y' ⊆ nbd G Y ∪ X →
    (nbd G Y').card ≤ decM t ∧ ((nbd G Y').card < (nbd G Y).card ∨
      ∀ u ∈ nbd G Y, ∀ v ∈ nbd G Y, u ∈ nbd G Y' → v ∈ nbd G Y' → u = v)

/-- A connected set together with some of its neighbours is connected. -/
theorem isConn_union_nbd {Y Z : Finset V} (hY : Y.Nonempty) (cY : IsConn G (Y : Set V))
    (hZ : Z ⊆ nbd G Y) : IsConn G ((Y ∪ Z : Finset V) : Set V) := by
  obtain ⟨a, ha⟩ := hY
  have hsub : (Y : Set V) ⊆ ((Y ∪ Z : Finset V) : Set V) := by
    exact_mod_cast subset_union_left
  refine isConn_of_base (x₀ := a) (hsub (mem_coe.mpr ha)) fun z hz => ?_
  rcases mem_union.mp (mem_coe.mp hz) with h | h
  · exact reflTransGen_mono hsub (cY a ha z h)
  · obtain ⟨_, y, hy, hyz⟩ := mem_nbd.mp (hZ h)
    exact (reflTransGen_mono hsub (cY a ha y hy)).tail ⟨hyz, hz⟩

/-- The reduction step. -/
theorem exists_reduce (hG : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G) {Y : Finset V}
    (hY : Y.Nonempty) (hS : (nbd G Y).card ≤ decM t) (hS' : 2 * t + 4 < (nbd G Y).card) :
    ∃ X ⊆ Y, X.Nonempty ∧ X.card ≤ t + 2 ∧ Splits G t Y X := by
  obtain ⟨y₀, hy₀⟩ := hY
  set S := nbd G Y with hSdef
  obtain ⟨X₀, hX₀, hhit⟩ := exists_hitting hG 1
    (fun K => IsConn G (K : Set V) ∧ S.card < 2 * (K ∩ S).card) (fun K hK => ⟨by
      have h1 : 0 < (K ∩ S).card := by have := hK.2; omega
      exact (card_pos.mp h1).mono inter_subset_left, hK.1⟩) (by
    intro 𝒦 hd hm
    refine card_le_one.mpr fun K hK L hL => ?_
    by_contra hne
    have h1 := (hm K hK).2
    have h2 := (hm L hL).2
    have h3 : Disjoint (K ∩ S) (L ∩ S) := Finset.disjoint_left.mpr fun x hx hx' =>
      hne (hd K hK L hL x (mem_inter.mp hx).1 (mem_inter.mp hx').1)
    have h4 := card_le_card (union_subset (inter_subset_right (s₁ := K) (s₂ := S))
      (inter_subset_right (s₁ := L) (s₂ := S)))
    rw [card_union_of_disjoint h3] at h4
    omega)
  rw [one_mul] at hX₀
  refine ⟨insert y₀ (X₀ ∩ Y), insert_subset hy₀ inter_subset_right, insert_nonempty _ _, ?_, ?_⟩
  · exact (card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_le_card inter_subset_left).trans hX₀))
  intro Y' hY' cY' hsub hN
  have hbal : 2 * ((nbd G Y' ∩ S) \ X₀).card ≤ S.card := by
    by_contra hlt
    have hZ : nbd G Y' \ X₀ ⊆ nbd G Y' := sdiff_subset
    obtain ⟨x, hx, hxX⟩ := hhit (Y' ∪ (nbd G Y' \ X₀)) ⟨isConn_union_nbd hY' cY' hZ, by
      have : ((nbd G Y' ∩ S) \ X₀).card ≤ ((Y' ∪ (nbd G Y' \ X₀)) ∩ S).card := by
        refine card_le_card fun x hx => ?_
        simp only [mem_sdiff, mem_inter, mem_union] at hx ⊢
        exact ⟨Or.inr ⟨hx.1.1, hx.2⟩, hx.1.2⟩
      omega⟩
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨h1, h2⟩ := mem_sdiff.mp (hsub hx)
      exact h2 (mem_insert_of_mem (mem_inter.mpr ⟨hxX, h1⟩))
    · exact (mem_sdiff.mp hx).2 hxX
  have hcard : (nbd G Y').card ≤ ((nbd G Y' ∩ S) \ X₀).card + (t + 2) := by
    have h1 : nbd G Y' ⊆ ((nbd G Y' ∩ S) \ X₀) ∪ insert y₀ X₀ := by
      intro x hx
      by_cases hxX : x ∈ X₀
      · exact mem_union_right _ (mem_insert_of_mem hxX)
      rcases mem_union.mp (hN hx) with h | h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hx, h⟩, hxX⟩)
      · rcases mem_insert.mp h with rfl | h
        · exact mem_union_right _ (mem_insert_self _ _)
        · exact absurd (mem_inter.mp h).1 hxX
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    have h3 := card_insert_le y₀ X₀
    omega
  have hlt : (nbd G Y').card < S.card := by omega
  exact ⟨hlt.le.trans hS, Or.inl hlt⟩

/-- The separation step. -/
theorem exists_separate (hG : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G)
    {Y : Finset V} (hY : Y.Nonempty) (hS : (nbd G Y).card ≤ 2 * t + 4) :
    ∃ X ⊆ Y, X.Nonempty ∧ X.card ≤ decQ t + 1 ∧ Splits G t Y X := by
  obtain ⟨y₀, hy₀⟩ := hY
  set S := nbd G Y with hSdef
  have hpair : ∀ e : V × V, ∃ X : Finset V, X.card ≤ t ^ 2 ∧ (e.1 ≠ e.2 →
      ∀ K : Finset V, K.Nonempty → IsConn G (K : Set V) → e.1 ∈ nbd G K → e.2 ∈ nbd G K →
        ∃ x ∈ K, x ∈ X) := by
    rintro ⟨u, v⟩
    by_cases huv : u = v
    · exact ⟨∅, by simp, fun h => absurd huv h⟩
    have ht : 1 ≤ t := (card_packing_lt hG huv (𝒦 := ∅)
      (fun _ h => absurd h (notMem_empty _)) (fun _ h => absurd h (notMem_empty _)))
    obtain ⟨X, hX, hhit⟩ := exists_hitting hG (t - 1)
      (fun K => K.Nonempty ∧ IsConn G (K : Set V) ∧ u ∈ nbd G K ∧ v ∈ nbd G K)
      (fun K hK => ⟨hK.1, hK.2.1⟩)
      (fun 𝒦 hd hm => Nat.le_sub_one_of_lt (card_packing_lt hG huv hd fun K hK => (hm K hK).2))
    refine ⟨X, hX.trans ?_, fun _ K h1 h2 h3 h4 => hhit K ⟨h1, h2, h3, h4⟩⟩
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rw [Nat.add_sub_cancel]
    nlinarith
  choose X hX hhit using hpair
  have hcard : (insert y₀ (((S ×ˢ S).biUnion X) ∩ Y)).card ≤ decQ t + 1 := by
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (card_le_card inter_subset_left).trans ?_
    refine (card_biUnion_le_card_mul _ _ _ fun e _ => hX e).trans ?_
    rw [card_product, decQ, sq (2 * t + 4)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hS hS)
  refine ⟨insert y₀ (((S ×ˢ S).biUnion X) ∩ Y), insert_subset hy₀ inter_subset_right,
    insert_nonempty _ _, hcard, ?_⟩
  intro Y' hY' cY' hsub hN
  have hone : ∀ u ∈ S, ∀ v ∈ S, u ∈ nbd G Y' → v ∈ nbd G Y' → u = v := by
    intro u hu v hv hu' hv'
    by_contra huv
    obtain ⟨x, hx, hxX⟩ := hhit (u, v) huv Y' hY' cY' hu' hv'
    obtain ⟨h1, h2⟩ := mem_sdiff.mp (hsub hx)
    exact h2 (mem_insert_of_mem (mem_inter.mpr
      ⟨mem_biUnion.mpr ⟨(u, v), mem_product.mpr ⟨hu, hv⟩, hxX⟩, h1⟩))
  refine ⟨?_, Or.inr hone⟩
  have h1 : (nbd G Y' ∩ S).card ≤ 1 := card_le_one.mpr fun u hu v hv =>
    hone u (mem_inter.mp hu).2 v (mem_inter.mp hv).2 (mem_inter.mp hu).1 (mem_inter.mp hv).1
  have h2 : nbd G Y' ⊆ (nbd G Y' ∩ S) ∪ insert y₀ (((S ×ˢ S).biUnion X) ∩ Y) := by
    intro x hx
    rcases mem_union.mp (hN hx) with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨hx, h⟩)
    · exact mem_union_right _ h
  have h3 := (card_le_card h2).trans (card_union_le _ _)
  rw [decM]
  omega

/-- **One step** (Lemma 3). -/
theorem exists_step (hG : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G) {Y : Finset V}
    (hY : Y.Nonempty) (hS : (nbd G Y).card ≤ decM t) :
    ∃ X ⊆ Y, X.Nonempty ∧ (nbd G Y).card + X.card ≤ decB t ∧ Splits G t Y X := by
  rcases Nat.lt_or_ge (2 * t + 4) (nbd G Y).card with h | h
  · obtain ⟨X, h1, h2, h3, h4⟩ := exists_reduce hG hY hS h
    refine ⟨X, h1, h2, ?_, h4⟩
    rw [decM] at hS
    rw [decB]
    omega
  · obtain ⟨X, h1, h2, h3, h4⟩ := exists_separate hG hY h
    refine ⟨X, h1, h2, ?_, h4⟩
    rw [decB]
    omega

end Outerplanar.Wecc.Dichotomy
