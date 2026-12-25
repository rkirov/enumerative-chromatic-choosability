/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Top.Contract

/-!
# An elimination order by layers

In a graph without a `K₂,ₜ` **minor** the vertices other than the ends of an edge `x y` can be ordered
such that at the turn of every vertex `v` the set `T` of the vertices still to come satisfies `Turn`: it
has a connected core in the sense of `Contract.lean`, and `v` has at most `2 t` neighbours in it.

The order is built from the end, by layers around `x y`. `Lay G T D M K` describes a stage: `D` is the
part of `T` with all neighbours in `T`, `M` is the last complete layer and `K` a part of the next one. When a
component is exhausted the next one is started at any vertex.

`LayerList.cellList`: such an order is a cell list in the sense of `Order.lean`.

## Provenance

`Outerplanar/Wecc/ConnectedBoundary.md`, §2 (Codex), with the distance to the edge replaced by the
stages above, by Claude. Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {T D M K : Finset V} {v : V}
  {t : ℕ}

open Classical in
/-- The condition at the turn of `v`, when the vertices of `T` are still to come. -/
structure Turn (G : SimpleGraph V) (t : ℕ) (T : Finset V) (v : V) : Prop where
  core : ∃ S, Core G T S
  card : (T.filter fun s => G.Adj v s).card ≤ 2 * t

/-- The condition holds at every turn, for the next vertex and for all earlier ones. The head is eliminated
last. -/
def LayerList (G : SimpleGraph V) (t : ℕ) : List V → Prop
  | [] => True
  | v :: m => LayerList G t m ∧ ∀ w ∉ rest (v :: m), Turn G t (rest (v :: m)) w

theorem LayerList.head {m : List V} (h : LayerList G t (v :: m)) : Turn G t (rest (v :: m)) v :=
  h.2 v fun h' => mem_rest.mp h' List.mem_cons_self

/-- A stage of the construction. -/
structure Lay (G : SimpleGraph V) (T D M K : Finset V) : Prop where
  subD : D ⊆ T
  subM : M ⊆ T
  subK : K ⊆ T
  ne : (D ∪ M).Nonempty
  cD : IsConn G (D : Set V)
  cB : IsConn G ((D ∪ M : Finset V) : Set V)
  dM : ∀ z ∈ M, z ∉ D
  hM : D.Nonempty → ∀ z ∈ M, ∃ d ∈ D, G.Adj d z
  hM' : D = ∅ → M.card ≤ 2
  dK : ∀ z ∈ K, z ∉ D ∪ M
  hK : ∀ z ∈ K, ∃ d ∈ D ∪ M, G.Adj d z
  out : ∀ s ∈ T, ∀ b, b ∉ T → G.Adj s b → s ∈ M ∨ s ∈ K

/-- A connected set with neighbours added is connected. -/
theorem isConn_add {B K : Finset V} (hB : IsConn G (B : Set V))
    (hK : ∀ z ∈ K, ∃ d ∈ B, G.Adj d z) : IsConn G ((B ∪ K : Finset V) : Set V) := by
  induction K using Finset.induction_on with
  | empty => simpa using hB
  | insert z K _ ih =>
    obtain ⟨d, hd, hdz⟩ := hK z (mem_insert_self _ _)
    have h := isConn_union (ih fun w hw => hK w (mem_insert_of_mem hw)) (isConn_singleton G z)
      (show d ∈ ((B ∪ K : Finset V) : Set V) from mem_union_left _ hd) (Set.mem_singleton z) hdz
    have e : ((B ∪ insert z K : Finset V) : Set V) = ((B ∪ K : Finset V) : Set V) ∪ {z} := by
      ext w; simp only [coe_union, coe_insert, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff]; tauto
    rw [e]; exact h

namespace Lay

theorem core (h : Lay G T D M K) : Core G T (D ∪ M ∪ K) where
  sub := union_subset (union_subset h.subD h.subM) h.subK
  conn := isConn_add h.cB h.hK
  out s hs b hb hsb := by
    rcases h.out s hs b hb hsb with h | h
    · exact mem_union_left _ (mem_union_right _ h)
    · exact mem_union_right _ h

theorem turn (hG : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G) (h : Lay G T D M K)
    (hv : v ∉ T) : Turn G t T v := by
  classical
  refine ⟨⟨_, h.core⟩, ?_⟩
  have c : ∀ (B Z : Finset V), B.Nonempty → IsConn G (B : Set V) → B ⊆ T → (∀ z ∈ Z, z ∈ T) →
      (∀ z ∈ Z, z ∉ B ∧ ∃ d ∈ B, G.Adj d z) → (Z.filter fun s => G.Adj v s).card < t := by
    intro B Z hB cB hBT hZT hZ
    refine card_common_nbd_lt hG (D := {v}) (Y := B) (Set.singleton_nonempty v) hB
      (isConn_singleton G v) cB (fun x hx hxB => hv (hx ▸ hBT hxB)) fun z hz => ?_
    obtain ⟨hz1, hz2⟩ := mem_filter.mp hz
    exact ⟨fun e => hv ((show z = v from e) ▸ hZT z hz1), mem_nbd.mpr (hZ z hz1), v, rfl, hz2⟩
  have h1 := c (D ∪ M) K h.ne h.cB (union_subset h.subD h.subM) (fun z hz => h.subK hz)
    fun z hz => ⟨h.dK z hz, h.hK z hz⟩
  have h2 : (M.filter fun s => G.Adj v s).card < t ∨ (M.filter fun s => G.Adj v s).card ≤ 2 := by
    rcases D.eq_empty_or_nonempty with e | hne
    · exact Or.inr ((card_filter_le _ _).trans (h.hM' e))
    · exact Or.inl (c D M hne h.cD h.subD (fun z hz => h.subM hz)
        fun z hz => ⟨h.dM z hz, h.hM hne z hz⟩)
  have h3 : (T.filter fun s => G.Adj v s)
      ⊆ (M.filter fun s => G.Adj v s) ∪ K.filter fun s => G.Adj v s := by
    intro s hs
    obtain ⟨hsT, hvs⟩ := mem_filter.mp hs
    rcases h.out s hsT v hv hvs.symm with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨h, hvs⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨h, hvs⟩)
  have h4 := (card_le_card h3).trans (card_union_le _ _)
  omega

/-- The next vertex. -/
theorem next (h : Lay G T D M K) (hT : ∃ v, v ∉ T) :
    ∃ v, v ∉ T ∧ ∃ D' M' K', Lay G (insert v T) D' M' K' := by
  classical
  by_cases h1 : ∃ v, v ∉ T ∧ ∃ d ∈ D ∪ M, G.Adj d v
  · obtain ⟨v, hv, hd⟩ := h1
    have hvB : v ∉ D ∪ M := fun h' => hv (union_subset h.subD h.subM h')
    refine ⟨v, hv, D, M, insert v K, h.subD.trans (subset_insert _ _),
      h.subM.trans (subset_insert _ _), insert_subset_insert _ h.subK, h.ne, h.cD, h.cB, h.dM, h.hM,
      h.hM', ?_, ?_, ?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hvB
      · exact h.dK z hz
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hd
      · exact h.hK z hz
    · intro s hs b hb hsb
      rcases mem_insert.mp hs with rfl | hs
      · exact Or.inr (mem_insert_self _ _)
      · exact (h.out s hs b (fun h' => hb (mem_insert_of_mem h')) hsb).imp id mem_insert_of_mem
  push Not at h1
  by_cases h2 : ∃ v, v ∉ T ∧ ∃ d ∈ K, G.Adj d v
  · obtain ⟨v, hv, hd⟩ := h2
    have hB : D ∪ M ⊆ T := union_subset h.subD h.subM
    refine ⟨v, hv, D ∪ M, K, {v}, hB.trans (subset_insert _ _), h.subK.trans (subset_insert _ _),
      by simp, h.ne.mono subset_union_left, h.cB, isConn_add h.cB h.hK, h.dK, fun _ => h.hK,
      fun e => absurd h.ne (by rw [e]; exact not_nonempty_empty), ?_, ?_, ?_⟩
    · intro z hz
      rw [mem_singleton.mp hz]
      exact fun h' => hv (union_subset hB h.subK h')
    · intro z hz
      rw [mem_singleton.mp hz]
      obtain ⟨d, hd, hdv⟩ := hd
      exact ⟨d, mem_union_right _ hd, hdv⟩
    · intro s hs b hb hsb
      have hbT : b ∉ T := fun h' => hb (mem_insert_of_mem h')
      rcases mem_insert.mp hs with rfl | hs
      · exact Or.inr (mem_singleton_self _)
      · exact (h.out s hs b hbT hsb).elim
          (fun h' => absurd hsb (h1 b hbT s (mem_union_right _ h'))) Or.inl
  push Not at h2
  obtain ⟨v, hv⟩ := hT
  refine ⟨v, hv, ∅, {v}, ∅, empty_subset _, by simp, empty_subset _, by simp, by simp [IsConn], ?_,
    by simp, fun h => absurd h not_nonempty_empty, by simp, by simp, by simp, ?_⟩
  · rw [empty_union, coe_singleton]; exact isConn_singleton G v
  · intro s hs b hb hsb
    have hbT : b ∉ T := fun h' => hb (mem_insert_of_mem h')
    rcases mem_insert.mp hs with rfl | hs
    · exact Or.inl (mem_singleton_self _)
    · exact (h.out s hs b hbT hsb).elim
        (fun h' => absurd hsb (h1 b hbT s (mem_union_right _ h'))) fun h' => absurd hsb (h2 b hbT s h')

theorem start {x y : V} (h : G.Adj x y) : Lay G {x, y} ∅ {x, y} ∅ where
  subD := empty_subset _
  subM := subset_rfl
  subK := empty_subset _
  ne := by simp
  cD := by simp [IsConn]
  cB := by
    have := isConn_union (isConn_singleton G x) (isConn_singleton G y) (Set.mem_singleton x)
      (Set.mem_singleton y) h
    rw [empty_union]
    convert this using 1
    ext z; simp [or_comm]
  dM := by simp
  hM := fun h => absurd h not_nonempty_empty
  hM' := fun _ => card_le_two
  dK := by simp
  hK := by simp
  out := fun _ hs _ _ _ => Or.inl hs

theorem exists_list (hG : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G) :
    ∀ (n : ℕ) {T D M K : Finset V}, Lay G T D M K → (Tᶜ).card = n →
      ∃ l : List V, l.Nodup ∧ (∀ v, v ∈ l ↔ v ∉ T) ∧ LayerList G t l
  | 0, T, _, _, _, _, hn => by
    refine ⟨[], List.nodup_nil, fun v => ?_, trivial⟩
    have : v ∉ Tᶜ := by rw [card_eq_zero.mp hn]; exact notMem_empty v
    simpa using this
  | n + 1, T, D, M, K, h, hn => by
    obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (Tᶜ).card by omega)
    obtain ⟨v, hv, D', M', K', h'⟩ := h.next ⟨w, mem_compl.mp hw⟩
    obtain ⟨l, l1, l2, l3⟩ := exists_list hG n h' (by
      rw [compl_insert, card_erase_of_mem (mem_compl.mpr hv)]; omega)
    have hvl : v ∉ l := fun h => (l2 v).mp h (mem_insert_self _ _)
    have hr : rest (v :: l) = T := by
      ext w
      rw [mem_rest, List.mem_cons, l2, mem_insert]
      constructor
      · intro h; by_contra hw; exact h (Or.inr fun e => e.elim (fun e => h (Or.inl e)) hw)
      · rintro hw (rfl | h)
        · exact hv hw
        · exact h (Or.inr hw)
    refine ⟨v :: l, List.nodup_cons.mpr ⟨hvl, l1⟩, fun w => ?_, l3, ?_⟩
    · rw [← hr, mem_rest, not_not]
    · rw [hr]; exact fun w hw => h.turn hG hw

end Lay

/-- **The order.** -/
theorem exists_layer_order (hG : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G) {x y : V}
    (h : G.Adj x y) :
    ∃ l : List V, l.Nodup ∧ (∀ v, v ∈ l ↔ v ∉ ({x, y} : Finset V)) ∧ LayerList G t l :=
  Lay.exists_list hG _ (Lay.start h) rfl

/-- The order is a cell list. -/
theorem LayerList.cellList (hG : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G) {y : V} :
    ∀ {m : List V}, m.Nodup → y ∉ m → LayerList G t m → CellList G (3 * t + 2) m
  | [], _, _, _ => trivial
  | v :: m, hn, hy, h => by
    obtain ⟨hvm, hn'⟩ := List.nodup_cons.mp hn
    refine ⟨h.1.cellList hG hn' fun h' => hy (List.mem_cons_of_mem _ h'), ?_⟩
    obtain ⟨S, hS⟩ := h.head.core
    have hyT : y ∈ rest (v :: m) := mem_rest.mpr hy
    obtain ⟨K, h1, h2, h3⟩ := exists_cell_of_ctr hyT (fun h' => hG (isMinor_of_ctr hyT hS h'))
      (show v ∉ rest (v :: m) from fun h' => mem_rest.mp h' List.mem_cons_self)
    refine ⟨K, h1, fun w hw => ?_, h3.trans (by have := h.head.card; omega)⟩
    have := h2 w hw
    rw [mem_rest, not_not] at this
    exact List.mem_cons.mp this

end Outerplanar.Wecc.Dichotomy
