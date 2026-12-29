/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.VertexRemoval.K24.Finish
import Outerplanar.Wecc.VertexRemoval.Isolated
import Outerplanar.Wecc.Hanging
import Outerplanar.Wecc.K33

/-!
# Graphs without a `K₂,₄` minor are weighted `k`-ECC for `k ≥ 7`

* `minor_of_branch`: minors of a minor, given by its branch sets;
* `exists_pairs`: a vertex of degree 1, 2 or 3 is removable (`Pairs`) or satisfies the alternatives
  in `Stuck.fact`;
* `wecc_glue`: gluing at a cut vertex;
* `wecc_of_not_K24`: **every finite graph without a `K₂,₄` minor is weighted `k`-ECC for every
  `k ≥ 7`**, and `ecc_of_not_K24`: it is `k`-ECC.

The proof is an induction on the number of vertices. If the graph has no isolated vertex, no cut
vertex and no removable vertex, it is `K₅` or `K₃,₃` (`stuck_iso`).

See `Outerplanar/Wecc/VertexRemoval.md`, §6. Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.VertexRemoval.K24

open Finset Relation Outerplanar.Wecc.Dichotomy

/-! ### Minors -/

section Minors

variable {V W X : Type} {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph X}

/-- A minor of `H` is a minor of `G` if `H` is a minor of `G` with branch sets `φ`. -/
theorem minor_of_branch (φ : W → Set V) (hn : ∀ w, (φ w).Nonempty)
    (hd : ∀ w w', w ≠ w' → ∀ x ∈ φ w, x ∉ φ w') (hc : ∀ w, IsConn G (φ w))
    (ha : ∀ w w', H.Adj w w' → ∃ x ∈ φ w, ∃ y ∈ φ w', G.Adj x y) (h : IsMinor K H) :
    IsMinor K G := by
  obtain ⟨B, bn, bd, bc, ba⟩ := h
  have key : ∀ x w w' (p : H.Walk w w'), (∀ u ∈ p.support, u ∈ B x) → ∀ a ∈ φ w, ∀ b ∈ φ w',
      ReflTransGen (Step G {v | ∃ w ∈ B x, v ∈ φ w}) a b := by
    intro x w w' p
    induction p with
    | nil =>
      intro hp a ha b hb
      exact reflTransGen_mono (T' := {v | ∃ w ∈ B x, v ∈ φ w})
        (fun v hv => ⟨_, hp _ (by simp), hv⟩) (hc _ a ha b hb)
    | @cons u v w huv p ih =>
      intro hp a haa b hb
      obtain ⟨c, hcc, d, hd', hcd⟩ := ha u v huv
      have hu : u ∈ B x := hp u (by simp)
      have hv : v ∈ B x := hp v (by simp)
      refine ReflTransGen.trans (reflTransGen_mono (T' := {v | ∃ w ∈ B x, v ∈ φ w})
        (fun v hv => ⟨u, hu, hv⟩) (hc u a haa c hcc)) ?_
      exact ReflTransGen.head ⟨hcd, v, hv, hd'⟩
        (ih (fun y hy => hp y (by simp [hy])) d hd' b hb)
  refine ⟨fun x => {v | ∃ w ∈ B x, v ∈ φ w}, fun x => ?_, fun x x' hne v => ?_, fun x a ha' b hb => ?_,
    fun x x' hx => ?_⟩
  · obtain ⟨w, hw⟩ := bn x
    obtain ⟨v, hv⟩ := hn w
    exact ⟨v, w, hw, hv⟩
  · rintro ⟨w, hw, hv⟩ ⟨w', hw', hv'⟩
    by_cases e : w = w'
    · exact bd x x' hne w hw (e ▸ hw')
    · exact hd w w' e v hv hv'
  · obtain ⟨w, hw, haw⟩ := ha'
    obtain ⟨w', hw', hbw⟩ := hb
    obtain ⟨p, hp⟩ := bc x w hw w' hw'
    exact exists_walk_of_reflTransGen (key x w w' p hp a haw b hbw) ⟨w, hw, haw⟩
  · obtain ⟨w, hw, w', hw', h⟩ := ba x x' hx
    obtain ⟨a, haw, b, hbw, hab⟩ := ha w w' h
    exact ⟨a, ⟨w, hw, haw⟩, b, ⟨w', hw', hbw⟩, hab⟩

theorem Free.comap (hG : Free G) {e : W → V} (he : Function.Injective e) : Free (G.comap e) :=
  fun h => hG (minor_of_branch (fun w => {e w}) (fun _ => Set.singleton_nonempty _)
    (fun _ _ hne _ hx hx' => hne (he (hx.symm.trans hx'))) (fun _ => isConn_singleton G _)
    (fun w w' h => ⟨e w, rfl, e w', rfl, h⟩) h)

variable [DecidableEq V]

theorem Free.merge (hG : Free G) {z i j : V} (hi : G.Adj z i) (hj : G.Adj z j) :
    Free (merge G z i j) := by
  intro h
  refine hG (minor_of_branch (fun w => if w.1 = i then {i, z, j} else {w.1}) (fun w => ?_)
    (fun _ _ hne _ hx hx' => ?_) (fun w => ?_) (fun w w' hww => ?_) h)
  · by_cases e : w.1 = i
    · rw [ite_eq_left e]; exact ⟨i, by simp⟩
    · rw [ite_eq_right e]; exact ⟨w.1, rfl⟩
  · rename_i w w' x
    have hne' : w.1 ≠ w'.1 := fun e => hne (Subtype.ext e)
    by_cases e : w.1 = i
    · have e' : w'.1 ≠ i := fun e' => hne' (e.trans e'.symm)
      simp only [ite_eq_left e, ite_eq_right e', Set.mem_insert_iff, Set.mem_singleton_iff] at hx hx'
      rcases hx with rfl | rfl | rfl
      exacts [e' hx'.symm, w'.2.1 hx'.symm, w'.2.2 hx'.symm]
    · by_cases e' : w'.1 = i
      · simp only [ite_eq_right e, ite_eq_left e', Set.mem_insert_iff, Set.mem_singleton_iff] at hx hx'
        rcases hx' with rfl | rfl | rfl
        exacts [e hx.symm, w.2.1 hx.symm, w.2.2 hx.symm]
      · simp only [ite_eq_right e, ite_eq_right e', Set.mem_singleton_iff] at hx hx'
        exact hne' (hx.symm.trans hx')
  · by_cases e : w.1 = i
    · rw [ite_eq_left e]
      refine isConn_of_base (x₀ := z) (by simp) ?_
      rintro y (rfl | rfl | rfl)
      · exact ReflTransGen.single ⟨hi, by simp⟩
      · exact ReflTransGen.refl
      · exact ReflTransGen.single ⟨hj, by simp⟩
    · rw [ite_eq_right e]; exact isConn_singleton G _
  · have hself : ∀ w : {v // v ≠ z ∧ v ≠ j}, w.1 ∈ (if w.1 = i then {i, z, j} else {w.1} : Set V) :=
      fun w => by
        by_cases e : w.1 = i
        · rw [ite_eq_left e, e]; simp
        · rw [ite_eq_right e]; rfl
    have hjm : ∀ w : {v // v ≠ z ∧ v ≠ j}, w.1 = i →
        j ∈ (if w.1 = i then {i, z, j} else {w.1} : Set V) := fun w e => by
      rw [ite_eq_left e]; simp
    obtain ⟨-, h | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hww
    · exact ⟨_, hself w, _, hself w', h⟩
    · exact ⟨j, hjm w h1, _, hself w', h2⟩
    · exact ⟨_, hself w, j, hjm w' h1, h2.symm⟩

end Minors

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Removable vertices -/

theorem neighborFinset_eq (z : V) : G.neighborFinset z = nbd G {z} := by
  ext w
  rw [SimpleGraph.mem_neighborFinset, mem_nb]

theorem degree_eq (z : V) : G.degree z = (nbd G {z}).card := by
  rw [← neighborFinset_eq, SimpleGraph.card_neighborFinset_eq_degree]

theorem del_degree {z b : V} (h : G.Adj z b) (hb : ¬ 4 ≤ (nbd G {b}).card) :
    (del G z).degree b ≤ 2 := by
  have : nbd (del G z) {b} ⊆ (nbd G {b}).erase z := fun w hw => by
    have := mem_nb.mp hw
    exact mem_erase.mpr ⟨this.2.2, mem_nb.mpr this.1⟩
  have := card_le_card this
  rw [card_erase_of_mem (mem_nb.mpr h.symm)] at this
  rw [degree_eq]
  omega

/-- A vertex of degree 1, 2 or 3 is removable, or it is one of the two exceptions. -/
theorem exists_pairs {z : V} (h1 : 1 ≤ (nbd G {z}).card) (h3 : (nbd G {z}).card ≤ 3)
    (hA : ¬ ∃ u v, G.Adj z u ∧ G.Adj z v ∧ u ≠ v ∧ ¬ G.Adj u v ∧ 4 ≤ (nbd G {u}).card ∧
      4 ≤ (nbd G {v}).card)
    (hB : ¬ ((nbd G {z}).card = 3 ∧ ∀ u v, G.Adj z u → G.Adj z v → ¬ G.Adj u v)) :
    ∃ E, Pairs G z E := by
  classical
  let idx := Fintype.equivFin V
  have hidx : ∀ i j, i ≠ j → idx i < idx j ∨ idx j < idx i := fun i j h =>
    lt_or_gt_of_ne fun e => h (idx.injective e)
  let E : Finset (V × V) := univ.filter fun p => G.Adj z p.1 ∧ G.Adj z p.2 ∧ p.1 ≠ p.2 ∧
    ¬ G.Adj p.1 p.2 ∧ ¬ 4 ≤ (nbd G {p.2}).card ∧ (4 ≤ (nbd G {p.1}).card ∨ idx p.1 < idx p.2)
  have hE : ∀ p, p ∈ E ↔ G.Adj z p.1 ∧ G.Adj z p.2 ∧ p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧
      ¬ 4 ≤ (nbd G {p.2}).card ∧ (4 ≤ (nbd G {p.1}).card ∨ idx p.1 < idx p.2) := fun p => by
    simp [E]
  have hasymm : ∀ i j, (i, j) ∈ E → (j, i) ∉ E := by
    intro i j h h'
    obtain ⟨-, -, -, -, h5, h6⟩ := (hE _).mp h
    obtain ⟨-, -, -, -, h5', h6'⟩ := (hE _).mp h'
    exact absurd (h6.resolve_left h5') (lt_asymm (h6'.resolve_left h5))
  refine ⟨E, ?_, ?_, ?_, ?_, ?_, hasymm, ?_, ?_⟩
  · exact fun b hb => ((hE b).mp hb).1
  · exact fun b hb => ((hE b).mp hb).2.1
  · exact fun b hb => ((hE b).mp hb).2.2.1
  · exact fun b hb h => ((hE b).mp hb).2.2.2.1 h.symm
  · intro i j hi hj hij
    by_cases h : G.Adj i j
    · exact Or.inl h
    refine Or.inr ?_
    rw [hE, hE]
    by_cases h4 : 4 ≤ (nbd G {i}).card
    · by_cases h4' : 4 ≤ (nbd G {j}).card
      · exact absurd ⟨i, j, hi, hj, hij, h, h4, h4'⟩ hA
      · exact Or.inl ⟨hi, hj, hij, h, h4', Or.inl h4⟩
    · by_cases h4' : 4 ≤ (nbd G {j}).card
      · exact Or.inr ⟨hj, hi, hij.symm, fun e => h e.symm, h4, Or.inl h4'⟩
      · rcases hidx i j hij with h' | h'
        · exact Or.inl ⟨hi, hj, hij, h, h4', Or.inr h'⟩
        · exact Or.inr ⟨hj, hi, hij.symm, fun e => h e.symm, h4, Or.inr h'⟩
  · -- the number of pairs
    set O := (nbd G {z}).offDiag.filter fun p => ¬ G.Adj p.1 p.2 with hO
    have hsub : E ∪ E.image Prod.swap ⊆ O := by
      intro p hp
      rw [hO, mem_filter, mem_offDiag]
      rcases mem_union.mp hp with hp | hp
      · obtain ⟨h1, h2, h3, h4, -⟩ := (hE p).mp hp
        exact ⟨⟨mem_nb.mpr h1, mem_nb.mpr h2, h3⟩, h4⟩
      · obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
        obtain ⟨h1, h2, h3, h4, -⟩ := (hE q).mp hq
        exact ⟨⟨mem_nb.mpr h2, mem_nb.mpr h1, h3.symm⟩, fun h => h4 h.symm⟩
    have hdis : Disjoint E (E.image Prod.swap) := by
      rw [disjoint_left]
      rintro ⟨i, j⟩ hp hp'
      obtain ⟨⟨a, b⟩, hq, e⟩ := mem_image.mp hp'
      simp only [Prod.swap_prod_mk, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact hasymm _ _ hp hq
    have hc := card_le_card hsub
    rw [card_union_of_disjoint hdis, card_image_of_injective _ Prod.swap_injective] at hc
    have hOc : O.card ≤ (nbd G {z}).offDiag.card := card_filter_le _ _
    rw [offDiag_card] at hOc
    rw [degree_eq]
    by_cases h : (nbd G {z}).card = 3
    · have : ∃ u v, G.Adj z u ∧ G.Adj z v ∧ G.Adj u v := by
        by_contra hno
        push Not at hno
        exact hB ⟨h, hno⟩
      obtain ⟨u, v, hu, hv, huv⟩ := this
      have hsub2 : O ⊆ ((nbd G {z}).offDiag.erase (u, v)).erase (v, u) := by
        intro p hp
        obtain ⟨h1, h2⟩ := mem_filter.mp hp
        refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, h1⟩⟩
        · rintro rfl; exact h2 huv.symm
        · rintro rfl; exact h2 huv
      have h5 := card_le_card hsub2
      rw [card_erase_of_mem (mem_erase.mpr ⟨fun e => huv.ne (Prod.mk.inj e).2,
          mem_offDiag.mpr ⟨mem_nb.mpr hv, mem_nb.mpr hu, huv.ne'⟩⟩),
        card_erase_of_mem (mem_offDiag.mpr ⟨mem_nb.mpr hu, mem_nb.mpr hv, huv.ne⟩), offDiag_card,
        h] at h5
      omega
    · obtain h | h : (nbd G {z}).card = 1 ∨ (nbd G {z}).card = 2 := by omega
      all_goals
        rw [h] at hOc ⊢
        omega
  · intro b hb
    obtain ⟨-, h2, -, -, h5, -⟩ := (hE b).mp hb
    exact del_degree h2 h5

/-! ### Gluing at a cut vertex -/

theorem isHangingBlock {T S : Finset V} {r : V} (hr : r ∈ T) (hd : Disjoint T S)
    (h : ∀ s ∈ S, ∀ y ∈ T, G.Adj s y → y = r) :
    IsHangingBlock G T r (fun i => (S.equivFin.symm i : V))
      (G.comap (Fin.cons r fun i => (S.equivFin.symm i : V))) where
  hw := hr
  hinj := fun _ _ e => S.equivFin.symm.injective (Subtype.ext e)
  hxS := fun j h' => disjoint_left.mp hd h' (S.equivFin.symm j).2
  hold := fun j y hy => by
    simp only [SimpleGraph.comap_adj, Fin.cons_succ, Fin.cons_zero]
    exact ⟨fun e => ⟨h _ (S.equivFin.symm j).2 y hy e, h _ (S.equivFin.symm j).2 y hy e ▸ e⟩,
      fun e => e.1 ▸ e.2⟩
  hnew := fun j j' => by simp only [SimpleGraph.comap_adj, Fin.cons_succ]

theorem image_equivFin (S : Finset V) :
    univ.image (fun i => (S.equivFin.symm i : V)) = S := by
  ext v
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact (S.equivFin.symm i).2
  · exact fun hv => ⟨S.equivFin ⟨v, hv⟩, by simp⟩

theorem cons_injective {S : Finset V} {r : V} (hr : r ∉ S) :
    Function.Injective (Fin.cons r fun i => (S.equivFin.symm i : V) : Fin (S.card + 1) → V) := by
  rw [Fin.cons_injective_iff]
  refine ⟨?_, fun _ _ e => S.equivFin.symm.injective (Subtype.ext e)⟩
  rintro ⟨i, hi⟩
  exact hr (hi ▸ (S.equivFin.symm i).2)

/-- **Gluing at a cut vertex.** -/
theorem wecc_glue {k : ℕ} (hk : 4 ≤ k) {S : Finset V} {r v : V} (hS : S.Nonempty) (hr : r ∉ S)
    (hN : nbd G S ⊆ {r}) (hv : v ∉ S) (hvr : v ≠ r)
    (ih : ∀ m < Fintype.card V, ∀ e : Fin m → V, Function.Injective e → WECC (G.comap e) k) :
    WECC G k := by
  refine wecc_of_earBlockBuilt_of_four_le G hk ?_
  have b0 : EarBlockBuilt G 1 k {r} := by
    have := EarBlockBuilt.pendant (G := G) (m₀ := 1) (k := k) ∅ r (by simp) .empty (by simp)
    simpa using this
  set S₁ := univ \ (insert r S) with hS₁
  have hc : (insert r S).card = S.card + 1 := card_insert_of_notMem hr
  have hle : (insert r S).card ≤ Fintype.card V := card_le_univ _
  have hc₁ : S₁.card + (S.card + 1) = Fintype.card V := by
    rw [hS₁, card_sdiff_of_subset (subset_univ _), card_univ, hc]; omega
  have hv1 : 1 ≤ S₁.card := card_pos.mpr ⟨v, by simp [hS₁, hv, hvr]⟩
  have hS1 : 1 ≤ S.card := card_pos.mpr hS
  have hr1 : r ∉ S₁ := by simp [hS₁]
  have b1 := EarBlockBuilt.block (G := G) (m₀ := 1) (k := k) {r} r S₁.card _ _
    (ih _ (by omega) _ (cons_injective hr1))
    (isHangingBlock (mem_singleton_self r) (disjoint_singleton_left.mpr hr1)
      fun _ _ y hy _ => mem_singleton.mp hy) b0
  rw [image_equivFin] at b1
  have b2 := EarBlockBuilt.block (G := G) (m₀ := 1) (k := k) ({r} ∪ S₁) r S.card _ _
    (ih _ (by omega) _ (cons_injective hr))
    (isHangingBlock (by simp) (by
        rw [disjoint_left]
        intro w hw hwS
        simp only [mem_union, mem_singleton, hS₁, mem_sdiff, mem_univ, true_and, mem_insert,
          not_or] at hw
        rcases hw with rfl | hw
        exacts [hr hwS, hw.2 hwS]) (by
        intro s hs y hy hsy
        by_contra hne
        have hyS : y ∉ S := by
          simp only [mem_union, mem_singleton, hS₁, mem_sdiff, mem_univ, true_and, mem_insert,
            not_or] at hy
          rcases hy with hy | hy
          exacts [absurd hy hne, hy.2]
        exact hne (mem_singleton.mp (hN (mem_nbd.mpr ⟨hyS, s, hs, hsy⟩))))) b1
  rw [image_equivFin] at b2
  have hu : ({r} ∪ S₁ ∪ S : Finset V) = univ := by
    ext w
    simp only [mem_union, mem_singleton, hS₁, mem_sdiff, mem_univ, true_and, mem_insert, iff_true]
    tauto
  rwa [hu] at b2

/-- Complete graphs are weighted `k`-ECC. -/
theorem wecc_top {k : ℕ} (hk : 4 ≤ k) (r : ℕ) : WECC (⊤ : SimpleGraph (Fin (r + 1))) k := by
  refine wecc_of_earBlockBuilt_of_four_le _ hk ?_
  have b0 : EarBlockBuilt (⊤ : SimpleGraph (Fin (r + 1))) 1 k {0} := by
    have := EarBlockBuilt.pendant (G := (⊤ : SimpleGraph (Fin (r + 1)))) (m₀ := 1) (k := k) ∅ 0
      (by simp) .empty (by simp)
    simpa using this
  have b1 := EarBlockBuilt.clique (G := (⊤ : SimpleGraph (Fin (r + 1)))) (m₀ := 1) (k := k) {0} 0
    (by simp) r Fin.succ (Fin.succ_injective r) (by simp [Fin.succ_ne_zero]) b0 (by
      intro j y hy
      rw [mem_singleton.mp hy]
      simp [Fin.succ_ne_zero]) (by simp)
  have hu : ({0} ∪ univ.image Fin.succ : Finset (Fin (r + 1))) = univ := by
    ext w
    refine Fin.cases (by simp) (fun j => by simp) w
  rwa [hu] at b1

/-! ### The theorem -/

/-- **Every finite graph without a `K₂,₄` minor is weighted `k`-ECC for every `k ≥ 7`.** -/
theorem wecc_of_not_K24 {k : ℕ} (hk : 7 ≤ k) :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin 4)) G → WECC G k := by
  intro V _ _ G _ hG
  induction hn : Fintype.card V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
  subst hn
  rcases isEmpty_or_nonempty V with hV | hV
  · refine wecc_of_earBlockBuilt_of_four_le G (by omega) ?_
    rw [univ_eq_empty]
    exact .empty
  -- isolated vertices
  by_cases hiso : ∃ z, ∀ v, ¬ G.Adj z v
  · obtain ⟨z, hz⟩ := hiso
    exact wecc_of_isolated hz (by omega) (ih _ (Fintype.card_subtype_lt (x := z) (by simp)) (off G z)
      (Free.comap hG Subtype.val_injective) rfl)
  push Not at hiso
  -- cut vertices
  by_cases htwo : ∀ S : Finset V, S.Nonempty → (∃ v, v ∉ S ∧ v ∉ nbd G S) → 2 ≤ (nbd G S).card
  swap
  · push Not at htwo
    obtain ⟨S, hS, ⟨v, hvS, hvN⟩, hc⟩ := htwo
    have ih' : ∀ m < Fintype.card V, ∀ e : Fin m → V, Function.Injective e →
        WECC (G.comap e) k := fun m hm e he =>
      ih m hm (G.comap e) (Free.comap hG he) (Fintype.card_fin m)
    rcases (nbd G S).eq_empty_or_nonempty with h0 | ⟨r, hr⟩
    · obtain ⟨u, hu⟩ := hiso v
      have huS : u ∉ S := fun h => hvN (mem_nbd.mpr ⟨hvS, u, h, hu.symm⟩)
      exact wecc_glue (by omega) hS hvS (by rw [h0]; exact empty_subset _) huS hu.ne' ih'
    · refine wecc_glue (by omega) hS (notMem_of_mem_nbd hr) (fun x hx => ?_) hvS ?_ ih'
      · exact mem_singleton.mpr (card_le_one.mp (by omega) x hx r hr)
      · rintro rfl; exact hvN hr
  have hd1 : ∀ z, 1 ≤ (nbd G {z}).card := fun z => by
    obtain ⟨v, hv⟩ := hiso z
    exact card_pos.mpr ⟨v, mem_nb.mpr hv⟩
  -- removable vertices
  by_cases hrem : ∃ z E, Pairs G z E ∧ (nbd G {z}).card ≤ 3
  · obtain ⟨z, E, hE, h3⟩ := hrem
    refine wecc_of_removable hE (by rw [degree_eq]; exact hd1 z) (by rwa [degree_eq]) (by omega)
      (fun _ => hk) ?_ fun b hb => ?_
    · exact ih _ (Fintype.card_subtype_lt (x := z) (by simp)) (off G z)
        (Free.comap hG Subtype.val_injective) rfl
    · exact ih _ (Fintype.card_subtype_lt (x := z) (by simp)) (merge G z b.1 b.2)
        (Free.merge hG (hE.adj₁ b hb) (hE.adj₂ b hb)) rfl
  -- the two remaining graphs
  have hs : Stuck G := ⟨htwo, fun z h3 => by
    by_contra hno
    rw [not_or] at hno
    obtain ⟨E, hE⟩ := exists_pairs (hd1 z) h3 hno.1 hno.2
    exact hrem ⟨z, E, hE, h3⟩⟩
  rcases stuck_iso hs hG with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact WECC.iso e.symm (wecc_top (by omega) 4)
  · exact WECC.iso e.symm (wecc_K33 (by omega))

/-- **Every finite graph without a `K₂,₄` minor is `k`-ECC for every `k ≥ 7`.** -/
theorem ecc_of_not_K24 {k : ℕ} (hk : 7 ≤ k) (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin 4)) G) : G.ECCAt k :=
  (wecc_of_not_K24 hk G h).eccAt

end Outerplanar.Wecc.VertexRemoval.K24
