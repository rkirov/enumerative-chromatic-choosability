/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Minor.Conn
import Outerplanar.Wecc.Dichotomy.Topological

/-!
# Menger's theorem with side sets, and small separators of pairs

Separators are described by a side: `Cut G A B X` says that some set `L` disjoint from `X` and `B`
covers `A` together with `X` and that no edge leaves `L ∪ X` from `L`. This avoids paths.

* `menger`: if every such `X` has at least `n` elements, there are `n` pairwise disjoint connected
  sets meeting both `A` and `B`.
* `exists_pair_cut`: in a graph without a subdivision of `K₂,ₜ`, two distinct vertices `v`, `w` are
  separated by fewer than `t` vertices, apart from the edge `vw`.

## Provenance

Menger's theorem; the proof is the induction on the number of edges in Diestel, *Graph Theory*,
§3.3. Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset Relation

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `X` separates `A` from `B`: some side `L` contains `A ∖ X`, misses `B` and is left only
through `X`. -/
def Cut (G : SimpleGraph V) (A B X : Finset V) : Prop :=
  ∃ L : Finset V, (∀ a ∈ L, a ∉ X) ∧ (∀ a ∈ A, a ∈ L ∨ a ∈ X) ∧ (∀ a ∈ L, a ∉ B) ∧
    ∀ a ∈ L, ∀ b, G.Adj a b → b ∈ L ∨ b ∈ X

/-- `n` disjoint connected sets, each meeting `A` and `B`. -/
def Linked (G : SimpleGraph V) (A B : Finset V) (n : ℕ) : Prop :=
  ∃ C : Fin n → Set V, (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
    ∀ i, IsConn G (C i) ∧ (∃ a ∈ A, a ∈ C i) ∧ ∃ b ∈ B, b ∈ C i

theorem isConn_mono {G H : SimpleGraph V} (h : G ≤ H) {X : Set V} (hX : IsConn G X) :
    IsConn H X :=
  fun x hx y hy => by
    have hs : Step G X ≤ Step H X := fun _ _ hs => ⟨h hs.1, hs.2⟩
    exact ReflTransGen.mono hs _ _ (hX x hx y hy)

theorem isConn_union_of_mem {G : SimpleGraph V} {X Y : Set V} (hX : IsConn G X) (hY : IsConn G Y)
    {x : V} (hx : x ∈ X) (hy : x ∈ Y) : IsConn G (X ∪ Y) := by
  refine isConn_of_base (Or.inl hx) ?_
  rintro z (hz | hz)
  · exact reflTransGen_mono Set.subset_union_left (hX x hx z hz)
  · exact reflTransGen_mono Set.subset_union_right (hY x hy z hz)

/-- A connected set stays inside a set which its edges cannot leave. -/
theorem conn_subset {G : SimpleGraph V} {X : Set V} (hX : IsConn G X) {P : V → Prop} {x : V}
    (hx : x ∈ X) (hP : P x) (h : ∀ a b, G.Adj a b → P a → P b) : ∀ y ∈ X, P y := by
  intro y hy
  have := hX x hx y hy
  clear hy
  induction this with
  | refl => exact hP
  | tail _ hs ih => exact h _ _ hs.1 ih

/-- The edges of `G` other than `xy` with an end in `S`. -/
def touching (G : SimpleGraph V) (S : Finset V) (x y : V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ (a ∈ S ∨ b ∈ S) ∧ ¬ (a = x ∧ b = y) ∧ ¬ (a = y ∧ b = x)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.1.symm, fun e => h.2.2.2 ⟨e.2, e.1⟩,
    fun e => h.2.2.1 ⟨e.2, e.1⟩⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

theorem touching_le (G : SimpleGraph V) (S : Finset V) (x y : V) : touching G S x y ≤ G :=
  fun _ _ h => h.1

theorem touching_lt {G : SimpleGraph V} (S : Finset V) {x y : V} (h : G.Adj x y) :
    touching G S x y < G :=
  lt_of_le_of_ne (touching_le G S x y) fun e => by
    have h' : (touching G S x y).Adj x y := by rw [e]; exact h
    exact h'.2.2.1 ⟨rfl, rfl⟩

/-- The combination step: two linkages meeting `insert x X` and `insert y X`. -/
theorem linked_glue {G : SimpleGraph V} {A B L X : Finset V} {x y : V} {n : ℕ} (hxy : G.Adj x y)
    (hLX : ∀ a ∈ L, a ∉ X) (hA : ∀ a ∈ A, a ∈ L ∨ a ∈ X) (hB : ∀ a ∈ L, a ∉ B)
    (hL : ∀ a ∈ L, ∀ b, G.Adj a b → (b ∈ L ∨ b ∈ X) ∨ (a = x ∧ b = y))
    (hx : x ∈ L) (hyX : y ∉ X) (hc : X.card + 1 = n)
    (h₁ : Linked (touching G L x y) A (insert x X) n)
    (h₂ : Linked (touching G (univ \ (L ∪ X)) x y) (insert y X) B n) : Linked G A B n := by
  have hxX : x ∉ X := hLX x hx
  obtain ⟨C, dC, hC⟩ := h₁
  obtain ⟨D, dD, hD⟩ := h₂
  have hCs : ∀ i, ∀ p ∈ C i, p ∈ L ∨ p ∈ X := by
    intro i
    obtain ⟨cc, ⟨a, ha, haC⟩, -⟩ := hC i
    refine conn_subset cc haC (hA a ha) ?_
    rintro p q ⟨hpq, ht, h1, h2⟩ hp
    rcases ht with hp' | hq
    · exact (hL p hp' q hpq).resolve_right h1
    · exact Or.inl hq
  have hDs : ∀ i, ∀ p ∈ D i, p ∉ L := by
    intro i
    obtain ⟨cd, -, ⟨b, hb, hbD⟩⟩ := hD i
    refine conn_subset cd hbD (fun h => hB b h hb) ?_
    rintro p q ⟨hpq, ht, h1, h2⟩ hp hq
    rcases ht with hp' | hq'
    · rcases hL q hq p hpq.symm with h | h
      · simp only [mem_sdiff, mem_univ, true_and, mem_union] at hp'
        exact hp' h
      · exact h2 ⟨h.2, h.1⟩
    · simp only [mem_sdiff, mem_univ, true_and, mem_union] at hq'
      exact hq' (Or.inl hq)
  choose c hcX hcC using fun i => (hC i).2.2
  choose d hdX hdD using fun i => (hD i).2.1
  have ci : Function.Injective c := fun i j e => by
    by_contra hne
    exact Set.disjoint_left.mp (dC i j hne) (hcC i) (e ▸ hcC j)
  have di : Function.Injective d := fun i j e => by
    by_contra hne
    exact Set.disjoint_left.mp (dD i j hne) (hdD i) (e ▸ hdD j)
  have cs : ∀ p ∈ insert x X, ∃ i, c i = p := by
    have : univ.image c = insert x X := by
      refine eq_of_subset_of_card_le (fun p hp => ?_) ?_
      · obtain ⟨i, -, rfl⟩ := mem_image.mp hp; exact hcX i
      · rw [card_image_of_injective _ ci, card_insert_of_notMem hxX, card_univ, Fintype.card_fin, hc]
    intro p hp
    rw [← this] at hp
    obtain ⟨i, -, h⟩ := mem_image.mp hp
    exact ⟨i, h⟩
  have ds : ∀ p ∈ insert y X, ∃ i, d i = p := by
    have : univ.image d = insert y X := by
      refine eq_of_subset_of_card_le (fun p hp => ?_) ?_
      · obtain ⟨i, -, rfl⟩ := mem_image.mp hp; exact hdX i
      · rw [card_image_of_injective _ di, card_insert_of_notMem hyX, card_univ, Fintype.card_fin, hc]
    intro p hp
    rw [← this] at hp
    obtain ⟨i, -, h⟩ := mem_image.mp hp
    exact ⟨i, h⟩
  -- the matching
  have hπ : ∀ i, ∃ j, (c i = x ∧ d j = y) ∨ (c i ∈ X ∧ d j = c i) := by
    intro i
    rcases mem_insert.mp (hcX i) with h | h
    · obtain ⟨j, hj⟩ := ds y (mem_insert_self _ _)
      exact ⟨j, Or.inl ⟨h, hj⟩⟩
    · obtain ⟨j, hj⟩ := ds (c i) (mem_insert_of_mem h)
      exact ⟨j, Or.inr ⟨h, hj⟩⟩
  choose π hπ using hπ
  have πi : ∀ i j, π i = π j → i = j := by
    intro i j e
    apply ci
    rcases hπ i with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hπ j with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [h1, h3]
    · rw [← e, h2] at h4; exact absurd (h4 ▸ h3) hyX
    · rw [e, h4] at h2; exact absurd (h2 ▸ h1) hyX
    · rw [← h2, ← h4, e]
  -- the only common points
  have hcom : ∀ i j p, p ∈ C i → p ∈ D j → p = c i ∧ p = d j ∧ p ∈ X := by
    intro i j p hp hq
    have hpX : p ∈ X := (hCs i p hp).resolve_left (hDs j p hq)
    refine ⟨?_, ?_, hpX⟩
    · obtain ⟨l, hl⟩ := cs p (mem_insert_of_mem hpX)
      by_contra hne
      have : l ≠ i := by rintro rfl; exact hne hl.symm
      exact Set.disjoint_left.mp (dC l i this) (hl ▸ hcC l) hp
    · obtain ⟨l, hl⟩ := ds p (mem_insert_of_mem hpX)
      by_contra hne
      have : l ≠ j := by rintro rfl; exact hne hl.symm
      exact Set.disjoint_left.mp (dD l j this) (hl ▸ hdD l) hq
  have hx' : ∀ i j p, p ∈ C i → p ∈ D (π j) → i = j := by
    intro i j p hp hq
    obtain ⟨h1, h2, h3⟩ := hcom i (π j) p hp hq
    apply ci
    rcases hπ j with ⟨-, h5⟩ | ⟨-, h5⟩
    · rw [h2, h5] at h3; exact absurd h3 hyX
    · rw [← h1, h2, h5]
  refine ⟨fun i => C i ∪ D (π i), ?_, fun i => ⟨?_, ?_, ?_⟩⟩
  · intro i j hne
    rw [Set.disjoint_left]
    rintro p (hp | hp) (hq | hq)
    · exact Set.disjoint_left.mp (dC i j hne) hp hq
    · exact hne (hx' i j p hp hq)
    · exact hne (hx' j i p hq hp).symm
    · exact Set.disjoint_left.mp (dD _ _ fun e => hne (πi i j e)) hp hq
  · have c1 := isConn_mono (touching_le _ _ _ _) (hC i).1
    have c2 := isConn_mono (touching_le _ _ _ _) (hD (π i)).1
    rcases hπ i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact isConn_union c1 c2 (hcC i) (hdD _) (by rw [h1, h2]; exact hxy)
    · exact isConn_union_of_mem c1 c2 (hcC i) (h2 ▸ hdD (π i))
  · obtain ⟨a, ha, h⟩ := (hC i).2.1; exact ⟨a, ha, Or.inl h⟩
  · obtain ⟨b, hb, h⟩ := (hD (π i)).2.2; exact ⟨b, hb, Or.inr h⟩

/-- **Menger's theorem.** -/
theorem menger (n : ℕ) (G : SimpleGraph V) : ∀ A B : Finset V,
    (∀ X, Cut G A B X → n ≤ X.card) → Linked G A B n := by
  induction G using WellFoundedLT.induction with
  | ind G ih =>
  intro A B h
  by_cases hE : ∃ x y, G.Adj x y
  swap
  · push Not at hE
    have hc : n ≤ (A ∩ B).card := h _ ⟨A \ B, fun a ha h => (mem_sdiff.mp ha).2 (mem_inter.mp h).2,
      fun a ha => by by_cases hb : a ∈ B <;> simp [ha, hb], fun a ha => (mem_sdiff.mp ha).2,
      fun a _ b hab => absurd hab (hE a b)⟩
    obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq hc
    let f := T.equivFinOfCardEq hTc
    refine ⟨fun i => {((f.symm i : T) : V)}, fun i j hij => ?_, fun i => ⟨isConn_singleton _ _,
      ⟨_, (mem_inter.mp (hT (f.symm i).2)).1, rfl⟩, ⟨_, (mem_inter.mp (hT (f.symm i).2)).2, rfl⟩⟩⟩
    rw [Set.disjoint_singleton]
    exact fun e => hij (f.symm.injective (Subtype.ext e))
  obtain ⟨x, y, hxy⟩ := hE
  by_cases h' : ∀ X, Cut (touching G univ x y) A B X → n ≤ X.card
  · obtain ⟨C, dC, hC⟩ := ih _ (touching_lt univ hxy) A B h'
    exact ⟨C, dC, fun i => ⟨isConn_mono (touching_le _ _ _ _) (hC i).1, (hC i).2⟩⟩
  push Not at h'
  obtain ⟨X, ⟨L, hLX, hA, hB, hL⟩, hXn⟩ := h'
  -- it suffices to treat one orientation of the edge
  have key : ∀ x y, G.Adj x y →
      (∀ a ∈ L, ∀ b, G.Adj a b → (b ∈ L ∨ b ∈ X) ∨ (a = x ∧ b = y)) →
      x ∈ L → y ∉ L → y ∉ X → Linked G A B n := by
    intro x y hxy hL hx hyL hyX
    have hxX := hLX x hx
    have hc : X.card + 1 = n := by
      refine le_antisymm hXn ?_
      rw [← card_insert_of_notMem hxX]
      refine h _ ⟨L.erase x, fun a ha => ?_, fun a ha => ?_, fun a ha => hB a (mem_of_mem_erase ha),
        fun a ha b hab => ?_⟩
      · rw [mem_insert, not_or]
        exact ⟨ne_of_mem_erase ha, hLX a (mem_of_mem_erase ha)⟩
      · by_cases e : a = x
        · exact Or.inr (e ▸ mem_insert_self _ _)
        · exact (hA a ha).imp (fun h => mem_erase.mpr ⟨e, h⟩) mem_insert_of_mem
      · have := (hL a (mem_of_mem_erase ha) b hab).resolve_right fun e => ne_of_mem_erase ha e.1
        by_cases e : b = x
        · exact Or.inr (e ▸ mem_insert_self _ _)
        · exact this.imp (fun h => mem_erase.mpr ⟨e, h⟩) mem_insert_of_mem
    refine linked_glue hxy hLX hA hB hL hx hyX hc (ih _ (touching_lt L hxy) _ _ ?_)
      (ih _ (touching_lt _ hxy) _ _ ?_)
    · rintro Z ⟨M, hMZ, hAM, hMX, hM⟩
      refine h Z ⟨M ∩ L, fun a ha => hMZ a (mem_inter.mp ha).1, fun a ha => ?_,
        fun a ha => hB a (mem_inter.mp ha).2, fun a ha b hab => ?_⟩
      · refine (hAM a ha).imp (fun h => mem_inter.mpr ⟨h, ?_⟩) id
        exact (hA a ha).resolve_right fun h' => hMX a h (mem_insert_of_mem h')
      · obtain ⟨haM, haL⟩ := mem_inter.mp ha
        have hax : a ≠ x := fun e => hMX a haM (e ▸ mem_insert_self _ _)
        have hay : a ≠ y := fun e => hyL (e ▸ haL)
        have hb := (hL a haL b hab).resolve_right fun e => hax e.1
        refine (hM a haM b ⟨hab, Or.inl haL, fun e => hax e.1, fun e => hay e.1⟩).imp
          (fun h => mem_inter.mpr ⟨h, ?_⟩) id
        exact hb.resolve_right fun h' => hMX b h (mem_insert_of_mem h')
    · rintro Z ⟨M, hMZ, hAM, hMB, hM⟩
      have hXM : ∀ a ∈ X, a ∉ Z → a ∈ M := fun a ha hz =>
        (hAM a (mem_insert_of_mem ha)).resolve_right hz
      refine h Z ⟨(L ∪ X ∪ M) \ Z, fun a ha => (mem_sdiff.mp ha).2, fun a ha => ?_, fun a ha => ?_,
        fun a ha b hab => ?_⟩
      · by_cases hz : a ∈ Z
        · exact Or.inr hz
        · refine Or.inl (mem_sdiff.mpr ⟨mem_union_left _ (mem_union.mpr (hA a ha)), hz⟩)
      · obtain ⟨h1, h2⟩ := mem_sdiff.mp ha
        rcases mem_union.mp h1 with h1 | h1
        · rcases mem_union.mp h1 with h1 | h1
          · exact hB a h1
          · exact hMB a (hXM a h1 h2)
        · exact hMB a h1
      · by_cases hz : b ∈ Z
        · exact Or.inr hz
        refine Or.inl (mem_sdiff.mpr ⟨?_, hz⟩)
        obtain ⟨h1, h2⟩ := mem_sdiff.mp ha
        by_cases haL : a ∈ L
        · rcases hL a haL b hab with h | h
          · exact mem_union_left _ (mem_union.mpr h)
          · refine mem_union_right _ ((hAM b ?_).resolve_right hz)
            rw [h.2]; exact mem_insert_self _ _
        · have haM : a ∈ M := by
            rcases mem_union.mp h1 with h1 | h1
            · exact hXM a ((mem_union.mp h1).resolve_left haL) h2
            · exact h1
          by_cases hb : b ∈ L ∪ X
          · exact mem_union_left _ hb
          · refine mem_union_right _ ((hM a haM b ⟨hab, Or.inr (mem_sdiff.mpr ⟨mem_univ _, hb⟩),
              fun e => haL (e.1 ▸ hx), fun e => hb (mem_union_left _ (e.2 ▸ hx))⟩).resolve_right hz)
  -- the edge leaves `L`, in one of the two directions
  have hbad : ∃ a ∈ L, ∃ b, G.Adj a b ∧ b ∉ L ∧ b ∉ X := by
    by_contra hno
    push Not at hno
    refine absurd (h X ⟨L, hLX, hA, hB, fun a ha b hab => ?_⟩) (by omega)
    by_contra hb
    rw [not_or] at hb
    exact hb.2 (hno a ha b hab hb.1)
  obtain ⟨a, ha, b, hab, hbL, hbX⟩ := hbad
  have hor : (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
    by_contra hno
    rw [not_or] at hno
    exact (hL a ha b ⟨hab, Or.inl (mem_univ _), hno.1, hno.2⟩).elim hbL hbX
  refine key a b hab (fun p hp q hpq => ?_) ha hbL hbX
  by_cases h1 : p = a ∧ q = b
  · exact Or.inr h1
  · refine Or.inl (hL p hp q ⟨hpq, Or.inl (mem_univ _), ?_, ?_⟩)
    · rintro ⟨rfl, rfl⟩
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h1 ⟨rfl, rfl⟩
      · exact hbL hp
    · rintro ⟨rfl, rfl⟩
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hbL hp
      · exact h1 ⟨rfl, rfl⟩

/-- **Small separators.** Without a subdivision of `K₂,ₜ`, two distinct vertices are separated by
fewer than `t` vertices, apart from the edge between them. -/
theorem exists_pair_cut {G : SimpleGraph V} {t : ℕ} (hG : ¬ HasTopK2t G t) {v w : V}
    (hvw : v ≠ w) : ∃ X C : Finset V, X.card < t ∧ v ∈ C ∧ w ∉ C ∧ v ∉ X ∧ w ∉ X ∧
      (∀ a ∈ C, a ∉ X) ∧ ∀ a ∈ C, ∀ b, b ∉ C → G.Adj a b → b ∈ X ∨ (a = v ∧ b = w) := by
  classical
  let H := restrict G {z | z ≠ v ∧ z ≠ w}
  let A := univ.filter fun z => G.Adj v z ∧ z ≠ w
  let B := univ.filter fun z => G.Adj w z ∧ z ≠ v
  by_cases h : ∀ X, Cut H A B X → t ≤ X.card
  · refine absurd ?_ hG
    obtain ⟨C, dC, hC⟩ := menger t H A B h
    refine ⟨v, w, C, hvw, dC, fun i => ?_⟩
    obtain ⟨cc, ⟨a, ha, haC⟩, ⟨b, hb, hbC⟩⟩ := hC i
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    have hin : ∀ y ∈ C i, y ≠ v ∧ y ≠ w :=
      conn_subset cc haC ⟨ha'.1.ne', ha'.2⟩ fun p q hpq _ => hpq.2.2
    exact ⟨fun hv => (hin v hv).1 rfl, fun hw => (hin w hw).2 rfl,
      isConn_mono (restrict_le _ _) cc, ⟨a, haC, ha'.1⟩, ⟨b, hbC, hb'.1⟩⟩
  push Not at h
  obtain ⟨X, ⟨L, hLX, hA, hB, hL⟩, hX⟩ := h
  refine ⟨(X.erase v).erase w, (insert v L).erase w,
    ((card_erase_le.trans card_erase_le).trans_lt hX), mem_erase.mpr ⟨hvw, mem_insert_self _ _⟩,
    fun h => (mem_erase.mp h).1 rfl, by simp, by simp, ?_, ?_⟩
  · intro a ha hx
    simp only [mem_erase, mem_insert] at ha hx
    exact ha.2.elim hx.2.1 fun h => hLX a h hx.2.2
  · intro a ha b hb hab
    simp only [mem_erase, mem_insert, not_and, not_or] at ha hb ⊢
    by_cases hbw : b = w
    · by_cases hav : a = v
      · exact Or.inr ⟨hav, hbw⟩
      · exact absurd (mem_filter.mpr ⟨mem_univ _, (hbw ▸ hab).symm, hav⟩)
          (hB a (ha.2.resolve_left hav))
    · obtain ⟨hbv, hbL⟩ := hb hbw
      refine Or.inl ⟨hbw, hbv, ?_⟩
      by_cases hav : a = v
      · exact (hA b (mem_filter.mpr ⟨mem_univ _, hav ▸ hab, hbw⟩)).resolve_left hbL
      · exact (hL a (ha.2.resolve_left hav) b ⟨hab, ⟨hav, ha.1⟩, ⟨hbv, hbw⟩⟩).resolve_left hbL

end Outerplanar.Wecc.Dichotomy
