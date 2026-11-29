/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.BlockModel
import Outerplanar.Statements

/-!
# Graphs with a block decomposition are built by pendant vertices and ears

* `earBuilt_of_blockDecomp`: a graph `G` with a block decomposition `BlockDecomp G ι` (blocks that
  are polygon dissections or single edges, arranged in a tree) is `EarBuilt G 1 univ`.
* `ecc_of_blocks_of_four_le`: such a graph is `k`-ECC for every `k ≥ 4`.

`ecc_of_earBuilt_of_four_le` (`Outerplanar/Statements.lean`) proves `k`-ECC for `k ≥ 4` for graphs
built by pendant vertices and ears on edges, and `earBuilt_of_isDissection` supplies such a
construction for a single polygon dissection. This file closes the remaining gap at cut vertices:
for graphs given by their block decomposition, the blocks are added one at a time.

The proof has two parts.

* **A block glued at one vertex** (`Glued.earBuilt_union`). If `U` is already built and a polygon
  dissection `H` is embedded by `ψ` so that it meets `U` exactly in `ψ 0` and has no other edges to
  `U`, then `U` together with the block is built. This adapts the proof of
  `earBuilt_of_gapClosed`: for a gap-closed vertex set `S ∋ 0` of the block, `0` is never strictly
  inside a chord, and it is the largest element only when `S = {0}`.
* **Greedy assembly** (`BlockDecomp.Inv`). Starting from `U = ∅`, keep the invariant that `U` is
  built, that every block lies in `U` or meets it in at most one vertex, and that two vertices of
  `U` connected in `G` are connected through the edges of the blocks lying in `U`. If some block
  meets `U` in exactly one vertex, add it as a glued block (the tree condition of the
  decomposition forbids other edges to `U`); otherwise every vertex outside `U` has no neighbour
  in `U` and is added as a pendant vertex.

Formalized by Claude.
-/

namespace Outerplanar

open Finset SimpleGraph

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### A block glued to a built set at one vertex -/

section Glued

variable {N : ℕ} [NeZero N]

/-- The block `H`, embedded by `ψ`, meets `U` exactly in `ψ 0`, and its only edges to `U` end at
`ψ 0`. -/
structure Glued (G : SimpleGraph V) (H : SimpleGraph (Fin N)) (ψ : Fin N → V) (U : Finset V) :
    Prop where
  inj : Function.Injective ψ
  mem0 : ψ 0 ∈ U
  out : ∀ a, ψ a ∈ U → a = 0
  adj : ∀ a b, G.Adj (ψ a) (ψ b) ↔ H.Adj a b
  nbr : ∀ a, a ≠ 0 → ∀ y ∈ U, G.Adj (ψ a) y → y = ψ 0

variable {H : SimpleGraph (Fin N)} {ψ : Fin N → V} {U : Finset V}

/-- A pendant vertex of the block is a pendant vertex of `G`. -/
theorem Glued.pendant (hg : Glued G H ψ U) {S : Finset (Fin N)} (h0 : (0 : Fin N) ∈ S)
    (hS : EarBuilt G 1 (U ∪ S.image ψ)) {z : Fin N} (hz : z ∉ S)
    (hdeg : ∀ s ∈ S, ∀ s' ∈ S, H.Adj z s → H.Adj z s' → s = s') :
    EarBuilt G 1 (U ∪ (insert z S).image ψ) := by
  have hz0 : z ≠ 0 := fun h => hz (h ▸ h0)
  have hzU : ψ z ∉ U ∪ S.image ψ := by
    simp only [mem_union, mem_image, not_or, not_exists, not_and]
    exact ⟨fun h => hz0 (hg.out z h), fun s hs e => hz (hg.inj e ▸ hs)⟩
  have heq : U ∪ (insert z S).image ψ = insert (ψ z) (U ∪ S.image ψ) := by
    rw [image_insert, union_insert]
  rw [heq]
  refine EarBuilt.pendant _ _ hzU hS (Finset.card_le_one.2 fun y hy y' hy' => ?_)
  -- every neighbour of `ψ z` in the built set is the image of a neighbour of `z` in `S`
  have key : ∀ y ∈ (U ∪ S.image ψ).filter (G.Adj (ψ z)), ∃ s ∈ S, H.Adj z s ∧ ψ s = y := by
    intro y hy
    obtain ⟨hy, hadj⟩ := mem_filter.1 hy
    obtain ⟨s, hs, rfl⟩ : ∃ s ∈ S, ψ s = y := by
      rcases mem_union.1 hy with hy | hy
      · exact ⟨0, h0, (hg.nbr z hz0 y hy hadj).symm⟩
      · exact mem_image.1 hy
    exact ⟨s, hs, (hg.adj z s).1 hadj, rfl⟩
  obtain ⟨s, hs, hzs, rfl⟩ := key y hy
  obtain ⟨s', hs', hzs', rfl⟩ := key y' hy'
  rw [hdeg s hs s' hs' hzs hzs']

/-- An ear of the block is an ear of `G`. -/
theorem Glued.ear (hg : Glued G H ψ U) {S : Finset (Fin N)} (h0 : (0 : Fin N) ∈ S)
    (hS : EarBuilt G 1 (U ∪ S.image ψ)) {m : ℕ} (hm : 1 ≤ m) {a b : Fin N} (ha : a ∈ S)
    (hb : b ∈ S) (hab : H.Adj a b) {x : Fin m → Fin N} (hinj : Function.Injective x)
    (hxS : ∀ j, x j ∉ S) (hx0 : ∀ j, x j ≠ 0)
    (hold : ∀ j, ∀ y ∈ S, H.Adj (x j) y ↔ (j.val = 0 ∧ y = a) ∨ (j.val + 1 = m ∧ y = b))
    (hnew : ∀ j j', H.Adj (x j) (x j') ↔ j.val + 1 = j'.val ∨ j'.val + 1 = j.val) :
    EarBuilt G 1 (U ∪ (S ∪ univ.image x).image ψ) := by
  have heq : U ∪ (S ∪ univ.image x).image ψ = (U ∪ S.image ψ) ∪ univ.image (ψ ∘ x) := by
    rw [image_union, image_image, union_assoc]
  rw [heq]
  refine EarBuilt.ear _ m hm hm (ψ a) (ψ b) (mem_union_right _ (mem_image_of_mem ψ ha))
    (mem_union_right _ (mem_image_of_mem ψ hb)) ((hg.adj a b).2 hab) (ψ ∘ x)
    (hg.inj.comp hinj) ?_ hS ?_ (fun j j' => (hg.adj _ _).trans (hnew j j'))
  · intro j hj
    rcases mem_union.1 hj with hj | hj
    · exact hx0 j (hg.out _ hj)
    · obtain ⟨s, hs, e⟩ := mem_image.1 hj
      exact hxS j (hg.inj e ▸ hs)
  · intro j y hy
    by_cases hyS : ∃ s ∈ S, ψ s = y
    · obtain ⟨s, hs, rfl⟩ := hyS
      rw [Function.comp_apply, hg.adj, hold j s hs, hg.inj.eq_iff, hg.inj.eq_iff]
    · have hyU : y ∈ U := by
        rcases mem_union.1 hy with hy | hy
        · exact hy
        · exact absurd (mem_image.1 hy) hyS
      constructor
      · intro h
        exact absurd ⟨0, h0, (hg.nbr _ (hx0 j) y hyU h).symm⟩ hyS
      · rintro (⟨-, rfl⟩ | ⟨-, rfl⟩)
        · exact absurd ⟨a, ha, rfl⟩ hyS
        · exact absurd ⟨b, hb, rfl⟩ hyS

/-- **A gap-closed vertex set `S ∋ 0` of a block glued to a built set `U` at `ψ 0`** is built
together with `U`. The proof follows `earBuilt_of_gapClosed`. -/
theorem Glued.earBuilt_of_gapClosed (hg : Glued G H ψ U) (hU : EarBuilt G 1 U)
    (hcross : ∀ a b c d : Fin N, a < b → b < c → c < d → H.Adj a c → ¬ H.Adj b d)
    (S : Finset (Fin N)) (hS : GapClosed H S) (h0 : (0 : Fin N) ∈ S) :
    EarBuilt G 1 (U ∪ S.image ψ) := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
  obtain ⟨hgap, hend⟩ := hS
  by_cases hc : ∃ a ∈ S, ∃ b ∈ S, a < b ∧ H.Adj a b ∧ ∃ x ∈ S, a < x ∧ x < b
  · -- an ear: take a chord with the fewest elements of `S` strictly inside
    obtain ⟨a₀, ha₀, b₀, hb₀, hab₀, hadj₀, hx₀⟩ := hc
    obtain ⟨⟨a, b⟩, hp, hmin'⟩ := Finset.exists_min_image
      ((S ×ˢ S).filter fun p => p.1 < p.2 ∧ H.Adj p.1 p.2 ∧ ∃ x ∈ S, p.1 < x ∧ x < p.2)
      (fun p => (S.filter fun x => p.1 < x ∧ x < p.2).card)
      ⟨(a₀, b₀), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha₀, hb₀⟩, hab₀, hadj₀, hx₀⟩⟩
    obtain ⟨hab', hab, hadj, x₀, hx₀, hx₀'⟩ := Finset.mem_filter.1 hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.1 hab'
    simp only at ha hb hab hadj hx₀' hmin'
    -- minimality: a shorter chord inside `[a, b]` has nothing strictly inside
    have hmin : ∀ a' ∈ S, ∀ b' ∈ S, a ≤ a' → b' ≤ b → a' < b' → (a < a' ∨ b' < b) →
        H.Adj a' b' → ∀ x ∈ S, ¬ (a' < x ∧ x < b') := by
      intro a' ha' b' hb' h1 h2 h3 h4 h5 x hx hx'
      have hle := hmin' (a', b')
        (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha', hb'⟩, h3, h5, x, hx, hx'⟩)
      have hsub : (S.filter fun x => a' < x ∧ x < b') ⊆ S.filter fun x => a < x ∧ x < b := by
        intro y hy
        obtain ⟨hy, hy1, hy2⟩ := Finset.mem_filter.1 hy
        exact Finset.mem_filter.2 ⟨hy, lt_of_le_of_lt h1 hy1, lt_of_lt_of_le hy2 h2⟩
      refine absurd (Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2 ?_)) (not_lt.2 hle)
      rcases h4 with h4 | h4
      · exact ⟨a', Finset.mem_filter.2 ⟨ha', h4, lt_of_lt_of_le h3 h2⟩,
          fun h => lt_irrefl _ (Finset.mem_filter.1 h).2.1⟩
      · exact ⟨b', Finset.mem_filter.2 ⟨hb', lt_of_le_of_lt h1 h3, h4⟩,
          fun h => lt_irrefl _ (Finset.mem_filter.1 h).2.2⟩
    -- the ear `T` and the rest `S'`
    obtain ⟨T, hT⟩ : ∃ T : Finset (Fin N), ∀ t, t ∈ T ↔ t ∈ S ∧ a < t ∧ t < b :=
      ⟨S.filter fun t => a < t ∧ t < b, fun t => by simp⟩
    obtain ⟨S', hS'⟩ : ∃ S' : Finset (Fin N), ∀ y, y ∈ S' ↔ y ∈ S ∧ ¬ (a < y ∧ y < b) :=
      ⟨S.filter fun t => ¬ (a < t ∧ t < b), fun t => by simp⟩
    have haS' : a ∈ S' := (hS' a).2 ⟨ha, fun h => lt_irrefl _ h.1⟩
    have hbS' : b ∈ S' := (hS' b).2 ⟨hb, fun h => lt_irrefl _ h.2⟩
    have h0S' : (0 : Fin N) ∈ S' := (hS' 0).2 ⟨h0, fun h => not_le.2 h.1 (Fin.zero_le a)⟩
    have hss : S' ⊂ S := (Finset.ssubset_iff_of_subset (fun y hy => ((hS' y).1 hy).1)).2
      ⟨x₀, hx₀, fun h => ((hS' _).1 h).2 hx₀'⟩
    have hclosed : GapClosed H S' := by
      refine ⟨?_, ?_⟩
      · intro p hp q hq hpq hno
        obtain ⟨hpS, hp'⟩ := (hS' p).1 hp
        obtain ⟨hqS, hq'⟩ := (hS' q).1 hq
        by_cases hex : ∃ z ∈ S, p < z ∧ z < q
        · obtain ⟨z, hz, hpz, hzq⟩ := hex
          have hzT : a < z ∧ z < b := by
            by_contra h; exact hno z ((hS' z).2 ⟨hz, h⟩) ⟨hpz, hzq⟩
          have hpa : p ≤ a := by
            by_contra h; exact hp' ⟨not_le.1 h, hpz.trans hzT.2⟩
          have hbq : b ≤ q := by
            by_contra h; exact hq' ⟨hzT.1.trans hzq, not_le.1 h⟩
          have hpa' : p = a := by
            by_contra h; exact hno a haS' ⟨lt_of_le_of_ne hpa h, hzT.1.trans hzq⟩
          have hqb : q = b := by
            by_contra h; exact hno b hbS' ⟨hpz.trans hzT.2, lt_of_le_of_ne hbq (Ne.symm h)⟩
          rw [hpa', hqb]; exact hadj
        · exact hgap p hpS q hqS hpq fun z hz hz' => hex ⟨z, hz, hz'⟩
      · intro p hp q hq hpq hall
        refine hend p ((hS' p).1 hp).1 q ((hS' q).1 hq).1 hpq fun z hz => ?_
        by_cases h : a < z ∧ z < b
        · exact ⟨(hall a haS').1.trans h.1.le, h.2.le.trans (hall b hbS').2⟩
        · exact hall z ((hS' z).2 ⟨hz, h⟩)
    have hrec : EarBuilt G 1 (U ∪ S'.image ψ) := ih S' hss hclosed h0S'
    -- enumerate the ear increasingly
    obtain ⟨m, x, hm, hinj, hxT, hxmono, hxsurj⟩ : ∃ m : ℕ, ∃ x : Fin m → Fin N, 1 ≤ m ∧
        Function.Injective x ∧ (∀ j, x j ∈ T) ∧ (∀ i j, x i < x j ↔ i < j) ∧
        ∀ t ∈ T, ∃ j, x j = t := by
      obtain ⟨x, hx⟩ := exists_increasing_enum T
      exact ⟨T.card, x, Finset.card_pos.2 ⟨x₀, (hT x₀).2 ⟨hx₀, hx₀'⟩⟩, hx⟩
    have hold : ∀ j : Fin m, ∀ y ∈ S',
        H.Adj (x j) y ↔ (j.val = 0 ∧ y = a) ∨ (j.val + 1 = m ∧ y = b) := by
      intro j y hy
      obtain ⟨hyS, hy'⟩ := (hS' y).1 hy
      obtain ⟨htS, hat, htb⟩ := (hT _).1 (hxT j)
      constructor
      · intro hadj'
        rcases lt_trichotomy y a with h1 | h1 | h1
        · exact absurd hadj (hcross y a (x j) b h1 hat htb hadj'.symm)
        · left
          refine ⟨?_, h1⟩
          by_contra h0
          have hlt : x ⟨0, by omega⟩ < x j := (hxmono _ _).2 (by rw [Fin.lt_def]; simp; omega)
          obtain ⟨h0S, h0a, -⟩ := (hT _).1 (hxT ⟨0, by omega⟩)
          rw [h1] at hadj'
          exact hmin a ha (x j) htS le_rfl htb.le hat (Or.inr htb) hadj'.symm _ h0S ⟨h0a, hlt⟩
        · rcases lt_trichotomy y b with h2 | h2 | h2
          · exact absurd ⟨h1, h2⟩ hy'
          · right
            refine ⟨?_, h2⟩
            by_contra h0
            have hlt : x j < x ⟨m - 1, by omega⟩ :=
              (hxmono _ _).2 (by rw [Fin.lt_def]; have := j.2; simp; omega)
            obtain ⟨h0S, -, h0b⟩ := (hT _).1 (hxT ⟨m - 1, by omega⟩)
            rw [h2] at hadj'
            exact hmin (x j) htS b hb hat.le le_rfl htb (Or.inl hat) hadj' _ h0S ⟨hlt, h0b⟩
          · exact absurd hadj' (hcross a (x j) b y hat htb h2 hadj)
      · rintro (⟨h0, hya⟩ | ⟨h0, hyb⟩)
        · rw [hya]
          refine (hgap a ha (x j) htS hat fun z hz hz' => ?_).symm
          obtain ⟨i, rfl⟩ := hxsurj z ((hT z).2 ⟨hz, hz'.1, hz'.2.trans htb⟩)
          have := (hxmono _ _).1 hz'.2
          rw [Fin.lt_def] at this
          omega
        · rw [hyb]
          refine hgap (x j) htS b hb htb fun z hz hz' => ?_
          obtain ⟨i, rfl⟩ := hxsurj z ((hT z).2 ⟨hz, hat.trans hz'.1, hz'.2⟩)
          have := (hxmono _ _).1 hz'.1
          have := i.2
          rw [Fin.lt_def] at *
          omega
    have hnew1 : ∀ j j' : Fin m, j < j' → (H.Adj (x j) (x j') ↔ j.val + 1 = j'.val) := by
      intro j j' hjj
      obtain ⟨htS, hat, htb⟩ := (hT _).1 (hxT j)
      obtain ⟨htS', hat', htb'⟩ := (hT _).1 (hxT j')
      have hlt := (hxmono j j').2 hjj
      rw [Fin.lt_def] at hjj
      constructor
      · intro hadj'
        by_contra hne
        have hj1 : j.val + 1 < m := by have := j'.2; omega
        obtain ⟨hmS, -, -⟩ := (hT _).1 (hxT ⟨j.val + 1, hj1⟩)
        exact hmin _ htS _ htS' hat.le htb'.le hlt (Or.inl hat) hadj' _ hmS
          ⟨(hxmono _ _).2 (by rw [Fin.lt_def]; simp),
            (hxmono _ _).2 (by rw [Fin.lt_def]; simp; omega)⟩
      · intro h1
        refine hgap _ htS _ htS' hlt fun z hz hz' => ?_
        obtain ⟨i, rfl⟩ := hxsurj z ((hT z).2 ⟨hz, hat.trans hz'.1, hz'.2.trans htb'⟩)
        have h2 := (hxmono _ _).1 hz'.1
        have h3 := (hxmono _ _).1 hz'.2
        rw [Fin.lt_def] at h2 h3
        omega
    have hnew : ∀ j j' : Fin m,
        H.Adj (x j) (x j') ↔ j.val + 1 = j'.val ∨ j'.val + 1 = j.val := by
      intro j j'
      rcases lt_trichotomy j j' with h | h | h
      · rw [hnew1 j j' h]; rw [Fin.lt_def] at h; omega
      · subst h; simp
      · rw [H.adj_comm, hnew1 j' j h]; rw [Fin.lt_def] at h; omega
    have hSeq : S = S' ∪ univ.image x := by
      ext y
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, hS']
      constructor
      · intro hy
        by_cases h : a < y ∧ y < b
        · exact Or.inr (hxsurj y ((hT y).2 ⟨hy, h⟩))
        · exact Or.inl ⟨hy, h⟩
      · rintro (h | ⟨j, rfl⟩)
        · exact h.1
        · exact ((hT _).1 (hxT j)).1
    rw [hSeq]
    exact hg.ear h0S' hrec hm haS' hbS' hadj hinj
      (fun j h => ((hS' _).1 h).2 ((hT _).1 (hxT j)).2)
      (fun j => (lt_of_le_of_lt (Fin.zero_le a) ((hT _).1 (hxT j)).2.1).ne') hold hnew
  · -- no chord has anything inside: the largest element is a pendant vertex, unless it is `0`
    obtain ⟨z, hz, hle⟩ : ∃ z ∈ S, ∀ x ∈ S, x ≤ z :=
      ⟨S.max' ⟨0, h0⟩, S.max'_mem _, fun x hx => S.le_max' x hx⟩
    by_cases hz0 : z = 0
    · -- `S = {0}`, whose image is already in `U`
      have hsub : S.image ψ ⊆ U := by
        intro y hy
        obtain ⟨s, hs, rfl⟩ := mem_image.1 hy
        rw [le_antisymm (hz0 ▸ hle s hs) (Fin.zero_le s)]
        exact hg.mem0
      rw [union_eq_left.2 hsub]
      exact hU
    rw [← Finset.insert_erase hz]
    refine hg.pendant (Finset.mem_erase.2 ⟨Ne.symm hz0, h0⟩)
      (ih _ (Finset.erase_ssubset hz) ⟨?_, ?_⟩ (Finset.mem_erase.2 ⟨Ne.symm hz0, h0⟩))
      (Finset.notMem_erase z S) ?_
    · intro a ha b hb hab hx
      have ha' := Finset.mem_of_mem_erase ha
      have hb' := Finset.mem_of_mem_erase hb
      refine hgap a ha' b hb' hab fun x hxS hx' => hx x (Finset.mem_erase.2 ⟨?_, hxS⟩) hx'
      intro h
      rw [h] at hx'
      exact absurd (hle b hb') (not_le.2 hx'.2)
    · intro a ha b hb hab hall
      have ha' := Finset.mem_of_mem_erase ha
      have hb' := Finset.mem_of_mem_erase hb
      have hbz : b < z := lt_of_le_of_ne (hle b hb') (Finset.ne_of_mem_erase hb)
      refine absurd ⟨a, ha', z, hz, hab.trans hbz, hend a ha' z hz (hab.trans hbz) fun x hx => ?_,
        b, hb', hab, hbz⟩ hc
      by_cases hxz : x = z
      · rw [hxz]; exact ⟨(hab.trans hbz).le, le_rfl⟩
      · exact ⟨(hall x (Finset.mem_erase.2 ⟨hxz, hx⟩)).1, hle x hx⟩
    · have key : ∀ y ∈ S, ∀ y' ∈ S, y < y' → y' < z → H.Adj z y → False :=
        fun y hy y' hy' h1 h2 h3 => hc ⟨y, hy, z, hz, h1.trans h2, h3.symm, y', hy', h1, h2⟩
      intro y hy1 y' hy1' hy2 hy2'
      have hyz : y < z :=
        lt_of_le_of_ne (hle y (Finset.mem_of_mem_erase hy1)) (Finset.ne_of_mem_erase hy1)
      have hyz' : y' < z :=
        lt_of_le_of_ne (hle y' (Finset.mem_of_mem_erase hy1')) (Finset.ne_of_mem_erase hy1')
      rcases lt_trichotomy y y' with h | h | h
      · exact (key y (Finset.mem_of_mem_erase hy1) y' (Finset.mem_of_mem_erase hy1') h hyz'
          hy2).elim
      · exact h
      · exact (key y' (Finset.mem_of_mem_erase hy1') y (Finset.mem_of_mem_erase hy1) h hyz
          hy2').elim

/-- **A polygon dissection glued to a built set at one vertex** is built together with it. -/
theorem Glued.earBuilt_union (hg : Glued G H ψ U) (hU : EarBuilt G 1 U) (hd : IsDissection H) :
    EarBuilt G 1 (U ∪ univ.image ψ) :=
  hg.earBuilt_of_gapClosed hU hd.2.2 univ (gapClosed_univ_of_isDissection H hd) (mem_univ _)

end Glued

variable [Fintype V]

/-! ### Greedy assembly of the blocks -/

namespace BlockDecomp

variable {ι : Type} {D : BlockDecomp G ι}

variable (D) in
/-- The block `i` lies in `U`. -/
def Full (U : Finset V) (i : ι) : Prop := ∀ a, D.ψ i a ∈ U

variable (D) in
/-- The unordered pairs that are not edges of a block lying in `U`. -/
def offEdges (U : Finset V) : Set (Sym2 V) :=
  {e | ∀ k, D.Full U k → e ∉ blockEdgeSet (D.H k) (D.ψ k)}

variable (D) in
/-- `G` restricted to the edges of the blocks lying in `U`. -/
abbrev F (U : Finset V) : SimpleGraph V := G.deleteEdges (D.offEdges U)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem F_mono {U U' : Finset V} (h : U ⊆ U') : D.F U ≤ D.F U' :=
  deleteEdges_anti fun _ he k hk => he k fun a => h (hk a)

omit [DecidableRel G.Adj] in
/-- The edges of the blocks lying in `U` avoid every block not lying in `U`. -/
theorem F_le_del {U : Finset V} {i : ι} (hi : ¬ D.Full U i) : D.F U ≤ D.del i := by
  refine deleteEdges_anti ?_
  rintro _ ⟨a, b, h, rfl⟩ k hk
  have hik : i ≠ k := by rintro rfl; exact hi hk
  exact notMem_blockEdgeSet hik h

omit [DecidableRel G.Adj] in
theorem F_block {U : Finset V} {i : ι} (hi : D.Full U i) (a b : Fin (D.n i)) :
    (D.F U).Reachable (D.ψ i a) (D.ψ i b) :=
  block_reach (E := D.offEdges U) (fun a b h hmem => hmem i hi ⟨a, b, h, rfl⟩) a b

omit [DecidableRel G.Adj] in
theorem del_block {i j : ι} (hij : i ≠ j) (a b : Fin (D.n i)) :
    (D.del j).Reachable (D.ψ i a) (D.ψ i b) :=
  block_reach (fun _ _ h => notMem_blockEdgeSet hij h) a b

omit [DecidableRel G.Adj] in
theorem G_block {i : ι} (a b : Fin (D.n i)) : G.Reachable (D.ψ i a) (D.ψ i b) :=
  (block_reach (E := ∅) (fun _ _ _ h => h) a b).mono (deleteEdges_le _)

variable (D) in
/-- The invariant of the greedy assembly. -/
structure Inv (U : Finset V) : Prop where
  built : EarBuilt G 1 U
  blocks : ∀ i, D.Full U i ∨ ∀ a b, D.ψ i a ∈ U → D.ψ i b ∈ U → a = b
  reach : ∀ u ∈ U, ∀ w ∈ U, G.Reachable u w → (D.F U).Reachable u w

omit [Fintype V] in
theorem inv_empty : D.Inv ∅ where
  built := EarBuilt.empty
  blocks _ := Or.inr fun _ _ h => absurd h (notMem_empty _)
  reach u h := absurd h (notMem_empty u)

/-- A block meeting `U` in exactly one vertex has no other edges to `U`. -/
theorem nbr_of_one {U : Finset V} (hI : D.Inv U) {i : ι} {c : Fin (D.n i)} (hc : D.ψ i c ∈ U)
    (hone : ∀ a, D.ψ i a ∈ U → a = c) {d : Fin (D.n i)} (hd : d ≠ c) {y : V} (hy : y ∈ U)
    (h : G.Adj (D.ψ i d) y) : y = D.ψ i c := by
  have hnf : ¬ D.Full U i := fun hf => hd (hone d (hf d))
  obtain ⟨j, a', b', hj, e1, e2⟩ := (D.adj _ _).1 h
  by_cases hji : j = i
  · subst hji
    rw [← e2, hone b' (e2 ▸ hy)]
  · exfalso
    have h1 : (D.del i).Reachable (D.ψ i c) y :=
      (hI.reach _ hc _ hy ((G_block c d).trans h.reachable)).mono (F_le_del hnf)
    have h2 : (D.del i).Adj (D.ψ i d) y := by
      rw [deleteEdges_adj, ← e1, ← e2]
      exact ⟨by rw [e1, e2]; exact h, notMem_blockEdgeSet hji hj⟩
    exact D.tree i c d (Ne.symm hd) (h1.trans h2.symm.reachable)

omit [Fintype V] [DecidableRel G.Adj] in
theorem image_univ_vψ (i : ι) (c : Fin (D.n i)) :
    univ.image (D.vψ i c) = univ.image (D.ψ i) := by
  have : NeZero (D.n i) := ⟨by have := D.two_le i; omega⟩
  ext v
  simp only [mem_image, mem_univ, true_and, vψ, rot]
  exact ⟨fun ⟨a, h⟩ => ⟨a + c, h⟩, fun ⟨b, h⟩ => ⟨b - c, by rw [sub_add_cancel]; exact h⟩⟩

/-- **Adding a block that meets `U` in exactly one vertex** keeps the invariant. -/
theorem inv_add_block {U : Finset V} (hI : D.Inv U) {i : ι} {c : Fin (D.n i)}
    (hc : D.ψ i c ∈ U) (hone : ∀ a, D.ψ i a ∈ U → a = c) :
    D.Inv (U ∪ univ.image (D.ψ i)) := by
  have : NeZero (D.n i) := ⟨by have := D.two_le i; omega⟩
  have hrot0 : rot c 0 = c := zero_add c
  have hg : Glued G (D.vH i c) (D.vψ i c) U :=
    { inj := view_inj i c
      mem0 := by simp only [vψ, hrot0]; exact hc
      out := fun a h => rot_injective c ((hone _ h).trans hrot0.symm)
      adj := view_adj i c
      nbr := fun a ha y hy h => by
        simp only [vψ, hrot0] at h ⊢
        exact nbr_of_one hI hc hone (fun e => ha (rot_injective c (e.trans hrot0.symm))) hy h }
  have hmem : ∀ v, v ∈ U ∪ univ.image (D.ψ i) ↔ v ∈ U ∨ ∃ a, D.ψ i a = v := by
    intro v; simp
  have hfull : D.Full (U ∪ univ.image (D.ψ i)) i := fun a => (hmem _).2 (Or.inr ⟨a, rfl⟩)
  refine ⟨?_, ?_, ?_⟩
  · rw [← image_univ_vψ i c]
    exact hg.earBuilt_union hI.built (view_diss i c)
  · intro j
    by_cases hji : j = i
    · subst hji; exact Or.inl hfull
    by_cases hjU : D.Full U j
    · exact Or.inl fun a => mem_union_left _ (hjU a)
    right
    have hone' : ∀ a b, D.ψ j a ∈ U → D.ψ j b ∈ U → a = b :=
      (hI.blocks j).resolve_left hjU
    -- a vertex of `j` in `U` and a vertex of `j` in the block `i` coincide
    have cross : ∀ a b (d : Fin (D.n i)), D.ψ j a ∈ U → D.ψ j b = D.ψ i d → a = b := by
      intro a b d ha hb
      by_contra hab
      have hG : G.Reachable (D.ψ j a) (D.ψ i c) :=
        (G_block a b).trans (by rw [hb]; exact G_block d c)
      have h1 : (D.del j).Reachable (D.ψ j a) (D.ψ i c) :=
        (hI.reach _ ha _ hc hG).mono (F_le_del hjU)
      exact D.tree j a b hab (h1.trans (by rw [hb]; exact del_block (Ne.symm hji) c d))
    intro a b ha hb
    rcases (hmem _).1 ha with ha | ⟨d, hd⟩ <;> rcases (hmem _).1 hb with hb | ⟨d', hd'⟩
    · exact hone' a b ha hb
    · exact cross a b d' ha hd'.symm
    · exact (cross b a d hb hd.symm).symm
    · exact D.meet j i hji a b d d' hd.symm hd'.symm
  · -- every vertex of the new set is connected to `U` inside the new blocks
    have hanchor : ∀ u ∈ U ∪ univ.image (D.ψ i), ∃ t ∈ U,
        (D.F (U ∪ univ.image (D.ψ i))).Reachable u t := by
      intro u hu
      rcases (hmem _).1 hu with hu | ⟨d, rfl⟩
      · exact ⟨u, hu, Reachable.refl _⟩
      · exact ⟨D.ψ i c, hc, F_block hfull d c⟩
    intro u hu w hw h
    obtain ⟨t, ht, hut⟩ := hanchor u hu
    obtain ⟨t', ht', hwt⟩ := hanchor w hw
    have hG : G.Reachable t t' :=
      (hut.mono (deleteEdges_le _)).symm.trans (h.trans (hwt.mono (deleteEdges_le _)))
    exact hut.trans (((hI.reach t ht t' ht' hG).mono (F_mono subset_union_left)).trans hwt.symm)

/-- **Adding a vertex when no block meets `U` in exactly one vertex** keeps the invariant. -/
theorem inv_add_vertex {U : Finset V} (hI : D.Inv U)
    (hz : ∀ i, D.Full U i ∨ ∀ a, D.ψ i a ∉ U) {v : V} (hv : v ∉ U) : D.Inv (insert v U) := by
  have closed : ∀ u ∈ U, ∀ w, G.Adj u w → w ∈ U := by
    intro u hu w h
    obtain ⟨k, a, b, -, rfl, rfl⟩ := (D.adj _ _).1 h
    rcases hz k with hf | hn
    · exact hf b
    · exact absurd hu (hn a)
  have hreach : ∀ u ∈ U, ∀ w, G.Reachable u w → w ∈ U := fun u hu w h =>
    reach_closed (P := (· ∈ U)) hu (fun _ _ _ h hu => closed _ hu _ h) h
  refine ⟨?_, ?_, ?_⟩
  · refine EarBuilt.pendant U v hv hI.built (Finset.card_le_one.2 fun y hy _ _ => ?_)
    obtain ⟨hy, h⟩ := mem_filter.1 hy
    exact absurd (closed y hy v h.symm) hv
  · intro j
    rcases hz j with hf | hn
    · exact Or.inl fun a => mem_insert_of_mem (hf a)
    · right
      intro a b ha hb
      rcases mem_insert.1 ha with ha | ha
      · rcases mem_insert.1 hb with hb | hb
        · exact D.inj j (ha.trans hb.symm)
        · exact absurd hb (hn b)
      · exact absurd ha (hn a)
  · intro u hu w hw h
    rcases mem_insert.1 hu with rfl | hu' <;> rcases mem_insert.1 hw with rfl | hw'
    · exact Reachable.refl _
    · exact absurd (hreach w hw' u h.symm) hv
    · exact absurd (hreach u hu' w h) hv
    · exact (hI.reach u hu' w hw' h).mono (F_mono (subset_insert _ _))

/-- **One step of the greedy assembly.** -/
theorem inv_step {U : Finset V} (hI : D.Inv U) (hU : U ≠ univ) :
    ∃ U', U ⊂ U' ∧ D.Inv U' := by
  by_cases h : ∃ i c, D.ψ i c ∈ U ∧ ∀ a, D.ψ i a ∈ U → a = c
  · obtain ⟨i, c, hc, hone⟩ := h
    have : Nontrivial (Fin (D.n i)) := Fin.nontrivial_iff_two_le.2 (D.two_le i)
    obtain ⟨d, hd⟩ := exists_ne c
    refine ⟨_, (ssubset_iff_of_subset subset_union_left).2 ⟨D.ψ i d,
      mem_union_right _ (mem_image_of_mem _ (mem_univ _)), fun h => hd (hone d h)⟩,
      inv_add_block hI hc hone⟩
  · have hz : ∀ i, D.Full U i ∨ ∀ a, D.ψ i a ∉ U := by
      intro i
      rcases hI.blocks i with hf | hone
      · exact Or.inl hf
      · exact Or.inr fun a ha => h ⟨i, a, ha, fun b hb => hone b a hb ha⟩
    obtain ⟨v, -, hv⟩ := exists_of_ssubset (ssubset_univ_iff.2 hU)
    exact ⟨_, ssubset_insert hv, inv_add_vertex hI hz hv⟩

theorem inv_univ : ∀ (k : ℕ) (U : Finset V), Fintype.card V - U.card ≤ k → D.Inv U →
    D.Inv univ
  | 0, U, hk, hI => by
    have := card_le_univ U
    rw [← eq_univ_of_card U (by omega)]
    exact hI
  | k + 1, U, hk, hI => by
    by_cases hU : U = univ
    · exact hU ▸ hI
    obtain ⟨U', hss, hI'⟩ := inv_step hI hU
    have h1 := card_lt_card hss
    have h2 := card_le_univ U'
    exact inv_univ k U' (by omega) hI'

end BlockDecomp

/-- **A graph with a block decomposition is built by pendant vertices and ears on edges.** -/
theorem earBuilt_of_blockDecomp {ι : Type} (D : BlockDecomp G ι) : EarBuilt G 1 univ :=
  (BlockDecomp.inv_univ (D := D) _ ∅ (Nat.sub_le _ _) BlockDecomp.inv_empty).built

/-- **A graph with a block decomposition is `k`-ECC for every `k ≥ 4`.** -/
theorem ecc_of_blocks_of_four_le {ι : Type} {k : ℕ} (hk : 4 ≤ k) (D : BlockDecomp G ι) :
    G.ECCAt k :=
  ecc_of_earBuilt_of_four_le G hk (earBuilt_of_blockDecomp D)

end Outerplanar
