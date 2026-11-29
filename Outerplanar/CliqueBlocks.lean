/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.CliqueBuilt
import Outerplanar.FourBlocks

/-!
# Graphs whose blocks are polygon dissections or complete graphs

**`BlockDecompK G ι`** is `BlockDecomp G ι` (`Outerplanar/BlockModel.lean`) with one more kind of
block: each block `H i` is a polygon dissection (for `n i = 2` a single edge) **or a complete
graph** `⊤`. The blocks are embedded in `G` by injective maps `ψ i`, the edges of `G` are the edges
of the blocks, two blocks share at most one vertex, and the blocks form a tree.

* `earCliqueBuilt_of_blockDecompK`: such a graph is `EarCliqueBuilt G 1 univ`;
* `ecc_of_blocksK_of_four_le`: such a graph is `k`-ECC for every `k ≥ 4`.

The proof is the greedy assembly of `Outerplanar/FourBlocks.lean`, with `EarCliqueBuilt` in place
of `EarBuilt`. A block meeting the built set `U` in exactly one vertex `w` is added as a glued
polygon dissection (`Glued.earCliqueBuilt_union`, a copy of `Glued.earBuilt_union`) or, if it is
complete, by one hanging-clique step at `w` (`BlockDecompK.inv_add_block`).

This class contains every graph whose blocks are edges, polygon dissections (2-connected
outerplanar graphs) or complete graphs; in particular block graphs, and (by the classical
structure of their blocks, which is not formalized here) the `K₂,₃`-minor-free graphs.

## Provenance

Paper proof: `ai_research_notes/K23_MINOR_FREE_EXPLORE_2026-11-29.md`, section "Proof of (L)",
paragraph "Consequence" (2026-11 AI research collaboration on this repository). The assembly
follows `Outerplanar/FourBlocks.lean`.

Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar

open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **A decomposition of `G` into blocks that are polygon dissections (or single edges) or
complete graphs**, arranged in a tree. -/
structure BlockDecompK (G : SimpleGraph V) (ι : Type) where
  /-- The number of vertices of each block. -/
  n : ι → ℕ
  /-- Each block, as a graph on `0, 1, …, n i - 1`. -/
  H : (i : ι) → SimpleGraph (Fin (n i))
  /-- The vertices of each block in `G`. -/
  ψ : (i : ι) → Fin (n i) → V
  two_le : ∀ i, 2 ≤ n i
  diss : ∀ i, IsDissection (H i) ∨ H i = ⊤
  inj : ∀ i, Function.Injective (ψ i)
  /-- The edges of `G` are the edges of the blocks. -/
  adj : ∀ x y, G.Adj x y ↔ ∃ i a b, (H i).Adj a b ∧ ψ i a = x ∧ ψ i b = y
  /-- Two blocks share at most one vertex. -/
  meet : ∀ i j, i ≠ j → ∀ a b a' b', ψ i a = ψ j a' → ψ i b = ψ j b' → a = b
  /-- The blocks form a tree: without the edges of a block, its vertices are disconnected. -/
  tree : ∀ i (y y' : Fin (n i)), y ≠ y' →
    ¬ (G.deleteEdges (blockEdgeSet (H i) (ψ i))).Reachable (ψ i y) (ψ i y')

theorem mem_blockEdgeSet_iff {n : ℕ} {H : SimpleGraph (Fin n)} {ψ : Fin n → V} {v w : V} :
    s(v, w) ∈ blockEdgeSet H ψ ↔ ∃ a b, H.Adj a b ∧ ψ a = v ∧ ψ b = w := by
  constructor
  · rintro ⟨a, b, h, e⟩
    rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨a, b, h, rfl, rfl⟩
    · exact ⟨b, a, h.symm, rfl, rfl⟩
  · rintro ⟨a, b, h, rfl, rfl⟩
    exact ⟨a, b, h, rfl⟩

namespace BlockDecompK

variable {ι : Type} (D : BlockDecompK G ι)

/-- `G` without the edges of the block `i`. -/
abbrev del (i : ι) : SimpleGraph V := G.deleteEdges (blockEdgeSet (D.H i) (D.ψ i))

variable {D}

/-- Consecutive vertices of a block are adjacent. -/
theorem succ_adj (i : ι) (a b : Fin (D.n i)) (h : a.val + 1 = b.val) : (D.H i).Adj a b := by
  rcases D.diss i with hd | hd
  · exact hd.1 a b h
  · rw [hd, top_adj]
    intro e
    rw [e] at h
    omega

/-- Adjacency in `G` between vertices of a block is adjacency in the block. -/
theorem adj_block {i : ι} {a b : Fin (D.n i)} : G.Adj (D.ψ i a) (D.ψ i b) ↔ (D.H i).Adj a b := by
  rw [D.adj]
  constructor
  · rintro ⟨j, a', b', h, e1, e2⟩
    by_cases hj : j = i
    · subst hj
      rwa [← D.inj j e1, ← D.inj j e2]
    · exact absurd (D.meet j i hj a' b' a b e1 e2) h.ne
  · intro h
    exact ⟨i, a, b, h, rfl, rfl⟩

/-- An edge of another block is not an edge of the block `i`. -/
theorem notMem_blockEdgeSet {i k : ι} (hk : k ≠ i) {a b : Fin (D.n k)} (h : (D.H k).Adj a b) :
    s(D.ψ k a, D.ψ k b) ∉ blockEdgeSet (D.H i) (D.ψ i) := by
  rw [mem_blockEdgeSet_iff]
  rintro ⟨a', b', -, e1, e2⟩
  exact h.ne (D.meet k i hk a b a' b' e1.symm e2.symm)

/-- The vertices of a block are connected by its own edges. -/
theorem block_reach {E : Set (Sym2 V)} {k : ι}
    (hE : ∀ a b, (D.H k).Adj a b → s(D.ψ k a, D.ψ k b) ∉ E) (a b : Fin (D.n k)) :
    (G.deleteEdges E).Reachable (D.ψ k a) (D.ψ k b) := by
  have hstep : ∀ t (ht : t + 1 < D.n k),
      (G.deleteEdges E).Adj (D.ψ k ⟨t, by omega⟩) (D.ψ k ⟨t + 1, ht⟩) := fun t ht => by
    have h := succ_adj (D := D) k ⟨t, by omega⟩ ⟨t + 1, ht⟩ rfl
    rw [deleteEdges_adj]
    exact ⟨adj_block.mpr h, hE _ _ h⟩
  have h0 : ∀ t (ht : t < D.n k),
      (G.deleteEdges E).Reachable (D.ψ k ⟨0, by omega⟩) (D.ψ k ⟨t, ht⟩) := by
    intro t
    induction t with
    | zero => intro _; exact Reachable.refl _
    | succ t ih => intro ht; exact (ih (by omega)).trans (hstep t ht).reachable
  exact (h0 a.val a.isLt).symm.trans (h0 b.val b.isLt)

/-! ### A block in rotated coordinates -/

variable (D) in
/-- The vertices of the block `i`, read from `c`. -/
def vψ (i : ι) (c : Fin (D.n i)) : Fin (D.n i) → V := fun k => D.ψ i (rot c k)

variable (D) in
/-- The block `i`, read from `c`. -/
def vH (i : ι) (c : Fin (D.n i)) : SimpleGraph (Fin (D.n i)) := (D.H i).comap (rot c)

theorem view_inj (i : ι) (c : Fin (D.n i)) : Function.Injective (D.vψ i c) :=
  (D.inj i).comp (rot_injective c)

theorem view_adj (i : ι) (c : Fin (D.n i)) (a b : Fin (D.n i)) :
    G.Adj (D.vψ i c a) (D.vψ i c b) ↔ (D.vH i c).Adj a b := adj_block

theorem image_univ_vψ (i : ι) (c : Fin (D.n i)) :
    univ.image (D.vψ i c) = univ.image (D.ψ i) := by
  have : NeZero (D.n i) := ⟨by have := D.two_le i; omega⟩
  ext v
  simp only [mem_image, mem_univ, true_and, vψ, rot]
  exact ⟨fun ⟨a, h⟩ => ⟨a + c, h⟩, fun ⟨b, h⟩ => ⟨b - c, by rw [sub_add_cancel]; exact h⟩⟩

end BlockDecompK

/-! ### A polygon dissection glued to a built set at one vertex

A copy of the `Glued` lemmas of `Outerplanar/FourBlocks.lean`, for `EarCliqueBuilt`. -/

section Glued

variable {N : ℕ} [NeZero N]

variable {H : SimpleGraph (Fin N)} {ψ : Fin N → V} {U : Finset V}

/-- A pendant vertex of the block is a pendant vertex of `G`. -/
theorem Glued.cliquePendant (hg : Glued G H ψ U) {S : Finset (Fin N)} (h0 : (0 : Fin N) ∈ S)
    (hS : EarCliqueBuilt G 1 (U ∪ S.image ψ)) {z : Fin N} (hz : z ∉ S)
    (hdeg : ∀ s ∈ S, ∀ s' ∈ S, H.Adj z s → H.Adj z s' → s = s') :
    EarCliqueBuilt G 1 (U ∪ (insert z S).image ψ) := by
  have hz0 : z ≠ 0 := fun h => hz (h ▸ h0)
  have hzU : ψ z ∉ U ∪ S.image ψ := by
    simp only [mem_union, mem_image, not_or, not_exists, not_and]
    exact ⟨fun h => hz0 (hg.out z h), fun s hs e => hz (hg.inj e ▸ hs)⟩
  have heq : U ∪ (insert z S).image ψ = insert (ψ z) (U ∪ S.image ψ) := by
    rw [image_insert, union_insert]
  rw [heq]
  refine EarCliqueBuilt.pendant _ _ hzU hS (Finset.card_le_one.2 fun y hy y' hy' => ?_)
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
theorem Glued.cliqueEar (hg : Glued G H ψ U) {S : Finset (Fin N)} (h0 : (0 : Fin N) ∈ S)
    (hS : EarCliqueBuilt G 1 (U ∪ S.image ψ)) {m : ℕ} (hm : 1 ≤ m) {a b : Fin N} (ha : a ∈ S)
    (hb : b ∈ S) (hab : H.Adj a b) {x : Fin m → Fin N} (hinj : Function.Injective x)
    (hxS : ∀ j, x j ∉ S) (hx0 : ∀ j, x j ≠ 0)
    (hold : ∀ j, ∀ y ∈ S, H.Adj (x j) y ↔ (j.val = 0 ∧ y = a) ∨ (j.val + 1 = m ∧ y = b))
    (hnew : ∀ j j', H.Adj (x j) (x j') ↔ j.val + 1 = j'.val ∨ j'.val + 1 = j.val) :
    EarCliqueBuilt G 1 (U ∪ (S ∪ univ.image x).image ψ) := by
  have heq : U ∪ (S ∪ univ.image x).image ψ = (U ∪ S.image ψ) ∪ univ.image (ψ ∘ x) := by
    rw [image_union, image_image, union_assoc]
  rw [heq]
  refine EarCliqueBuilt.ear _ m hm hm (ψ a) (ψ b) (mem_union_right _ (mem_image_of_mem ψ ha))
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
theorem Glued.earCliqueBuilt_of_gapClosed (hg : Glued G H ψ U) (hU : EarCliqueBuilt G 1 U)
    (hcross : ∀ a b c d : Fin N, a < b → b < c → c < d → H.Adj a c → ¬ H.Adj b d)
    (S : Finset (Fin N)) (hS : GapClosed H S) (h0 : (0 : Fin N) ∈ S) :
    EarCliqueBuilt G 1 (U ∪ S.image ψ) := by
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
    have hrec : EarCliqueBuilt G 1 (U ∪ S'.image ψ) := ih S' hss hclosed h0S'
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
    exact hg.cliqueEar h0S' hrec hm haS' hbS' hadj hinj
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
    refine hg.cliquePendant (Finset.mem_erase.2 ⟨Ne.symm hz0, h0⟩)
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
theorem Glued.earCliqueBuilt_union (hg : Glued G H ψ U) (hU : EarCliqueBuilt G 1 U)
    (hd : IsDissection H) :
    EarCliqueBuilt G 1 (U ∪ univ.image ψ) :=
  hg.earCliqueBuilt_of_gapClosed hU hd.2.2 univ (gapClosed_univ_of_isDissection H hd) (mem_univ _)

end Glued

/-! ### Greedy assembly of the blocks -/

namespace BlockDecompK

variable {ι : Type} {D : BlockDecompK G ι}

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

theorem F_mono {U U' : Finset V} (h : U ⊆ U') : D.F U ≤ D.F U' :=
  deleteEdges_anti fun _ he k hk => he k fun a => h (hk a)

/-- The edges of the blocks lying in `U` avoid every block not lying in `U`. -/
theorem F_le_del {U : Finset V} {i : ι} (hi : ¬ D.Full U i) : D.F U ≤ D.del i := by
  refine deleteEdges_anti ?_
  rintro _ ⟨a, b, h, rfl⟩ k hk
  have hik : i ≠ k := by rintro rfl; exact hi hk
  exact notMem_blockEdgeSet hik h

theorem F_block {U : Finset V} {i : ι} (hi : D.Full U i) (a b : Fin (D.n i)) :
    (D.F U).Reachable (D.ψ i a) (D.ψ i b) :=
  block_reach (E := D.offEdges U) (fun a b h hmem => hmem i hi ⟨a, b, h, rfl⟩) a b

theorem del_block {i j : ι} (hij : i ≠ j) (a b : Fin (D.n i)) :
    (D.del j).Reachable (D.ψ i a) (D.ψ i b) :=
  block_reach (fun _ _ h => notMem_blockEdgeSet hij h) a b

theorem G_block {i : ι} (a b : Fin (D.n i)) : G.Reachable (D.ψ i a) (D.ψ i b) :=
  (block_reach (E := ∅) (fun _ _ _ h => h) a b).mono (deleteEdges_le _)

variable (D) in
/-- The invariant of the greedy assembly. -/
structure Inv (U : Finset V) : Prop where
  built : EarCliqueBuilt G 1 U
  blocks : ∀ i, D.Full U i ∨ ∀ a b, D.ψ i a ∈ U → D.ψ i b ∈ U → a = b
  reach : ∀ u ∈ U, ∀ w ∈ U, G.Reachable u w → (D.F U).Reachable u w

theorem inv_empty : D.Inv ∅ where
  built := EarCliqueBuilt.empty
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

/-- **A complete block meeting `U` in exactly one vertex** is added by one hanging-clique
step. -/
theorem built_add_complete {U : Finset V} (hI : D.Inv U) {i : ι} (htop : D.H i = ⊤)
    {c : Fin (D.n i)} (hc : D.ψ i c ∈ U) (hone : ∀ a, D.ψ i a ∈ U → a = c) :
    EarCliqueBuilt G 1 (U ∪ univ.image (D.ψ i)) := by
  have : NeZero (D.n i) := ⟨by have := D.two_le i; omega⟩
  -- the other vertices of the block, `c + 1, c + 2, …`
  let e : Fin (D.n i - 1) → Fin (D.n i) := fun j => ⟨j.val + 1, by omega⟩ + c
  have he0 : ∀ j : Fin (D.n i - 1), (⟨j.val + 1, by omega⟩ : Fin (D.n i)) ≠ 0 := by
    intro j h
    have := congrArg Fin.val h
    simp at this
  have hinj : Function.Injective e := by
    intro j j' h
    have := congrArg Fin.val (add_right_cancel h)
    simp only at this
    exact Fin.ext (by omega)
  have hec : ∀ j, e j ≠ c := by
    intro j h
    exact he0 j (by simp [e] at h)
  have hsurj : ∀ d, d ≠ c → ∃ j, e j = d := by
    intro d hd
    have hdc : d - c ≠ 0 := fun h => hd (sub_eq_zero.mp h)
    have hpos : 0 < (d - c).val := by
      rcases Nat.eq_zero_or_pos (d - c).val with h | h
      · exact absurd (Fin.ext h) hdc
      · exact h
    refine ⟨⟨(d - c).val - 1, by have := (d - c).isLt; omega⟩, ?_⟩
    have : (⟨(d - c).val - 1 + 1, by have := (d - c).isLt; omega⟩ : Fin (D.n i)) = d - c :=
      Fin.ext (by simp only; omega)
    simp only [e, this, sub_add_cancel]
  have hadj : ∀ a b, G.Adj (D.ψ i a) (D.ψ i b) ↔ a ≠ b := by
    intro a b
    rw [adj_block, htop, top_adj]
  have hxS : ∀ j, D.ψ i (e j) ∉ U := fun j h => hec j (hone _ h)
  have himg : U ∪ univ.image (fun j => D.ψ i (e j)) = U ∪ univ.image (D.ψ i) := by
    ext v
    simp only [mem_union, mem_image, mem_univ, true_and]
    constructor
    · rintro (h | ⟨j, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨e j, rfl⟩
    · rintro (h | ⟨a, rfl⟩)
      · exact Or.inl h
      · by_cases hac : a = c
        · exact Or.inl (hac ▸ hc)
        · obtain ⟨j, rfl⟩ := hsurj a hac
          exact Or.inr ⟨j, rfl⟩
  rw [← himg]
  refine EarCliqueBuilt.clique U (D.ψ i c) hc (D.n i - 1) (fun j => D.ψ i (e j))
    ((D.inj i).comp hinj) hxS hI.built ?_ ?_
  · intro j y hy
    constructor
    · exact fun h => nbr_of_one hI hc hone (hec j) hy h
    · rintro rfl
      exact (hadj _ _).mpr (hec j)
  · intro j j'
    rw [hadj]
    exact hinj.ne_iff

/-- **Adding a block that meets `U` in exactly one vertex** keeps the invariant. -/
theorem inv_add_block {U : Finset V} (hI : D.Inv U) {i : ι} {c : Fin (D.n i)}
    (hc : D.ψ i c ∈ U) (hone : ∀ a, D.ψ i a ∈ U → a = c) :
    D.Inv (U ∪ univ.image (D.ψ i)) := by
  have : NeZero (D.n i) := ⟨by have := D.two_le i; omega⟩
  have hrot0 : rot c 0 = c := zero_add c
  have hmem : ∀ v, v ∈ U ∪ univ.image (D.ψ i) ↔ v ∈ U ∨ ∃ a, D.ψ i a = v := by
    intro v; simp
  have hfull : D.Full (U ∪ univ.image (D.ψ i)) i := fun a => (hmem _).2 (Or.inr ⟨a, rfl⟩)
  refine ⟨?_, ?_, ?_⟩
  · rcases D.diss i with hd | htop
    · have hg : Glued G (D.vH i c) (D.vψ i c) U :=
        { inj := view_inj i c
          mem0 := by simp only [vψ, hrot0]; exact hc
          out := fun a h => rot_injective c ((hone _ h).trans hrot0.symm)
          adj := view_adj i c
          nbr := fun a ha y hy h => by
            simp only [vψ, hrot0] at h ⊢
            exact nbr_of_one hI hc hone (fun e => ha (rot_injective c (e.trans hrot0.symm)))
              hy h }
      rw [← image_univ_vψ i c]
      exact hg.earCliqueBuilt_union hI.built (isDissection_rot hd c)
    · exact built_add_complete hI htop hc hone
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
  · refine EarCliqueBuilt.pendant U v hv hI.built (Finset.card_le_one.2 fun y hy _ _ => ?_)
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

end BlockDecompK

/-- **A graph whose blocks are polygon dissections or complete graphs is built by pendant
vertices, ears on edges and hanging cliques.** -/
theorem earCliqueBuilt_of_blockDecompK {ι : Type} (D : BlockDecompK G ι) :
    EarCliqueBuilt G 1 univ :=
  (BlockDecompK.inv_univ (D := D) _ ∅ (Nat.sub_le _ _) BlockDecompK.inv_empty).built

/-- **A graph whose blocks are polygon dissections (or edges) or complete graphs is `k`-ECC for
every `k ≥ 4`.** -/
theorem ecc_of_blocksK_of_four_le {ι : Type} {k : ℕ} (hk : 4 ≤ k) (D : BlockDecompK G ι) :
    G.ECCAt k :=
  ecc_of_earCliqueBuilt_of_four_le G hk (earCliqueBuilt_of_blockDecompK D)

end Outerplanar
