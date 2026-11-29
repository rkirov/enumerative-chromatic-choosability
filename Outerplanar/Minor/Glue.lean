/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.CliqueBlocks

/-!
# Adding one block to a block decomposition

`glue` is the bookkeeping step behind the block decomposition of a `K₂,₃`-minor-free graph. Let
`G₀` be `G₁` restricted to a vertex set `S`, with a decomposition `D : BlockDecompK G₀ ι`. Keep
the blocks `e j` (`e : J → ι` injective), drop the others, and add one new block `(H', ψ')`.
If every dropped block lies inside the new block, every edge of `G₁` at a vertex outside `S` is
an edge of the new block, the new block meets each kept block in at most one vertex, and the
two tree conditions hold inside `S`, then `G₁` has a decomposition indexed by `Option J`, with
`none` the new block. The index type changes instead of a dependent `Function.update`.

The tree conditions are proved by the closed-set method (`reach_closed`). For the new block,
vertices outside `S` are isolated once its edges are deleted. For a kept block, its reachable
set in `G₀` is extended by the new vertices of the new block whenever it meets the new block's
part inside `S`.

## Provenance

Paper proof: `ai_research_notes/k23free/FABLE_EXISTENCE_IDEAS.md`, §4, items 6–7 (Fable
subagent, refereed by Claude, 2026-11-29).

Formalized by Claude.
-/

namespace Outerplanar

open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

section Opt

variable {J : Type} {N : ℕ} {f : J → ℕ}

/-- The sizes of the blocks indexed by `Option J`: `N` for `none`. -/
def optN (N : ℕ) (f : J → ℕ) (o : Option J) : ℕ := o.elim N f

/-- The blocks indexed by `Option J`: `H'` for `none`. -/
def optH (H' : SimpleGraph (Fin N)) (F : (j : J) → SimpleGraph (Fin (f j))) :
    (o : Option J) → SimpleGraph (Fin (optN N f o))
  | none => H'
  | some j => F j

/-- The vertex maps of the blocks indexed by `Option J`: `ψ'` for `none`. -/
def optψ (ψ' : Fin N → V) (Ψ : (j : J) → Fin (f j) → V) :
    (o : Option J) → Fin (optN N f o) → V
  | none => ψ'
  | some j => Ψ j

end Opt

/-- Every vertex of a block has a neighbour in the block. -/
theorem BlockDecompK.exists_adj {G : SimpleGraph V} {ι : Type} (D : BlockDecompK G ι) (i : ι)
    (a : Fin (D.n i)) : ∃ b, G.Adj (D.ψ i a) (D.ψ i b) := by
  classical
  have h2 := D.two_le i
  by_cases ha : a.val + 1 < D.n i
  · exact ⟨⟨a.val + 1, ha⟩, BlockDecompK.adj_block.mpr (BlockDecompK.succ_adj i a _ rfl)⟩
  · refine ⟨⟨a.val - 1, by omega⟩, BlockDecompK.adj_block.mpr ?_⟩
    exact (BlockDecompK.succ_adj i _ a (by simp only; omega)).symm

/-- **Adding one block** (and dropping blocks that lie inside it). -/
theorem glue {G₀ G₁ : SimpleGraph V} {S : Set V} {ι J : Type} (D : BlockDecompK G₀ ι)
    (e : J → ι) (he : Function.Injective e) {N : ℕ} (H' : SimpleGraph (Fin N))
    (ψ' : Fin N → V) (hG0 : ∀ a b, G₀.Adj a b ↔ G₁.Adj a b ∧ a ∈ S ∧ b ∈ S)
    (hN : 2 ≤ N) (hd : IsDissection H' ∨ H' = ⊤) (hinj : Function.Injective ψ')
    (hH : ∀ a b, H'.Adj a b ↔ G₁.Adj (ψ' a) (ψ' b))
    (hout : ∀ v w, G₁.Adj v w → v ∉ S → (∃ a, ψ' a = v) ∧ ∃ b, ψ' b = w)
    (hdrop : ∀ i, (∀ j, e j ≠ i) → ∀ a, ∃ a', ψ' a' = D.ψ i a)
    (hmeet : ∀ j a b a' b', ψ' a' = D.ψ (e j) a → ψ' b' = D.ψ (e j) b → a = b)
    (hconn : ∀ j c d, ψ' c ∈ S → ψ' d ∈ S →
      (G₀.deleteEdges (blockEdgeSet (D.H (e j)) (D.ψ (e j)))).Reachable (ψ' c) (ψ' d))
    (htreeS : ∀ a b, a ≠ b → ψ' a ∈ S → ψ' b ∈ S →
      ¬ (G₀.deleteEdges (blockEdgeSet H' ψ')).Reachable (ψ' a) (ψ' b)) :
    Nonempty (BlockDecompK G₁ (Option J)) := by
  classical
  have hS : ∀ i a, D.ψ i a ∈ S := fun i a => by
    obtain ⟨b, hb⟩ := D.exists_adj i a
    exact ((hG0 _ _).mp hb).2.1
  -- edges at vertices outside `S` are edges of the new block
  have hE' : ∀ v w, G₁.Adj v w → v ∉ S → s(v, w) ∈ blockEdgeSet H' ψ' := by
    intro v w h hv
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := hout v w h hv
    exact ⟨a, b, (hH a b).mpr h, rfl⟩
  have htree_new : ∀ a b, a ≠ b →
      ¬ (G₁.deleteEdges (blockEdgeSet H' ψ')).Reachable (ψ' a) (ψ' b) := by
    intro a b hab hr
    by_cases ha : ψ' a ∈ S
    · have key := reach_closed (G' := G₁.deleteEdges (blockEdgeSet H' ψ')) (s := ψ' a)
        (P := fun v => v ∈ S ∧ (G₀.deleteEdges (blockEdgeSet H' ψ')).Reachable (ψ' a) v)
        ⟨ha, Reachable.refl _⟩ ?_ hr
      · by_cases hb : ψ' b ∈ S
        · exact htreeS a b hab ha hb key.2
        · exact hb key.1
      · rintro u w - huw ⟨hu, hru⟩
        obtain ⟨h1, h2⟩ := deleteEdges_adj.mp huw
        by_cases hw : w ∈ S
        · exact ⟨hw, hru.trans (deleteEdges_adj.mpr ⟨(hG0 u w).mpr ⟨h1, hu, hw⟩, h2⟩).reachable⟩
        · have := hE' w u h1.symm hw
          rw [Sym2.eq_swap] at this
          exact absurd this h2
    · have key := reach_closed (G' := G₁.deleteEdges (blockEdgeSet H' ψ')) (s := ψ' a)
        (P := fun v => v = ψ' a) rfl ?_ hr
      · exact hab (hinj key.symm)
      · rintro u w - huw rfl
        obtain ⟨h1, h2⟩ := deleteEdges_adj.mp huw
        exact absurd (hE' _ w h1 ha) h2
  have htree_old : ∀ j (a b : Fin (D.n (e j))), a ≠ b →
      ¬ (G₁.deleteEdges (blockEdgeSet (D.H (e j)) (D.ψ (e j)))).Reachable (D.ψ (e j) a)
        (D.ψ (e j) b) := by
    intro j a b hab hr
    set E := blockEdgeSet (D.H (e j)) (D.ψ (e j)) with hEdef
    refine D.tree (e j) a b hab ?_
    have key := reach_closed (G' := G₁.deleteEdges E) (s := D.ψ (e j) a)
      (P := fun v => (v ∈ S ∧ (G₀.deleteEdges E).Reachable (D.ψ (e j) a) v) ∨
        (v ∉ S ∧ ∃ c, ψ' c ∈ S ∧ (G₀.deleteEdges E).Reachable (D.ψ (e j) a) (ψ' c)))
      (Or.inl ⟨hS _ _, Reachable.refl _⟩) ?_ hr
    · rcases key with h | h
      · exact h.2
      · exact absurd (hS _ _) h.1
    · rintro u w - huw hu
      obtain ⟨h1, h2⟩ := deleteEdges_adj.mp huw
      by_cases huS : u ∈ S <;> by_cases hwS : w ∈ S
      · rcases hu with ⟨-, hru⟩ | ⟨hu', -⟩
        · exact Or.inl ⟨hwS, hru.trans
            (deleteEdges_adj.mpr ⟨(hG0 u w).mpr ⟨h1, huS, hwS⟩, h2⟩).reachable⟩
        · exact absurd huS hu'
      · rcases hu with ⟨-, hru⟩ | ⟨hu', -⟩
        · obtain ⟨-, ⟨c, hc⟩⟩ := hout w u h1.symm hwS
          subst hc
          exact Or.inr ⟨hwS, c, huS, hru⟩
        · exact absurd huS hu'
      · rcases hu with ⟨hu', -⟩ | ⟨-, c, hcS, hrc⟩
        · exact absurd hu' huS
        · obtain ⟨-, ⟨d, rfl⟩⟩ := hout u w h1 huS
          exact Or.inl ⟨hwS, hrc.trans (hconn j c d hcS hwS)⟩
      · rcases hu with ⟨hu', -⟩ | ⟨-, hc⟩
        · exact absurd hu' huS
        · exact Or.inr ⟨hwS, hc⟩
  refine ⟨⟨optN N (fun j => D.n (e j)), optH H' (fun j => D.H (e j)),
    optψ ψ' (fun j => D.ψ (e j)), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro (_ | j)
    exacts [hN, D.two_le _]
  · rintro (_ | j)
    exacts [hd, D.diss _]
  · rintro (_ | j)
    exacts [hinj, D.inj _]
  · intro x y
    constructor
    · intro hxy
      by_cases hx : x ∈ S
      · by_cases hy : y ∈ S
        · obtain ⟨i, a, b, hab, rfl, rfl⟩ := (D.adj _ _).mp ((hG0 _ _).mpr ⟨hxy, hx, hy⟩)
          by_cases hi : ∃ j, e j = i
          · obtain ⟨j, rfl⟩ := hi
            exact ⟨some j, a, b, hab, rfl, rfl⟩
          · obtain ⟨a', ha'⟩ := hdrop i (fun j hj => hi ⟨j, hj⟩) a
            obtain ⟨b', hb'⟩ := hdrop i (fun j hj => hi ⟨j, hj⟩) b
            exact ⟨none, a', b', (hH a' b').mpr (by rw [ha', hb']; exact hxy), ha', hb'⟩
        · obtain ⟨⟨b, hb⟩, ⟨a, ha⟩⟩ := hout y x hxy.symm hy
          exact ⟨none, a, b, (hH a b).mpr (by rw [ha, hb]; exact hxy), ha, hb⟩
      · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hout x y hxy hx
        exact ⟨none, a, b, (hH a b).mpr (by rw [ha, hb]; exact hxy), ha, hb⟩
    · rintro ⟨(_ | j), a, b, h, rfl, rfl⟩
      · exact (hH a b).mp h
      · exact ((hG0 _ _).mp ((D.adj _ _).mpr ⟨e j, a, b, h, rfl, rfl⟩)).1
  · rintro (_ | j) (_ | j') hne a b a' b' ha hb
    · exact absurd rfl hne
    · have ha' : ψ' a = D.ψ (e j') a' := ha
      have hb' : ψ' b = D.ψ (e j') b' := hb
      have := hmeet j' a' b' a b ha' hb'
      subst this
      exact hinj (ha'.trans hb'.symm)
    · exact hmeet j a b a' b' ha.symm hb.symm
    · exact D.meet (e j) (e j') (fun h => hne (congrArg some (he h))) a b a' b' ha hb
  · rintro (_ | j)
    exacts [htree_new, htree_old j]

end Outerplanar
