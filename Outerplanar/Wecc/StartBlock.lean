/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Hanging

/-!
# Starting a block construction from a weighted-ECC core

`EarBlockBuilt G m₀ k S` (`Outerplanar/Wecc/Hanging.lean`) builds a graph from nothing. Here the
construction starts from a *core*: an induced copy of a weighted `k`-ECC graph `H'` on any finite
vertex type, followed by pendant vertices, ears on edges, hanging cliques and hanging weighted-ECC
blocks.

* `EarBlockExt G m₀ k S₀ S` — `S` is obtained from `S₀` by these four steps;
* `EarBlockExt.toEarBlockBuilt` — composing with a construction of `S₀`;
* `earBlockBuilt_image_of_wecc` — an induced copy of a weighted `k`-ECC graph is a construction:
  one vertex, then the rest of the copy hung at it as a block;
* `wecc_of_core` — **a graph obtained from a weighted `k`-ECC core by pendant vertices, ears on
  edges, hanging cliques and hanging weighted-ECC blocks is weighted `k`-ECC for `k ≥ 4`.**

The ears on the edges of the core are Proposition 0 (c) of the note ("edge decoration"): in the
proof (`ZG_ge_block`) the ear is absorbed into a pair profile on its edge by the face closure
(`FaceClosed`), and the core then takes the profile through `WECC.profile`. In particular a strip
whose root edge is kept is free, and a strip without its root edge reduces to its face path
(Lemma 1 of the note): the face path is part of the core, and the rest of the strip consists of
ears on the edges of the path.

## Provenance

`ai_research_notes/k24free/FABLE_TWO_ROOT_IDEAS.md`, §1 (Proposition 0 (b), (c)) and §2
(Lemma 1, Theorem 1), refereed in `ai_research_notes/k24free/REFEREE_TWO_ROOT.md` (§1, §2)
(2026-11 AI research collaboration on this repository).

Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar

open Finset Wecc

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `S` is obtained from `S₀` by pendant vertices, ears of at least `m₀` vertices on edges,
hanging cliques and hanging weighted `k`-ECC blocks. -/
inductive EarBlockExt (m₀ k : ℕ) (S₀ : Finset V) : Finset V → Prop
  | base : EarBlockExt m₀ k S₀ S₀
  | pendant (S : Finset V) (x : V) (hx : x ∉ S) (hS : EarBlockExt m₀ k S₀ S)
      (hdeg : (S.filter (G.Adj x)).card ≤ 1) : EarBlockExt m₀ k S₀ (insert x S)
  | ear (S : Finset V) (m : ℕ) (hm : 1 ≤ m) (hm₀ : m₀ ≤ m) (u v : V) (hu : u ∈ S) (hv : v ∈ S)
      (huv : G.Adj u v) (x : Fin m → V) (hinj : Function.Injective x) (hxS : ∀ j, x j ∉ S)
      (hS : EarBlockExt m₀ k S₀ S)
      (hold : ∀ j, ∀ y ∈ S, G.Adj (x j) y ↔ (j.val = 0 ∧ y = u) ∨ (j.val + 1 = m ∧ y = v))
      (hnew : ∀ j j', G.Adj (x j) (x j') ↔ j.val + 1 = j'.val ∨ j'.val + 1 = j.val) :
      EarBlockExt m₀ k S₀ (S ∪ univ.image x)
  | clique (S : Finset V) (w : V) (hw : w ∈ S) (r : ℕ) (x : Fin r → V)
      (hinj : Function.Injective x) (hxS : ∀ j, x j ∉ S) (hS : EarBlockExt m₀ k S₀ S)
      (hold : ∀ j, ∀ y ∈ S, G.Adj (x j) y ↔ y = w)
      (hnew : ∀ j j', G.Adj (x j) (x j') ↔ j ≠ j') :
      EarBlockExt m₀ k S₀ (S ∪ univ.image x)
  | block (S : Finset V) (w : V) (r : ℕ) (x : Fin r → V) (H : SimpleGraph (Fin (r + 1)))
      [DecidableRel H.Adj] (hH : WECC H k) (hb : IsHangingBlock G S w x H)
      (hS : EarBlockExt m₀ k S₀ S) : EarBlockExt m₀ k S₀ (S ∪ univ.image x)

variable {G} in
theorem EarBlockExt.toEarBlockBuilt {m₀ k : ℕ} {S₀ S : Finset V}
    (h : EarBlockExt G m₀ k S₀ S) (h₀ : EarBlockBuilt G m₀ k S₀) : EarBlockBuilt G m₀ k S := by
  induction h with
  | base => exact h₀
  | pendant S x hx _ hdeg ih => exact .pendant S x hx ih hdeg
  | ear S m hm hm₀ u v hu hv huv x hinj hxS _ hold hnew ih =>
    exact .ear S m hm hm₀ u v hu hv huv x hinj hxS ih hold hnew
  | clique S w hw r x hinj hxS _ hold hnew ih => exact .clique S w hw r x hinj hxS ih hold hnew
  | block S w r x H hH hb _ ih => exact .block S w r x H hH hb ih

/-- A numbering of a finite type by `Fin (r + 1)` that puts a given element first. -/
theorem exists_equiv_fin_zero {W : Type} [Fintype W] (w₀ : W) :
    ∃ r : ℕ, ∃ e : Fin (r + 1) ≃ W, e 0 = w₀ := by
  have hc : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨w₀⟩
  let e₁ : W ≃ Fin (Fintype.card W - 1 + 1) :=
    (Fintype.equivFin W).trans (finCongr (by omega))
  refine ⟨Fintype.card W - 1, (Equiv.swap 0 (e₁ w₀)).trans e₁.symm, ?_⟩
  simp

/-- **An induced copy of a weighted `k`-ECC graph is a block construction**: one vertex, then the
rest of the copy hung at it. -/
theorem earBlockBuilt_image_of_wecc {W : Type} [Fintype W] [DecidableEq W]
    (H' : SimpleGraph W) [DecidableRel H'.Adj] {m₀ k : ℕ} (hH : WECC H' k) (φ : W → V)
    (hφ : Function.Injective φ) (hadj : ∀ a b, G.Adj (φ a) (φ b) ↔ H'.Adj a b) (w₀ : W) :
    EarBlockBuilt G m₀ k (univ.image φ) := by
  obtain ⟨r, e, he⟩ := exists_equiv_fin_zero w₀
  have inst : DecidableRel (H'.comap e).Adj := fun a b =>
    inferInstanceAs (Decidable (H'.Adj (e a) (e b)))
  have hHw : WECC (H'.comap e) k := hH.iso (SimpleGraph.Iso.comap e H').symm
  have h1 : EarBlockBuilt G m₀ k {φ w₀} := by
    have := EarBlockBuilt.pendant (G := G) (m₀ := m₀) (k := k) ∅ (φ w₀)
      (Finset.notMem_empty _) .empty (by simp)
    simpa using this
  have hxw : ∀ j : Fin r, φ (e j.succ) ≠ φ w₀ := by
    intro j hj
    have := hφ hj
    rw [← he] at this
    exact Fin.succ_ne_zero j (e.injective this)
  have hb : IsHangingBlock G {φ w₀} (φ w₀) (fun j => φ (e j.succ)) (H'.comap e) :=
    { hw := mem_singleton_self _
      hinj := fun j j' hjj => Fin.succ_injective _ (e.injective (hφ hjj))
      hxS := fun j hj => hxw j (mem_singleton.mp hj)
      hold := by
        intro j y hy
        rw [mem_singleton.mp hy]
        simp only [true_and, SimpleGraph.comap_adj, he]
        exact hadj _ _
      hnew := fun j j' => by
        simp only [SimpleGraph.comap_adj]
        exact hadj _ _ }
  have h2 := EarBlockBuilt.block {φ w₀} (φ w₀) r _ (H'.comap e) hHw hb h1
  convert h2 using 1
  ext z
  simp only [mem_image, mem_univ, true_and, mem_union, mem_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨i, rfl⟩ := e.surjective a
    refine Fin.cases (motive := fun i => φ (e i) = φ w₀ ∨ ∃ j : Fin r, φ (e j.succ) = φ (e i)) ?_
      (fun j => ?_) i
    · exact Or.inl (by rw [he])
    · exact Or.inr ⟨j, rfl⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨w₀, rfl⟩
    · exact ⟨e j.succ, rfl⟩

/-- **Weighted ECC of a graph built from a weighted-ECC core** (`k ≥ 4`): an induced copy of a
weighted `k`-ECC graph `H'`, followed by pendant vertices, ears on edges, hanging cliques and
hanging weighted `k`-ECC blocks. -/
theorem wecc_of_core {W : Type} [Fintype W] [DecidableEq W] (H' : SimpleGraph W)
    [DecidableRel H'.Adj] {k : ℕ} (hk : 4 ≤ k) (hH : WECC H' k) (φ : W → V)
    (hφ : Function.Injective φ) (hadj : ∀ a b, G.Adj (φ a) (φ b) ↔ H'.Adj a b) (w₀ : W)
    (hext : EarBlockExt G 1 k (univ.image φ) univ) : WECC G k :=
  wecc_of_earBlockBuilt_of_four_le G hk
    (hext.toEarBlockBuilt (earBlockBuilt_image_of_wecc G H' hH φ hφ hadj w₀))

/-- The unweighted corollary: such graphs are `k`-ECC for `k ≥ 4`. -/
theorem ecc_of_core {W : Type} [Fintype W] [DecidableEq W] (H' : SimpleGraph W)
    [DecidableRel H'.Adj] {k : ℕ} (hk : 4 ≤ k) (hH : WECC H' k) (φ : W → V)
    (hφ : Function.Injective φ) (hadj : ∀ a b, G.Adj (φ a) (φ b) ↔ H'.Adj a b) (w₀ : W)
    (hext : EarBlockExt G 1 k (univ.image φ) univ) : G.ECCAt k :=
  (wecc_of_core G H' hk hH φ hφ hadj w₀ hext).eccAt

end Outerplanar
