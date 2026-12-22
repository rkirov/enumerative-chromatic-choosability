/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Tree
import Outerplanar.Wecc.Dichotomy.Decomp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma

/-!
# Hanging tree decompositions under a new root

* `touch G Y`: the edges of `G` with an end in `Y`;
* `TreeDec.Adapted T`: the bags of a decomposition `T` of `touch G Y` lie in `Y ∪ nbd G Y`, and the
  root bag contains `nbd G Y`;
* `glue`: decompositions `T j` of `touch G (Z j)`, for disjoint sets `Z j` with all neighbours in
  `R`, hang under a new root with bag `R`;
* `TreeDec.mult`: the number of bags containing a pair, and its value for `glue` (`mult_glue`).

No re-rooting is needed, since the root bag of each `T j` already contains all it shares with `R`.

## Provenance

Paper proof: `ai_research_notes/MINOR_DICHOTOMY_STAGE3_PROOF.md`, Lemma 4 (Claude, 2026-12-22); the
construction is standard. Formalized by Claude.
-/

namespace Outerplanar.Wecc.Dichotomy

open Finset

variable {V : Type} {G : SimpleGraph V}

/-- The edges of `G` with at least one end in `Y`. -/
def touch (G : SimpleGraph V) (Y : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ (a ∈ Y ∨ b ∈ Y)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

theorem touch_univ [Fintype V] (G : SimpleGraph V) : touch G univ = G := by
  ext a b
  exact ⟨fun h => h.1, fun h => ⟨h, Or.inl (mem_univ a)⟩⟩

namespace TreeDec

/-- The number of bags containing both `u` and `v`. -/
def mult [DecidableEq V] (T : TreeDec G) (u v : V) : ℕ :=
  (univ.filter fun i => u ∈ T.bag i ∧ v ∈ T.bag i).card

theorem mult_comm [DecidableEq V] (T : TreeDec G) (u v : V) : T.mult u v = T.mult v u := by
  unfold mult
  exact congrArg card (filter_congr fun i _ => and_comm)

theorem mult_eq_zero [DecidableEq V] {T : TreeDec G} {u v : V}
    (h : ∀ i, u ∈ T.bag i → v ∉ T.bag i) : T.mult u v = 0 :=
  card_eq_zero.mpr (filter_eq_empty_iff.mpr fun i _ hi => h i hi.1 hi.2)

theorem top_of_mem_root {T : TreeDec G} {v : V} (h : v ∈ T.bag T.root) : T.top v = T.root := by
  by_contra hne
  exact (T.climb v T.root h (Ne.symm hne)).1 rfl

/-- The bags lie in `Y ∪ nbd G Y`, and the root bag contains `nbd G Y`. -/
structure Adapted [Fintype V] [DecidableEq V] {Y : Finset V} (T : TreeDec (touch G Y)) : Prop where
  root_bag : nbd G Y ⊆ T.bag T.root
  bag_sub : ∀ i, T.bag i ⊆ Y ∪ nbd G Y

end TreeDec

variable [Fintype V] [DecidableEq V] {J : Type} [Fintype J] [DecidableEq J]

/-- The data for hanging the decompositions `T j` of the edges touching `Z j` under a root with bag
`R`, to obtain a decomposition of the edges touching `Y`. -/
structure Hang (G : SimpleGraph V) (Y R : Finset V) (Z : J → Finset V)
    (T : ∀ j, TreeDec (touch G (Z j))) : Prop where
  adapted : ∀ j, (T j).Adapted
  disj : ∀ j j' v, v ∈ Z j → v ∈ Z j' → j = j'
  off : ∀ j, ∀ v ∈ Z j, v ∉ R
  nbd_sub : ∀ j, nbd G (Z j) ⊆ R
  cover : ∀ a b, (touch G Y).Adj a b → (a ∈ R ∧ b ∈ R) ∨ ∃ j, a ∈ Z j ∨ b ∈ Z j

variable {Y R : Finset V} {Z : J → Finset V} {T : ∀ j, TreeDec (touch G (Z j))}

omit [Fintype J] [DecidableEq J] in
theorem Hang.mem_of_notMem (h : Hang G Y R Z T) {j : J} {i : (T j).I} {v : V}
    (hv : v ∈ (T j).bag i) (hR : v ∉ R) : v ∈ Z j :=
  (mem_union.mp ((h.adapted j).bag_sub i hv)).resolve_right fun h' => hR (h.nbd_sub j h')

omit [Fintype J] [DecidableEq J] in
theorem Hang.mem_nbd_of_mem (h : Hang G Y R Z T) {j : J} {i : (T j).I} {v : V}
    (hv : v ∈ (T j).bag i) (hR : v ∈ R) : v ∈ nbd G (Z j) :=
  (mem_union.mp ((h.adapted j).bag_sub i hv)).resolve_left fun h' => h.off j v h' hR

open Classical in
/-- The top bag of `v` in `glue`. -/
noncomputable def glueTop (T : ∀ j, TreeDec (touch G (Z j))) (v : V) : Option (Σ j, (T j).I) :=
  if h : ∃ j, v ∈ Z j then some ⟨h.choose, (T h.choose).top v⟩ else none

omit [DecidableEq J] in
theorem Hang.glueTop_eq (h : Hang G Y R Z T) {j : J} {v : V} (hv : v ∈ Z j) :
    glueTop T v = some ⟨j, (T j).top v⟩ := by
  have hex : ∃ j, v ∈ Z j := ⟨j, hv⟩
  have hj : hex.choose = j := h.disj _ _ v hex.choose_spec hv
  unfold glueTop
  rw [dite_eq_left hex]
  exact congrArg (fun j => some (⟨j, (T j).top v⟩ : Σ j, (T j).I)) hj

/-- **Hanging decompositions under a new root** (Lemma 4). -/
noncomputable def glue (h : Hang G Y R Z T) : TreeDec (touch G Y) where
  I := Option (Σ j, (T j).I)
  root := none
  par := fun i => i.elim none fun x =>
    if x.2 = (T x.1).root then none else some ⟨x.1, (T x.1).par x.2⟩
  rank := fun i => i.elim 0 fun x => (T x.1).rank x.2 + 1
  par_root := rfl
  rank_lt := by
    rintro (_ | ⟨j, i⟩) hi
    · exact absurd rfl hi
    · by_cases hr : i = (T j).root
      · simp only [Option.elim_some, ite_eq_left hr, Option.elim_none]
        exact Nat.succ_pos _
      · simp only [Option.elim_some, ite_eq_right hr]
        exact Nat.succ_lt_succ ((T j).rank_lt i hr)
  bag := fun i => i.elim R fun x => (T x.1).bag x.2
  top := glueTop T
  climb := by
    rintro v (_ | ⟨j, i⟩) hv hne
    · refine absurd ?_ hne
      unfold glueTop
      rw [dite_eq_right]
      rintro ⟨j, hj⟩
      exact h.off j v hj hv
    · refine ⟨Option.some_ne_none _, ?_⟩
      have hv' : v ∈ (T j).bag i := hv
      by_cases hr : i = (T j).root
      · simp only [Option.elim_some, ite_eq_left hr, Option.elim_none]
        by_contra hR
        rw [h.glueTop_eq (h.mem_of_notMem hv' hR)] at hne
        refine hne ?_
        rw [TreeDec.top_of_mem_root (hr ▸ hv'), hr]
      · simp only [Option.elim_some, ite_eq_right hr]
        refine ((T j).climb v i hv' ?_).2
        intro hi
        by_cases hR : v ∈ R
        · exact hr (hi.trans (TreeDec.top_of_mem_root
            ((h.adapted j).root_bag (h.mem_nbd_of_mem hv' hR))))
        · rw [h.glueTop_eq (h.mem_of_notMem hv' hR)] at hne
          exact hne (by rw [← hi])
  cover := by
    intro a b hab
    rcases h.cover a b hab with hR | ⟨j, hj⟩
    · exact ⟨none, hR⟩
    · obtain ⟨i, hi⟩ := (T j).cover a b ⟨hab.1, hj⟩
      exact ⟨some ⟨j, i⟩, hi⟩

theorem glue_adapted (h : Hang G Y R Z T) (hR : nbd G Y ⊆ R) (hR' : R ⊆ Y ∪ nbd G Y)
    (hZ : ∀ j, Z j ⊆ Y) : (glue h).Adapted where
  root_bag := hR
  bag_sub := by
    rintro (_ | ⟨j, i⟩)
    · exact hR'
    · intro v hv
      rcases mem_union.mp ((h.adapted j).bag_sub i hv) with h1 | h1
      · exact mem_union_left _ (hZ j h1)
      · exact hR' (h.nbd_sub j h1)

theorem card_bag_glue (h : Hang G Y R Z T) {b : ℕ} (hR : R.card ≤ b)
    (hT : ∀ j i, ((T j).bag i).card ≤ b) (i : (glue h).I) : ((glue h).bag i).card ≤ b := by
  rcases i with _ | ⟨j, i⟩
  exacts [hR, hT j i]

theorem mult_glue (h : Hang G Y R Z T) (u v : V) :
    (glue h).mult u v = (if u ∈ R ∧ v ∈ R then 1 else 0) + ∑ j, (T j).mult u v := by
  have key : (glue h).mult u v = ∑ i : Option (Σ j, (T j).I),
      if u ∈ i.elim R (fun x => (T x.1).bag x.2) ∧ v ∈ i.elim R (fun x => (T x.1).bag x.2)
        then 1 else 0 := by
    unfold TreeDec.mult
    rw [card_filter]
    rfl
  rw [key, Fintype.sum_option, Fintype.sum_sigma]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun j _ => ?_)
  unfold TreeDec.mult
  rw [card_filter]
  rfl

end Outerplanar.Wecc.Dichotomy
