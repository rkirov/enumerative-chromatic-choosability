/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Function.Iterate

/-!
# Rooted tree decompositions and the first step towards a bag

`TreeDec G` is a tree decomposition of `G`, given by a parent function on a finite index type. The
connectedness of the set of bags containing a vertex `v` is the field `climb`: from a bag
containing `v` one may follow parents, staying in bags containing `v`, until `top v` is reached.
Vertices in no bag are allowed (they are isolated, by `cover`).

`TreeDec.Bounded T b p`: every bag has at most `b` vertices, and every pair of distinct vertices
lies in at most `p` bags.

For the messages of §3.2 the tree enters only through `T.nxt i w`, the neighbour of `i` on the way
to `w`, and the following facts about a tree edge `T.Adj i d`:

* `nxt_self_of_adj`, `adj_nxt`: the first step is a neighbour, and a neighbour is one step away;
* `nxt_ne_iff`: the bags on the two sides of a tree edge are complementary;
* `nxt_eq_nxt`: outside the edge, the first steps towards its two ends agree;
* `mem_of_nxt`: the running intersection property.

`exists_max` supplies the leaves for the induction of §3.4.

## Provenance

Standard notions, in the form proposed in `ai_research_notes/MINOR_DICHOTOMY_LEAN_PLAN.md`.
Formalized by Claude.
-/

namespace Outerplanar.Wecc.Dichotomy

open Finset

variable {V : Type}

/-- A rooted tree decomposition: a parent function with a decreasing rank, bags, and the top bag of
each vertex. -/
structure TreeDec (G : SimpleGraph V) where
  /-- The nodes of the tree. -/
  I : Type
  [fintypeI : Fintype I]
  [decEqI : DecidableEq I]
  /-- The root. -/
  root : I
  /-- The parent function; the tree edges join `i` and `par i` for `i ≠ root`. -/
  par : I → I
  /-- A function decreasing along the parent function, which excludes cycles. -/
  rank : I → ℕ
  par_root : par root = root
  rank_lt : ∀ i, i ≠ root → rank (par i) < rank i
  /-- The bags. -/
  bag : I → Finset V
  /-- The bag nearest to the root among those containing a vertex. -/
  top : V → I
  climb : ∀ v i, v ∈ bag i → i ≠ top v → i ≠ root ∧ v ∈ bag (par i)
  cover : ∀ a b, G.Adj a b → ∃ i, a ∈ bag i ∧ b ∈ bag i

attribute [instance] TreeDec.fintypeI TreeDec.decEqI

namespace TreeDec

variable {G : SimpleGraph V}

/-- Bags have at most `b` vertices, and pairs lie in at most `p` bags. -/
structure Bounded [DecidableEq V] (T : TreeDec G) (b p : ℕ) : Prop where
  card_bag : ∀ i, (T.bag i).card ≤ b
  pair : ∀ u v, u ≠ v → (univ.filter fun i => u ∈ T.bag i ∧ v ∈ T.bag i).card ≤ p

variable (T : TreeDec G)

/-- `c` is an ancestor of `i`, or `i` itself. -/
def Anc (c i : T.I) : Prop := ∃ n, T.par^[n] i = c

variable {T}

theorem Anc.refl (i : T.I) : T.Anc i i := ⟨0, rfl⟩

theorem Anc.par {c i : T.I} (h : T.Anc c i) : T.Anc (T.par c) i := by
  obtain ⟨n, rfl⟩ := h
  exact ⟨n + 1, Function.iterate_succ_apply' _ _ _⟩

theorem Anc.of_par {c i : T.I} (h : T.Anc c (T.par i)) : T.Anc c i := by
  obtain ⟨n, h⟩ := h
  exact ⟨n + 1, by rw [Function.iterate_succ_apply]; exact h⟩

theorem Anc.up {c i : T.I} (h : T.Anc c i) (hne : c ≠ i) : T.Anc c (T.par i) := by
  obtain ⟨n, h⟩ := h
  cases n with
  | zero => exact absurd h.symm hne
  | succ n => exact ⟨n, by rw [← Function.iterate_succ_apply]; exact h⟩

theorem rank_par_le (i : T.I) : T.rank (T.par i) ≤ T.rank i := by
  by_cases h : i = T.root
  · rw [h, T.par_root]
  · exact (T.rank_lt i h).le

theorem Anc.rank_le {c i : T.I} (h : T.Anc c i) : T.rank c ≤ T.rank i := by
  obtain ⟨n, rfl⟩ := h
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact (rank_par_le _).trans ih

theorem Anc.rank_lt {c i : T.I} (h : T.Anc c i) (hne : c ≠ i) : T.rank c < T.rank i := by
  by_cases hi : i = T.root
  · subst hi
    obtain ⟨n, h⟩ := h
    exact absurd (h.symm.trans (Function.iterate_fixed T.par_root n)) hne
  · exact (h.up hne).rank_le.trans_lt (T.rank_lt i hi)

theorem anc_root (i : T.I) : T.Anc T.root i := by
  induction hn : T.rank i using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    by_cases hi : i = T.root
    · rw [hi]; exact Anc.refl _
    · exact (ih _ (hn ▸ T.rank_lt i hi) (T.par i) rfl).of_par

theorem Anc.total {c d i : T.I} (hc : T.Anc c i) (hd : T.Anc d i) : T.Anc c d ∨ T.Anc d c := by
  obtain ⟨n, rfl⟩ := hc
  obtain ⟨m, rfl⟩ := hd
  rcases le_total n m with h | h
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
    exact Or.inr ⟨l, by rw [← Function.iterate_add_apply, add_comm]⟩
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
    exact Or.inl ⟨l, by rw [← Function.iterate_add_apply, add_comm]⟩

/-- Two children of the same node below which `i` lies are equal. -/
theorem child_unique {c d i : T.I} (hc : c ≠ T.root) (hd : d ≠ T.root) (h : T.par c = T.par d)
    (hci : T.Anc c i) (hdi : T.Anc d i) : c = d := by
  by_contra hne
  rcases hci.total hdi with h' | h'
  · have h1 := (h'.up hne).rank_le
    rw [← h] at h1
    exact absurd (T.rank_lt c hc) (not_lt.mpr h1)
  · have h1 := (h'.up (Ne.symm hne)).rank_le
    rw [h] at h1
    exact absurd (T.rank_lt d hd) (not_lt.mpr h1)

theorem exists_child {u i : T.I} (h : T.Anc u i) (hne : u ≠ i) :
    ∃ c, c ≠ T.root ∧ T.par c = u ∧ T.Anc c i := by
  obtain ⟨n, h⟩ := h
  induction n generalizing u with
  | zero => exact absurd h.symm hne
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h
    by_cases hr : T.par^[n] i = T.root
    · rw [hr, T.par_root] at h
      exact ih hne (hr.trans h)
    · exact ⟨_, hr, h, n, rfl⟩

open Classical in
/-- Some element with the property `q`, or `e` if there is none. -/
private noncomputable def pick {α : Type} (q : α → Prop) (e : α) : α :=
  if h : ∃ c, q c then h.choose else e

variable (T) in
/-- The neighbour of `i` on the way to `w`: the child of `i` above `w` if there is one, and the
parent of `i` otherwise. -/
noncomputable def nxt (i w : T.I) : T.I :=
  pick (fun c => c ≠ T.root ∧ T.par c = i ∧ T.Anc c w) (T.par i)

variable (T) in
/-- Adjacency in the tree. -/
def Adj (i d : T.I) : Prop := (i ≠ T.root ∧ T.par i = d) ∨ (d ≠ T.root ∧ T.par d = i)

theorem Adj.symm {i d : T.I} (h : T.Adj i d) : T.Adj d i := Or.symm h

theorem par_par_ne {c : T.I} (hc : c ≠ T.root) : T.par (T.par c) ≠ c := by
  intro h
  have := (rank_par_le (T.par c)).trans_lt (T.rank_lt c hc)
  rw [h] at this
  exact lt_irrefl _ this

/-- The bags seen from `par c` through `c` are those below `c`. -/
theorem nxt_par_eq_iff {c : T.I} (hc : c ≠ T.root) (w : T.I) :
    T.nxt (T.par c) w = c ↔ T.Anc c w := by
  unfold nxt pick
  split_ifs with h
  · obtain ⟨h1, h2, h3⟩ := h.choose_spec
    exact ⟨fun h' => h' ▸ h3, fun h' => child_unique h1 hc h2 h3 h'⟩
  · exact ⟨fun h' => absurd h' (par_par_ne hc), fun h' => absurd ⟨c, hc, rfl, h'⟩ h⟩

/-- The bags seen from `c` through `par c` are those not below `c`. -/
theorem nxt_eq_par_iff {c : T.I} (hc : c ≠ T.root) {w : T.I} (hw : w ≠ c) :
    T.nxt c w = T.par c ↔ ¬ T.Anc c w := by
  unfold nxt pick
  split_ifs with h
  · obtain ⟨h1, h2, h3⟩ := h.choose_spec
    refine ⟨fun h' => ?_, fun h' => absurd (h2 ▸ h3.par) h'⟩
    have h4 := congrArg T.par h'
    rw [h2] at h4
    exact absurd h4.symm (par_par_ne hc)
  · exact ⟨fun _ h' => h (exists_child h' hw.symm), fun _ => rfl⟩

theorem adj_nxt {i w : T.I} (hw : w ≠ i) : T.Adj i (T.nxt i w) := by
  unfold nxt pick
  split_ifs with h
  · obtain ⟨h1, h2, -⟩ := h.choose_spec
    exact Or.inr ⟨h1, h2⟩
  · refine Or.inl ⟨?_, rfl⟩
    rintro rfl
    exact h (exists_child (anc_root w) hw.symm)

theorem nxt_self_of_adj {i d : T.I} (h : T.Adj i d) : T.nxt i d = d := by
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · have hne : T.par i ≠ i := fun h' => by
      have := T.rank_lt i h; rw [h'] at this; exact lt_irrefl _ this
    rw [nxt_eq_par_iff h hne]
    exact fun h' => absurd (T.rank_lt i h) (not_lt.mpr h'.rank_le)
  · rw [nxt_par_eq_iff h]; exact Anc.refl _

theorem Adj.ne {i d : T.I} (h : T.Adj i d) : d ≠ i := by
  have key : ∀ c, c ≠ T.root → T.par c ≠ c := fun c hc h' => by
    have := T.rank_lt c hc; rw [h'] at this; exact lt_irrefl _ this
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
  exacts [key i h, (key d h).symm]

/-- The two sides of a tree edge are complementary. -/
theorem nxt_ne_iff {i d : T.I} (h : T.Adj i d) {w : T.I} (hw : w ≠ i) :
    T.nxt i w ≠ d ↔ w ≠ d ∧ T.nxt d w = i := by
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · rw [Ne, nxt_eq_par_iff h hw, not_not, nxt_par_eq_iff h]
    refine ⟨fun h' => ⟨?_, h'⟩, fun h' => h'.2⟩
    rintro rfl
    exact absurd (T.rank_lt i h) (not_lt.mpr h'.rank_le)
  · rw [Ne, nxt_par_eq_iff h]
    constructor
    · intro h'
      have : w ≠ d := fun h'' => h' (h'' ▸ Anc.refl _)
      exact ⟨this, (nxt_eq_par_iff h this).mpr h'⟩
    · exact fun h' => (nxt_eq_par_iff h h'.1).mp h'.2

theorem nxt_eq_nxt_par {c w : T.I} (hc : c ≠ T.root) (h1 : w ≠ c) (h2 : w ≠ T.par c) :
    T.nxt w c = T.nxt w (T.par c) := by
  have key : ∀ d, d ≠ T.root ∧ T.par d = w ∧ T.Anc d c
      ↔ d ≠ T.root ∧ T.par d = w ∧ T.Anc d (T.par c) := by
    intro d
    refine ⟨fun ⟨h3, h4, h5⟩ => ⟨h3, h4, h5.up ?_⟩, fun ⟨h3, h4, h5⟩ => ⟨h3, h4, h5.of_par⟩⟩
    rintro rfl
    exact h2 h4.symm
  unfold nxt
  rw [funext fun d => propext (key d)]

/-- Outside a tree edge, the first steps towards its two ends agree. -/
theorem nxt_eq_nxt {i d w : T.I} (h : T.Adj i d) (h1 : w ≠ i) (h2 : w ≠ d) :
    T.nxt w i = T.nxt w d := by
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact nxt_eq_nxt_par h h1 h2
  · exact (nxt_eq_nxt_par h h2 h1).symm

/-! ### Running intersection -/

theorem anc_top {v : V} {i : T.I} (h : v ∈ T.bag i) : T.Anc (T.top v) i := by
  induction hn : T.rank i using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    by_cases hi : i = T.top v
    · rw [← hi]; exact Anc.refl _
    · obtain ⟨h1, h2⟩ := T.climb v i h hi
      exact (ih _ (hn ▸ T.rank_lt i h1) h2 rfl).of_par

theorem mem_of_anc {v : V} {c i : T.I} (h : v ∈ T.bag i) (hc : T.Anc c i)
    (ht : T.Anc (T.top v) c) : v ∈ T.bag c := by
  obtain ⟨n, hn⟩ := hc
  induction n generalizing i with
  | zero => exact hn ▸ h
  | succ n ih =>
    by_cases hi : i = T.top v
    · have h1 : T.Anc c i := ⟨n + 1, hn⟩
      by_cases h2 : c = i
      · exact h2 ▸ h
      · exact absurd (h1.rank_lt h2) (not_lt.mpr (hi ▸ ht.rank_le))
    · exact ih (T.climb v i h hi).2 hn

/-- **Running intersection.** A vertex of the bag `i` lying in a bag beyond the neighbour `d` lies
in the bag `d`. -/
theorem mem_of_nxt {i d w : T.I} (h : T.Adj i d) (hw : w ≠ i) (hn : T.nxt i w = d) {v : V}
    (h1 : v ∈ T.bag w) (h2 : v ∈ T.bag i) : v ∈ T.bag d := by
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · rw [nxt_eq_par_iff h hw] at hn
    exact (T.climb v i h2 (fun h' => hn (h' ▸ anc_top h1))).2
  · rw [nxt_par_eq_iff h] at hn
    refine mem_of_anc h1 hn ?_
    rcases (anc_top h1).total hn with h' | h'
    · exact h'
    · exact absurd (T.rank_lt d h) (not_lt.mpr (h'.rank_le.trans (anc_top h2).rank_le))

/-! ### Leaves of parent-closed sets -/

variable (T) in
/-- A set of nodes containing the root and closed under the parent function. -/
structure Closed (J : Finset T.I) : Prop where
  root_mem : T.root ∈ J
  par_mem : ∀ i ∈ J, T.par i ∈ J

theorem closed_univ : T.Closed univ := ⟨mem_univ _, fun _ _ => mem_univ _⟩

/-- **Leaf removal.** A parent-closed set other than the root alone has a node `l` whose removal
leaves a parent-closed set, and the other nodes are not below `l`. -/
theorem Closed.exists_leaf {J : Finset T.I} (hJ : T.Closed J) (hne : J ≠ {T.root}) :
    ∃ l ∈ J, l ≠ T.root ∧ T.Closed (J.erase l) ∧ ∀ j ∈ J.erase l, ¬ T.Anc l j := by
  obtain ⟨l, hl, hmax⟩ := J.exists_max_image T.rank ⟨_, hJ.root_mem⟩
  have hlr : l ≠ T.root := by
    rintro rfl
    refine hne (Finset.eq_singleton_iff_unique_mem.mpr ⟨hl, fun j hj => ?_⟩)
    by_contra h
    exact absurd ((anc_root j).rank_lt (Ne.symm h)) (not_lt.mpr (hmax j hj))
  refine ⟨l, hl, hlr, ⟨Finset.mem_erase.mpr ⟨hlr.symm, hJ.root_mem⟩, fun i hi => ?_⟩,
    fun j hj h => ?_⟩
  · refine Finset.mem_erase.mpr ⟨?_, hJ.par_mem i (Finset.mem_of_mem_erase hi)⟩
    rintro rfl
    have hir : i ≠ T.root := by
      rintro rfl; exact hlr T.par_root
    exact absurd (T.rank_lt i hir) (not_lt.mpr (hmax i (Finset.mem_of_mem_erase hi)))
  · exact absurd (h.rank_lt (Finset.ne_of_mem_erase hj).symm)
      (not_lt.mpr (hmax j (Finset.mem_of_mem_erase hj)))

/-! ### The decomposition with one bag -/

/-- **Sanity check**: every finite graph has the decomposition with a single bag. -/
def single [Fintype V] (G : SimpleGraph V) : TreeDec G where
  I := Unit
  root := ()
  par := id
  rank := fun _ => 0
  par_root := rfl
  rank_lt := fun _ h => absurd rfl h
  bag := fun _ => univ
  top := fun _ => ()
  climb := fun _ _ _ h => absurd rfl h
  cover := fun _ _ _ => ⟨(), mem_univ _, mem_univ _⟩

theorem single_bounded [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    (single G).Bounded (Fintype.card V) 1 :=
  ⟨fun _ => le_rfl, fun _ _ _ => (Finset.card_le_univ _).trans (le_of_eq Fintype.card_unit)⟩

end TreeDec

end Outerplanar.Wecc.Dichotomy
