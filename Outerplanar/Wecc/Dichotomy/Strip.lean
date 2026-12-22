/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Calibrate

/-!
# The global weight and the removal of leaves

The global weight of a parent-closed set `J` of bags is

  `mu J = ∏ j ∈ J, wt j / ∏ c ∈ J, c ≠ root, sepW c`,

where `wt j = exp (expo j) / Zb j` is the weight of a bag without its matrices and `sepW c` is the
common reduced marginal on the separator of `c` and its parent. `Sys.strip` is the identity (9), in
the following form: for a bag `i ∈ J`, matrices `P'` which agree with `P` on all edges **not**
inside `bag i`, and a function `g` of the bag `i`, the average of `mu J · ∏ P' · g` over all
configurations equals the average of `wt i · ∏ P' · g` over the edges inside the bag `i` alone.

The proof is by removal of a leaf `l` of `J`. If `i ≠ l` the factor of `l` integrates to one, by the
definition of `sepW l`. If `i = l` it is transferred to the parent of `l`, by calibration, after
replacing `P'` by `P` on the edges outside the parent bag. In this way the tree need not be rooted
again at `i`.

## Provenance

`Outerplanar/Wecc/MinorDichotomy.md`, §3.4, refereed in
`ai_research_notes/REFEREE_MINOR_DICHOTOMY.md`. The simultaneous statement for all bags `i`, which
replaces the choice of a root, is an adaptation made for the formalization. Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k]

variable {G : SimpleGraph V} {T : TreeDec G} {E : Finset (V × V)}
  {P P' : V × V → Fin k → Fin k → ℝ} {b p : ℕ} {a : T.I → V → Fin k → ℝ}
  {r : T.I → T.I → (V → Fin k) → ℝ}

/-! ### Weights -/

/-- The normalised weight of a bag, without the matrices. -/
noncomputable def wt (E : Finset (V × V)) (P : V × V → Fin k → Fin k → ℝ)
    (a : T.I → V → Fin k → ℝ) (r : T.I → T.I → (V → Fin k) → ℝ) (i : T.I) (x : V → Fin k) : ℝ :=
  Real.exp (expo a r i x) / Zb E P a r i

/-- The weight of the separator of `c` and its parent. -/
noncomputable def sepW (E : Finset (V × V)) (P : V × V → Fin k → Fin k → ℝ)
    (a : T.I → V → Fin k → ℝ) (r : T.I → T.I → (V → Fin k) → ℝ) (c : T.I) (x : V → Fin k) : ℝ :=
  red E P a r c (T.par c) x / Zb E P a r c

/-- The global weight of a set of bags. -/
noncomputable def mu (E : Finset (V × V)) (P : V × V → Fin k → Fin k → ℝ)
    (a : T.I → V → Fin k → ℝ) (r : T.I → T.I → (V → Fin k) → ℝ) (J : Finset T.I)
    (x : V → Fin k) : ℝ :=
  (∏ j ∈ J, wt E P a r j x) / ∏ c ∈ J.erase T.root, sepW E P a r c x

variable (T) in
/-- The edges inside the bags of `J`. -/
def inJ (E : Finset (V × V)) (J : Finset T.I) : Finset (V × V) :=
  E.filter fun e => ∃ j ∈ J, e.1 ∈ T.bag j ∧ e.2 ∈ T.bag j

theorem mem_inJ {J : Finset T.I} {e : V × V} :
    e ∈ inJ T E J ↔ e ∈ E ∧ ∃ j ∈ J, e.1 ∈ T.bag j ∧ e.2 ∈ T.bag j := Finset.mem_filter

theorem dep_wt (i : T.I) : Dep (T.bag i) (wt E P a r i) :=
  ((dep_expo a r i).map Real.exp).div (dep_const _ _)

theorem dep_sepW (c : T.I) : Dep (T.bag c ∩ T.bag (T.par c)) (sepW E P a r c) :=
  (dep_red c (T.par c)).div (dep_const _ _)

theorem dep_mu (J : Finset T.I) : Dep (J.biUnion T.bag) (mu E P a r J) := by
  refine (Dep.prod fun j hj => (dep_wt j).mono (Finset.subset_biUnion_of_mem _ hj)).div
    (Dep.prod fun c hc => (dep_sepW c).mono ?_)
  exact Finset.inter_subset_left.trans
    (Finset.subset_biUnion_of_mem T.bag (Finset.mem_of_mem_erase hc))

theorem dep_inJ (J : Finset T.I) (P' : V × V → Fin k → Fin k → ℝ) :
    Dep (J.biUnion T.bag) (edgeProd (inJ T E J) P') := by
  refine dep_edgeProd (fun e he => ?_) P'
  obtain ⟨-, j, hj, h1, h2⟩ := mem_inJ.mp he
  exact ⟨Finset.mem_biUnion.mpr ⟨j, hj, h1⟩, Finset.mem_biUnion.mpr ⟨j, hj, h2⟩⟩

/-! ### Adding a leaf -/

theorem mu_insert {J : Finset T.I} {l : T.I} (hl : l ∈ J) (hlr : l ≠ T.root) (x : V → Fin k) :
    mu E P a r J x = mu E P a r (J.erase l) x * (wt E P a r l x / sepW E P a r l x) := by
  have hl' : l ∈ J.erase T.root := Finset.mem_erase.mpr ⟨hlr, hl⟩
  rw [mu, mu, ← Finset.mul_prod_erase J _ hl, ← Finset.mul_prod_erase (J.erase T.root) _ hl',
    Finset.erase_right_comm]
  ring

/-- A leaf shares with the other bags only vertices of the parent bag. -/
theorem mem_par_of_leaf {J : Finset T.I} {l j : T.I} (hlr : l ≠ T.root)
    (hleaf : ∀ j ∈ J.erase l, ¬ T.Anc l j) (hj : j ∈ J.erase l) {v : V} (h1 : v ∈ T.bag l)
    (h2 : v ∈ T.bag j) : v ∈ T.bag (T.par l) :=
  TreeDec.mem_of_nxt (Or.inl ⟨hlr, rfl⟩) (Finset.ne_of_mem_erase hj)
    ((TreeDec.nxt_eq_par_iff hlr (Finset.ne_of_mem_erase hj)).mpr (hleaf j hj)) h2 h1

theorem edgeProd_inJ_insert {J : Finset T.I} {l : T.I} (hl : l ∈ J)
    (hlr : l ≠ T.root) (hleaf : ∀ j ∈ J.erase l, ¬ T.Anc l j) (hpar : T.par l ∈ J.erase l)
    (P' : V × V → Fin k → Fin k → ℝ) (x : V → Fin k) :
    edgeProd (inJ T E J) P' x = edgeProd (inJ T E (J.erase l)) P' x
      * edgeProd (outE E (T.bag l) (T.bag l ∩ T.bag (T.par l))) P' x := by
  have h1 : (inJ T E J).filter (fun e => ∃ j ∈ J.erase l, e.1 ∈ T.bag j ∧ e.2 ∈ T.bag j)
      = inJ T E (J.erase l) := by
    ext e
    simp only [Finset.mem_filter, mem_inJ]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · rintro ⟨he, j, hj, hj'⟩
      exact ⟨⟨he, j, Finset.mem_of_mem_erase hj, hj'⟩, j, hj, hj'⟩
  have h2 : (inJ T E J).filter (fun e => ¬ ∃ j ∈ J.erase l, e.1 ∈ T.bag j ∧ e.2 ∈ T.bag j)
      = outE E (T.bag l) (T.bag l ∩ T.bag (T.par l)) := by
    ext e
    simp only [Finset.mem_filter, mem_inJ, mem_outE]
    constructor
    · rintro ⟨⟨he, j, hj, hj'⟩, hn⟩
      have hjl : j = l := by
        by_contra hne
        exact hn ⟨j, Finset.mem_erase.mpr ⟨hne, hj⟩, hj'⟩
      subst hjl
      refine ⟨⟨he, hj'⟩, fun h => hn ⟨_, hpar, ?_⟩⟩
      exact ⟨(Finset.mem_inter.mp h.1).2, (Finset.mem_inter.mp h.2).2⟩
    · rintro ⟨⟨he, h1, h2⟩, hn⟩
      refine ⟨⟨he, l, hl, h1, h2⟩, ?_⟩
      rintro ⟨j, hj, h3, h4⟩
      exact hn ⟨Finset.mem_inter.mpr ⟨h1, mem_par_of_leaf hlr hleaf hj h1 h3⟩,
        Finset.mem_inter.mpr ⟨h2, mem_par_of_leaf hlr hleaf hj h2 h4⟩⟩
  rw [edgeProd, ← Finset.prod_filter_mul_prod_filter_not (inJ T E J)
    (fun e => ∃ j ∈ J.erase l, e.1 ∈ T.bag j ∧ e.2 ∈ T.bag j), h1, h2]
  rfl

/-- The factors outside the separator integrate to the reduced marginal. -/
theorem condE_outE_wt (i d : T.I) (x : V → Fin k) :
    condE (T.bag i ∩ T.bag d) (fun y =>
      edgeProd (outE E (T.bag i) (T.bag i ∩ T.bag d)) P y * wt E P a r i y) x
      = red E P a r i d x / Zb E P a r i := by
  have e : (fun y => edgeProd (outE E (T.bag i) (T.bag i ∩ T.bag d)) P y * wt E P a r i y)
      = fun y => (Zb E P a r i)⁻¹ * (edgeProd (outE E (T.bag i) (T.bag i ∩ T.bag d)) P y
        * Real.exp (expo a r i y)) := by
    funext y; rw [wt]; ring
  rw [e, condE_const_mul, red]; ring

namespace Sys

variable (h : Sys T E P b p a r)
include h

theorem wt_pos (i : T.I) (x : V → Fin k) : 0 < wt E P a r i x :=
  div_pos (Real.exp_pos _) (h.Zb_pos i)

theorem sepW_pos {c : T.I} (hc : c ≠ T.root) (x : V → Fin k) : 0 < sepW E P a r c x :=
  div_pos (h.red_pos (Or.inl ⟨hc, rfl⟩) x) (h.Zb_pos c)

theorem mu_pos (J : Finset T.I) (x : V → Fin k) : 0 < mu E P a r J x :=
  div_pos (Finset.prod_pos fun j _ => h.wt_pos j x)
    (Finset.prod_pos fun _ hc => h.sepW_pos (Finset.ne_of_mem_erase hc) x)

/-- **Transfer to the parent**, by calibration: a function `W` of the separator of `l` and its
parent, divided by the separator weight, has the same average against the bag of the parent as
against the matrices inside the separator alone. -/
theorem expect_parent {l : T.I} (hlr : l ≠ T.root) {W : (V → Fin k) → ℝ}
    (hW : Dep (T.bag l ∩ T.bag (T.par l)) W) :
    𝔼 x, wt E P a r (T.par l) x
        * edgeProd (outE E (T.bag (T.par l)) (T.bag l ∩ T.bag (T.par l))) P x
        * (W x / sepW E P a r l x) = 𝔼 x, W x := by
  have hc := h.calibration (i := T.par l) (d := l) (Or.inr ⟨hlr, rfl⟩)
  have h0 := condE_outE_wt (E := E) (P := P) (a := a) (r := r) (T.par l) l
  rw [Finset.inter_comm (T.bag (T.par l)) (T.bag l)] at h0
  have e : ∀ x, wt E P a r (T.par l) x
        * edgeProd (outE E (T.bag (T.par l)) (T.bag l ∩ T.bag (T.par l))) P x
        * (W x / sepW E P a r l x)
      = (W x / sepW E P a r l x)
        * (edgeProd (outE E (T.bag (T.par l)) (T.bag l ∩ T.bag (T.par l))) P x
          * wt E P a r (T.par l) x) := by
    intro x; ring
  simp only [e]
  rw [(hW.div (dep_sepW l)).expect_mul]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [h0, hc x]
  exact div_mul_cancel₀ _ (h.sepW_pos hlr x).ne'

/-- **The stripping identity (9)**, for every bag of a parent-closed set. -/
theorem strip (J : Finset T.I) (hJ : T.Closed J) : ∀ i ∈ J, ∀ P' : V × V → Fin k → Fin k → ℝ,
    (∀ e ∈ E, ¬ (e.1 ∈ T.bag i ∧ e.2 ∈ T.bag i) → P' e = P e) →
    ∀ g : (V → Fin k) → ℝ, Dep (T.bag i) g →
      𝔼 x, mu E P a r J x * edgeProd (inJ T E J) P' x * g x
        = 𝔼 x, wt E P a r i x * edgeProd (inE E (T.bag i)) P' x * g x := by
  induction J using Finset.strongInduction with
  | _ J ih =>
  intro i hi P' hP' g hg
  by_cases hroot : J = {T.root}
  · subst hroot
    obtain rfl := Finset.mem_singleton.mp hi
    have h1 : inJ T E {T.root} = inE E (T.bag T.root) := by
      ext e; simp [mem_inJ, mem_inE]
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [h1, mu, Finset.prod_singleton, Finset.erase_singleton, Finset.prod_empty, div_one]
  obtain ⟨l, hl, hlr, hJ', hleaf⟩ := hJ.exists_leaf hroot
  have ih' := ih _ (Finset.erase_ssubset hl) hJ'
  have hpar : T.par l ∈ J.erase l := by
    refine Finset.mem_erase.mpr ⟨fun h' => ?_, hJ.par_mem l hl⟩
    have := T.rank_lt l hlr
    rw [h'] at this; exact lt_irrefl _ this
  have hTl : (J.erase l).biUnion T.bag ∩ T.bag l = T.bag l ∩ T.bag (T.par l) := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨j, hj, h1⟩, h2⟩
      exact ⟨h2, mem_par_of_leaf hlr hleaf hj h2 h1⟩
    · exact fun h' => ⟨⟨_, hpar, h'.2⟩, h'.1⟩
  -- integrate over the vertices of the leaf outside the separator
  have hint : ∀ X Y : (V → Fin k) → ℝ, Dep ((J.erase l).biUnion T.bag) X → Dep (T.bag l) Y →
      𝔼 x, X x * Y x = 𝔼 x, X x * condE (T.bag l ∩ T.bag (T.par l)) Y x := by
    intro X Y hX hY
    rw [hX.expect_mul, hY.condE_eq_inter, hTl]
  have hXdep := (dep_mu (E := E) (P := P) (a := a) (r := r) (J.erase l)).mul
    (dep_inJ (E := E) (J.erase l) P')
  have hsdep : Dep (T.bag l) (sepW E P a r l) := (dep_sepW l).mono Finset.inter_subset_left
  have hspos := fun x => h.sepW_pos hlr x
  by_cases hil : i = l
  · -- the leaf itself
    subst hil
    set S := T.bag i ∩ T.bag (T.par i) with hS
    set W := condE S fun y => edgeProd (outE E (T.bag i) S) P' y * wt E P a r i y * g y with hW
    have e1 : ∀ x, mu E P a r J x * edgeProd (inJ T E J) P' x * g x
        = (mu E P a r (J.erase i) x * edgeProd (inJ T E (J.erase i)) P' x)
          * ((sepW E P a r i x)⁻¹
            * (edgeProd (outE E (T.bag i) S) P' x * wt E P a r i x * g x)) := by
      intro x
      rw [mu_insert hl hlr, edgeProd_inJ_insert hl hlr hleaf hpar]; ring
    simp only [e1]
    rw [hint _ _ hXdep ((hsdep.map fun t => t⁻¹).mul (((dep_outE E _ _ P').mul (dep_wt i)).mul hg))]
    have e2 : ∀ x, condE S (fun y => (sepW E P a r i y)⁻¹
        * (edgeProd (outE E (T.bag i) S) P' y * wt E P a r i y * g y)) x
        = W x / sepW E P a r i x := by
      intro x
      rw [((dep_sepW (E := E) (P := P) (a := a) (r := r) i).map fun t => t⁻¹).condE_mul, hW]
      ring
    simp only [e2]
    -- the matrices seen by the parent
    let P'' : V × V → Fin k → Fin k → ℝ := fun e =>
      if e.1 ∈ T.bag (T.par i) ∧ e.2 ∈ T.bag (T.par i) then P' e else P e
    have hP1 : ∀ e ∈ E, ¬ (e.1 ∈ T.bag (T.par i) ∧ e.2 ∈ T.bag (T.par i)) → P'' e = P e :=
      fun e _ he => ite_eq_right he
    have hP2 : ∀ e ∈ inJ T E (J.erase i), P' e = P'' e := by
      intro e he
      obtain ⟨heE, j, hj, h1, h2⟩ := mem_inJ.mp he
      by_cases hep : e.1 ∈ T.bag (T.par i) ∧ e.2 ∈ T.bag (T.par i)
      · exact (ite_eq_left hep).symm
      · rw [hP1 e heE hep]
        refine hP' e heE fun h' => hep ?_
        exact ⟨mem_par_of_leaf hlr hleaf hj h'.1 h1, mem_par_of_leaf hlr hleaf hj h'.2 h2⟩
    have hP3 : ∀ e ∈ inE E S, P'' e = P' e := by
      intro e he
      obtain ⟨-, h1, h2⟩ := mem_inE.mp he
      exact ite_eq_left ⟨(Finset.mem_inter.mp h1).2, (Finset.mem_inter.mp h2).2⟩
    have hP4 : ∀ e ∈ outE E (T.bag (T.par i)) S, P'' e = P e := by
      intro e he
      obtain ⟨⟨heE, h1, h2⟩, h3⟩ := mem_outE.mp he
      have : P'' e = P' e := ite_eq_left ⟨h1, h2⟩
      rw [this]
      refine hP' e heE fun h' => h3 ?_
      exact ⟨Finset.mem_inter.mpr ⟨h'.1, h1⟩, Finset.mem_inter.mpr ⟨h'.2, h2⟩⟩
    have hWdep : Dep S W := dep_condE _ _
    have e3 := ih' _ hpar P'' hP1 (fun x => W x / sepW E P a r i x)
      ((hWdep.div (dep_sepW i)).mono Finset.inter_subset_right)
    have e4 : ∀ x, mu E P a r (J.erase i) x * edgeProd (inJ T E (J.erase i)) P' x
        = mu E P a r (J.erase i) x * edgeProd (inJ T E (J.erase i)) P'' x := by
      intro x; rw [edgeProd_congr hP2]
    simp only [e4]
    rw [e3]
    have e5 : ∀ x, wt E P a r (T.par i) x * edgeProd (inE E (T.bag (T.par i))) P'' x
          * (W x / sepW E P a r i x)
        = wt E P a r (T.par i) x * edgeProd (outE E (T.bag (T.par i)) S) P x
          * ((edgeProd (inE E S) P' x * W x) / sepW E P a r i x) := by
      intro x
      rw [edgeProd_split (S := S) Finset.inter_subset_right, edgeProd_congr hP3,
        edgeProd_congr hP4]
      ring
    simp only [e5]
    rw [h.expect_parent hlr ((dep_inE E S P').mul hWdep), hW, ← (dep_inE E S P').expect_mul]
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [edgeProd_split (E := E) (B := T.bag i) (S := S) Finset.inter_subset_left]; ring
  · -- another bag: the factor of the leaf integrates to one
    have hiJ : i ∈ J.erase l := Finset.mem_erase.mpr ⟨hil, hi⟩
    set S := T.bag l ∩ T.bag (T.par l) with hS
    have e1 : ∀ x, mu E P a r J x * edgeProd (inJ T E J) P' x * g x
        = (mu E P a r (J.erase l) x * edgeProd (inJ T E (J.erase l)) P' x * g x)
          * ((sepW E P a r l x)⁻¹
            * (edgeProd (outE E (T.bag l) S) P x * wt E P a r l x)) := by
      intro x
      have hP5 : ∀ e ∈ outE E (T.bag l) S, P' e = P e := by
        intro e he
        obtain ⟨⟨heE, h1, h2⟩, h3⟩ := mem_outE.mp he
        refine hP' e heE fun h' => h3 ?_
        exact ⟨Finset.mem_inter.mpr ⟨h1, mem_par_of_leaf hlr hleaf hiJ h1 h'.1⟩,
          Finset.mem_inter.mpr ⟨h2, mem_par_of_leaf hlr hleaf hiJ h2 h'.2⟩⟩
      rw [mu_insert hl hlr, edgeProd_inJ_insert hl hlr hleaf hpar, edgeProd_congr hP5]; ring
    simp only [e1]
    rw [hint _ _ (hXdep.mul (hg.mono (Finset.subset_biUnion_of_mem T.bag hiJ)))
      ((hsdep.map fun t => t⁻¹).mul ((dep_outE E _ _ P).mul (dep_wt l)))]
    have e2 : ∀ x, condE S (fun y => (sepW E P a r l y)⁻¹
        * (edgeProd (outE E (T.bag l) S) P y * wt E P a r l y)) x = 1 := by
      intro x
      rw [((dep_sepW (E := E) (P := P) (a := a) (r := r) l).map fun t => t⁻¹).condE_mul,
        condE_outE_wt l (T.par l)]
      exact inv_mul_cancel₀ (hspos x).ne'
    simp only [e2, mul_one]
    exact ih' i hiJ P' hP' g hg

end Sys

end Outerplanar.Wecc.Dichotomy
