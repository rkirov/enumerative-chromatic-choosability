/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Proj
import Outerplanar.Wecc.Dichotomy.Tree

/-!
# Messages on a tree decomposition and the update of the balanced system

The state of the iteration of §3.2 consists of a unary field `a i v` for every bag `i` and vertex
`v`, and a raw function `r i d` for every bag `i` and direction `d`. The incoming messages at a bag
`i` are a **single sum over the other bags** `w`, each contributing the projection onto
`bag w ∩ bag i` of its raw function in the direction of `i`:

  `msg s r i = ∑ w ∈ s, pstar (bag w ∩ bag i) (r w (nxt w i))`.

The outgoing messages of the note do not occur here; that these sums obey the recursion of the note
is proved in `Calibrate.lean`. At most `b² p` bags share two vertices with `i` (`card_share_le`),
and the others contribute zero, so `abs_msg_le` bounds the sum by `2 b³ p` times the size of `r`,
for every set `s` of sources.

The two updates are values of one operator, `lg S F P H = log E[Q exp (H - E[H | S]) | S]`,
to which the small-bag estimate applies (`abs_lg_le`, `abs_lg_sub_le`).

## Provenance

`Outerplanar/Wecc/MinorDichotomy.md`, §3.2, refereed in
`ai_research_notes/REFEREE_MINOR_DICHOTOMY.md`. The conditional mean is removed from the exponent
of the unary update too; it vanishes at the fixed point. Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k]

/-! ### Edges inside a set of vertices -/

/-- The edges with both ends in `S`. -/
def inE (E : Finset (V × V)) (S : Finset V) : Finset (V × V) :=
  E.filter fun e => e.1 ∈ S ∧ e.2 ∈ S

/-- The edges with both ends in `B` but not both in `S`. -/
def outE (E : Finset (V × V)) (B S : Finset V) : Finset (V × V) :=
  (inE E B).filter fun e => ¬ (e.1 ∈ S ∧ e.2 ∈ S)

variable {E : Finset (V × V)} {B S : Finset V} {P : V × V → Fin k → Fin k → ℝ}

theorem mem_inE {e : V × V} : e ∈ inE E S ↔ e ∈ E ∧ e.1 ∈ S ∧ e.2 ∈ S := Finset.mem_filter

theorem mem_outE {e : V × V} :
    e ∈ outE E B S ↔ (e ∈ E ∧ e.1 ∈ B ∧ e.2 ∈ B) ∧ ¬ (e.1 ∈ S ∧ e.2 ∈ S) := by
  rw [outE, Finset.mem_filter, mem_inE]

theorem card_inE_le {b : ℕ} (hB : B.card ≤ b) : (inE E B).card ≤ b ^ 2 := by
  have h : inE E B ⊆ B ×ˢ B := fun e he => Finset.mem_product.mpr (mem_inE.mp he).2
  refine (Finset.card_le_card h).trans ?_
  rw [Finset.card_product, sq]
  exact Nat.mul_le_mul hB hB

theorem card_outE_le {b : ℕ} (hB : B.card ≤ b) : (outE E B S).card ≤ b ^ 2 :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans (card_inE_le hB)

theorem dep_inE (E : Finset (V × V)) (S : Finset V) (P : V × V → Fin k → Fin k → ℝ) :
    Dep S (edgeProd (inE E S) P) := dep_edgeProd (fun _ he => (mem_inE.mp he).2) P

theorem dep_outE (E : Finset (V × V)) (B S : Finset V) (P : V × V → Fin k → Fin k → ℝ) :
    Dep B (edgeProd (outE E B S) P) := dep_edgeProd (fun _ he => (mem_outE.mp he).1.2) P

/-- The edges inside `B` split into those inside `S ⊆ B` and the others. -/
theorem edgeProd_split (hS : S ⊆ B) (P : V × V → Fin k → Fin k → ℝ) (x : V → Fin k) :
    edgeProd (inE E B) P x = edgeProd (inE E S) P x * edgeProd (outE E B S) P x := by
  have h : (inE E B).filter (fun e => e.1 ∈ S ∧ e.2 ∈ S) = inE E S := by
    ext e
    simp only [Finset.mem_filter, mem_inE]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hS h.2.1, hS h.2.2⟩, h.2⟩⟩
  rw [edgeProd, ← Finset.prod_filter_mul_prod_filter_not (inE E B)
    (fun e => e.1 ∈ S ∧ e.2 ∈ S), h]
  rfl

/-- No edge lies inside a set with at most one element. -/
theorem outE_eq_inE (hne : ∀ e ∈ E, e.1 ≠ e.2) (hS : S.card ≤ 1) : outE E B S = inE E B := by
  refine Finset.filter_true_of_mem fun e he h => ?_
  exact hne e (mem_inE.mp he).1 (Finset.card_le_one.mp hS _ h.1 _ h.2)

/-! ### The operator of the updates -/

/-- The logarithm of the conditional average of the product of the matrices on `F` and the
exponential of `H`, centred given `S`. -/
noncomputable def lg (S : Finset V) (F : Finset (V × V)) (P : V × V → Fin k → Fin k → ℝ)
    (H : (V → Fin k) → ℝ) (x : V → Fin k) : ℝ :=
  Real.log (condE S (fun y => edgeProd F P y * Real.exp (H y - condE S H y)) x)

variable {F : Finset (V × V)} {m : ℕ} {A : ℝ} {H H' : (V → Fin k) → ℝ}

theorem smallWeight_sub (hH : ∀ x, |H x| ≤ A / k / 2) (S : Finset V) :
    SmallWeight S A fun y => H y - condE S H y := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rw [condE_sub, condE_condE, Finset.inter_self, sub_self]
  · have h1 := hH x
    have h2 := abs_condE_le_of_bound hH S x
    have h3 := abs_sub (H x) (condE S H x)
    linarith

theorem abs_lg_le (h : SmallBag S F P m A) (hH : ∀ x, |H x| ≤ A / k / 2) (x : V → Fin k) :
    |lg S F P H x| ≤ 8 * (6 * m + 1) / k :=
  h.abs_log_condE_le (smallWeight_sub hH S) x

theorem abs_lg_sub_le (h : SmallBag S F P m A) (hH : ∀ x, |H x| ≤ A / k / 2)
    (hH' : ∀ x, |H' x| ≤ A / k / 2) {η : ℝ} (hη : ∀ x, |H x - H' x| ≤ η) (x : V → Fin k) :
    |lg S F P H x - lg S F P H' x| ≤ 4 * (6 * m + A) / k * (2 * η) := by
  refine h.abs_log_condE_sub_le (smallWeight_sub hH S) (smallWeight_sub hH' S) (fun y => ?_) x
  have h1 := hη y
  have h2 := abs_condE_le_of_bound hη S y
  rw [condE_sub] at h2
  have e : (H y - condE S H y) - (H' y - condE S H' y)
      = (H y - H' y) - (condE S H y - condE S H' y) := by ring
  rw [e]
  have h3 := abs_sub (H y - H' y) (condE S H y - condE S H' y)
  linarith

/-- The conditional average before centring the exponent. -/
theorem condE_exp_eq (h : SmallBag S F P m A) (hH : ∀ x, |H x| ≤ A / k / 2) (x : V → Fin k) :
    condE S (fun y => edgeProd F P y * Real.exp (H y)) x
      = Real.exp (condE S H x + lg S F P H x) := by
  have h1 : (fun y => edgeProd F P y * Real.exp (H y))
      = fun y => Real.exp (condE S H y)
        * (edgeProd F P y * Real.exp (H y - condE S H y)) := by
    funext y
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have h2 := h.half_le_condE (smallWeight_sub hH S) x
  rw [h1, ((dep_condE S H).map Real.exp).condE_mul, Real.exp_add, lg, Real.exp_log (by linarith)]

theorem dep_lg (S : Finset V) (F : Finset (V × V)) (P : V × V → Fin k → Fin k → ℝ)
    (H : (V → Fin k) → ℝ) : Dep S (lg S F P H) :=
  (dep_condE S _).map Real.log

/-! ### Fields and incoming messages -/

variable {G : SimpleGraph V} {T : TreeDec G}

/-- The sum of the unary functions over a set of vertices. -/
noncomputable def ufld (s : Finset V) (a : V → Fin k → ℝ) (x : V → Fin k) : ℝ :=
  ∑ v ∈ s, a v (x v)

theorem dep_ufld (s : Finset V) (a : V → Fin k → ℝ) : Dep s (ufld s a) :=
  Dep.sum fun v hv => dep_coord hv (a v)

theorem abs_ufld_le {s : Finset V} {b : ℕ} (hs : s.card ≤ b) {a : V → Fin k → ℝ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (ha : ∀ v i, |a v i| ≤ ρ) (x : V → Fin k) : |ufld s a x| ≤ b * ρ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ ρ fun v _ => ha v _).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hρ

variable (T) in
/-- The incoming messages at the bag `i` from the sources in `s`, as a single sum. -/
noncomputable def msg (s : Finset T.I) (r : T.I → T.I → (V → Fin k) → ℝ) (i : T.I)
    (x : V → Fin k) : ℝ :=
  ∑ w ∈ s, pstar (T.bag w ∩ T.bag i) (r w (T.nxt w i)) x

theorem dep_msg (s : Finset T.I) (r : T.I → T.I → (V → Fin k) → ℝ) (i : T.I) :
    Dep (T.bag i) (msg T s r i) :=
  Dep.sum fun _ _ => (dep_pstar _ _).mono Finset.inter_subset_right

/-- **The count of contributing sources**: at most `b² p` bags share two vertices with `i`. -/
theorem card_share_le {b p : ℕ} (hT : T.Bounded b p) (i : T.I) :
    (univ.filter fun w => 1 < (T.bag w ∩ T.bag i).card).card ≤ b ^ 2 * p := by
  have h : (univ.filter fun w => 1 < (T.bag w ∩ T.bag i).card)
      ⊆ (T.bag i).offDiag.biUnion fun q =>
        univ.filter fun w => q.1 ∈ T.bag w ∧ q.2 ∈ T.bag w := by
    intro w hw
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (Finset.mem_filter.mp hw).2
    rw [Finset.mem_inter] at hu hv
    exact Finset.mem_biUnion.mpr ⟨(u, v), Finset.mem_offDiag.mpr ⟨hu.2, hv.2, huv⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.1, hv.1⟩⟩
  refine (Finset.card_le_card h).trans ((Finset.card_biUnion_le_card_mul _ _ p ?_).trans ?_)
  · intro q hq
    exact hT.pair _ _ (Finset.mem_offDiag.mp hq).2.2
  · refine Nat.mul_le_mul_right p ?_
    rw [Finset.offDiag_card, sq]
    exact (Nat.sub_le _ _).trans (Nat.mul_le_mul (hT.card_bag i) (hT.card_bag i))

/-- The sum of the incoming messages is bounded independently of the tree. -/
theorem abs_msg_le {b p : ℕ} (hT : T.Bounded b p) {r : T.I → T.I → (V → Fin k) → ℝ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hr : ∀ w d x, |r w d x| ≤ ρ) (s : Finset T.I) (i : T.I) (x : V → Fin k) :
    |msg T s r i x| ≤ 2 * b ^ 3 * p * ρ := by
  have h0 : ∀ w, |pstar (T.bag w ∩ T.bag i) (r w (T.nxt w i)) x|
      ≤ if 1 < (T.bag w ∩ T.bag i).card then 2 * b * ρ else 0 := by
    intro w
    split_ifs with h
    · exact abs_pstar_le ((Finset.card_le_card Finset.inter_subset_right).trans (hT.card_bag i))
        (hr w _) x
    · rw [pstar_eq_zero (not_lt.mp h), abs_zero]
  calc |msg T s r i x| ≤ ∑ w ∈ s, |pstar (T.bag w ∩ T.bag i) (r w (T.nxt w i)) x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ w, |pstar (T.bag w ∩ T.bag i) (r w (T.nxt w i)) x| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _
    _ ≤ ∑ w, if 1 < (T.bag w ∩ T.bag i).card then 2 * b * ρ else 0 :=
        Finset.sum_le_sum fun w _ => h0 w
    _ = ((univ.filter fun w => 1 < (T.bag w ∩ T.bag i).card).card : ℝ) * (2 * b * ρ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((b ^ 2 * p : ℕ) : ℝ) * (2 * b * ρ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_share_le hT i) (by positivity)
    _ = 2 * b ^ 3 * p * ρ := by push_cast; ring

theorem msg_sub (s : Finset T.I) (r r' : T.I → T.I → (V → Fin k) → ℝ) (i : T.I)
    (x : V → Fin k) :
    msg T s r i x - msg T s r' i x = msg T s (fun w d y => r w d y - r' w d y) i x := by
  simp only [msg, pstar_sub, Finset.sum_sub_distrib]

theorem ufld_sub (s : Finset V) (a a' : V → Fin k → ℝ) (x : V → Fin k) :
    ufld s a x - ufld s a' x = ufld s (fun v i => a v i - a' v i) x := by
  simp only [ufld, Finset.sum_sub_distrib]

end Outerplanar.Wecc.Dichotomy
