/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.CliqueLemma
import Outerplanar.Statements

/-!
# Graphs built by pendant vertices, ears on edges and hanging cliques

`EarCliqueBuilt G m₀ S` extends `EarBuilt G m₀ S` by one more step: a *hanging clique*, that
is, `r` new vertices `x 0, …, x (r - 1)`, pairwise adjacent, each adjacent to exactly one old
vertex, the same vertex `w` for all of them. The new vertices and `w` form a complete block
`K_{r+1}`; the case `r = 1` is a pendant vertex.

In the weighted induction (`ZG_ge_clique`, extending `ZG_ge` of `Outerplanar/Graph.lean`) a
hanging clique is absorbed into the weight of `w` (`step_clique`), exactly as a pendant vertex
is. The bound needed is the rooted clique lemma (`cliqueWeight_ge`, `Outerplanar/CliqueLemma.lean`):
its constant `(k - 1)_r` is the factor by which the clique multiplies the constant-list count
(`IsHangingClique.ZG_const`).

* `ecc_of_earCliqueBuilt` — given closure under faces, such graphs are `k`-ECC;
* `ecc_of_earCliqueBuilt_of_four_le` — such graphs (with `m₀ = 1`) are `k`-ECC for `k ≥ 4`.

## Provenance

Paper proof: `ai_research_notes/K23_MINOR_FREE_EXPLORE_2026-11-29.md`, section "Proof of (L)",
paragraph "Consequence" (2026-11 AI research collaboration on this repository). The ear steps
are those of `Outerplanar/Graph.lean`.

Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The induced subgraph on `S` is built by pendant vertices, by ears of at least `m₀` vertices
on edges, and by hanging cliques. -/
inductive EarCliqueBuilt (m₀ : ℕ) : Finset V → Prop
  | empty : EarCliqueBuilt m₀ ∅
  | pendant (S : Finset V) (x : V) (hx : x ∉ S) (hS : EarCliqueBuilt m₀ S)
      (hdeg : (S.filter (G.Adj x)).card ≤ 1) : EarCliqueBuilt m₀ (insert x S)
  | ear (S : Finset V) (m : ℕ) (hm : 1 ≤ m) (hm₀ : m₀ ≤ m) (u v : V) (hu : u ∈ S) (hv : v ∈ S)
      (huv : G.Adj u v) (x : Fin m → V) (hinj : Function.Injective x) (hxS : ∀ j, x j ∉ S)
      (hS : EarCliqueBuilt m₀ S)
      (hold : ∀ j, ∀ y ∈ S, G.Adj (x j) y ↔ (j.val = 0 ∧ y = u) ∨ (j.val + 1 = m ∧ y = v))
      (hnew : ∀ j j', G.Adj (x j) (x j') ↔ j.val + 1 = j'.val ∨ j'.val + 1 = j.val) :
      EarCliqueBuilt m₀ (S ∪ univ.image x)
  | clique (S : Finset V) (w : V) (hw : w ∈ S) (r : ℕ) (x : Fin r → V)
      (hinj : Function.Injective x) (hxS : ∀ j, x j ∉ S) (hS : EarCliqueBuilt m₀ S)
      (hold : ∀ j, ∀ y ∈ S, G.Adj (x j) y ↔ y = w)
      (hnew : ∀ j j', G.Adj (x j) (x j') ↔ j ≠ j') :
      EarCliqueBuilt m₀ (S ∪ univ.image x)

theorem EarBuilt.toEarCliqueBuilt {m₀ : ℕ} {S : Finset V} (h : EarBuilt G m₀ S) :
    EarCliqueBuilt G m₀ S := by
  induction h with
  | empty => exact .empty
  | pendant S x hx _ hdeg ih => exact .pendant S x hx ih hdeg
  | ear S m hm hm₀ u v hu hv huv x hinj hxS _ hold hnew ih =>
    exact .ear S m hm hm₀ u v hu hv huv x hinj hxS ih hold hnew

/-! ### Bookkeeping for a hanging clique -/

section Clique

/-- The data of a hanging clique `x 0, …, x (r - 1)` at the vertex `w` of `S`. -/
structure IsHangingClique (S : Finset V) (w : V) {r : ℕ} (x : Fin r → V) : Prop where
  hw : w ∈ S
  hinj : Function.Injective x
  hxS : ∀ j, x j ∉ S
  hold : ∀ j, ∀ y ∈ S, G.Adj (x j) y ↔ y = w
  hnew : ∀ j j', G.Adj (x j) (x j') ↔ j ≠ j'

variable {G} {S : Finset V} {w : V} {r : ℕ} {x : Fin r → V}

theorem IsHangingClique.mem_x (j : Fin r) : x j ∈ S ∪ univ.image x :=
  mem_union_right _ (mem_image_of_mem _ (mem_univ j))

theorem IsHangingClique.disjoint (h : IsHangingClique G S w x) : Disjoint S (univ.image x) := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  obtain ⟨j, _, rfl⟩ := mem_image.mp hz'
  exact h.hxS j hz

theorem IsHangingClique.adjPairs_eq (h : IsHangingClique G S w x) :
    adjPairs G (S ∪ univ.image x) = adjPairs G S ∪
      (univ.image (fun j => (w, x j)) ∪ (univ.image (fun j => (x j, w)) ∪
        (univ.filter (fun q : Fin r × Fin r => q.1 ≠ q.2)).image (fun q => (x q.1, x q.2)))) := by
  ext ⟨a, b⟩
  constructor
  · intro hp
    obtain ⟨ha, hb, hab⟩ := (mem_adjPairs G).mp hp
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact mem_union_left _ ((mem_adjPairs G).mpr ⟨ha, hb, hab⟩)
    · obtain ⟨j', _, rfl⟩ := mem_image.mp hb
      obtain rfl := (h.hold j' a ha).mp hab.symm
      exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨j', mem_univ _, rfl⟩))
    · obtain ⟨j, _, rfl⟩ := mem_image.mp ha
      obtain rfl := (h.hold j b hb).mp hab
      exact mem_union_right _ (mem_union_right _
        (mem_union_left _ (mem_image.mpr ⟨j, mem_univ _, rfl⟩)))
    · obtain ⟨j, _, rfl⟩ := mem_image.mp ha
      obtain ⟨j', _, rfl⟩ := mem_image.mp hb
      exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_image.mpr
        ⟨(j, j'), mem_filter.mpr ⟨mem_univ _, (h.hnew j j').mp hab⟩, rfl⟩)))
  · intro hp
    rw [mem_adjPairs]
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨ha, hb, hab⟩ := (mem_adjPairs G).mp hp
      exact ⟨mem_union_left _ ha, mem_union_left _ hb, hab⟩
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨j, _, e⟩ := mem_image.mp hp
      rw [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨mem_union_left _ h.hw, IsHangingClique.mem_x j,
        ((h.hold j w h.hw).mpr rfl).symm⟩
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨j, _, e⟩ := mem_image.mp hp
      rw [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨IsHangingClique.mem_x j, mem_union_left _ h.hw, (h.hold j w h.hw).mpr rfl⟩
    · obtain ⟨q, hq, e⟩ := mem_image.mp hp
      rw [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨IsHangingClique.mem_x q.1, IsHangingClique.mem_x q.2,
        (h.hnew q.1 q.2).mpr (mem_filter.mp hq).2⟩

theorem IsHangingClique.prod_adjPairs (h : IsHangingClique G S w x) (g : V × V → ℝ) :
    ∏ p ∈ adjPairs G (S ∪ univ.image x), g p = (∏ p ∈ adjPairs G S, g p) *
      ((∏ j, g (w, x j) * g (x j, w)) * ∏ j, ∏ j', if j ≠ j' then g (x j, x j') else 1) := by
  have hwx : ∀ j, w ≠ x j := fun j e => h.hxS j (e ▸ h.hw)
  have hd1 : Disjoint (adjPairs G S)
      (univ.image (fun j => (w, x j)) ∪ (univ.image (fun j => (x j, w)) ∪
        (univ.filter (fun q : Fin r × Fin r => q.1 ≠ q.2)).image (fun q => (x q.1, x q.2)))) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨hp1, hp2, -⟩ := (mem_adjPairs G).mp hp
    rcases mem_union.mp hp' with hp' | hp'
    · obtain ⟨j, _, rfl⟩ := mem_image.mp hp'
      exact h.hxS j hp2
    rcases mem_union.mp hp' with hp' | hp'
    · obtain ⟨j, _, rfl⟩ := mem_image.mp hp'
      exact h.hxS j hp1
    · obtain ⟨q, _, rfl⟩ := mem_image.mp hp'
      exact h.hxS q.1 hp1
  have hd2 : Disjoint (univ.image (fun j => (w, x j))) (univ.image (fun j => (x j, w)) ∪
      (univ.filter (fun q : Fin r × Fin r => q.1 ≠ q.2)).image (fun q => (x q.1, x q.2))) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨j, _, rfl⟩ := mem_image.mp hp
    rcases mem_union.mp hp' with hp' | hp'
    · obtain ⟨j', _, e⟩ := mem_image.mp hp'
      exact hwx j' (Prod.mk.injEq _ _ _ _ ▸ e).1.symm
    · obtain ⟨q, _, e⟩ := mem_image.mp hp'
      exact hwx q.1 (Prod.mk.injEq _ _ _ _ ▸ e).1.symm
  have hd3 : Disjoint (univ.image (fun j => (x j, w)))
      ((univ.filter (fun q : Fin r × Fin r => q.1 ≠ q.2)).image (fun q => (x q.1, x q.2))) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨j, _, rfl⟩ := mem_image.mp hp
    obtain ⟨q, _, e⟩ := mem_image.mp hp'
    exact hwx q.2 (Prod.mk.injEq _ _ _ _ ▸ e).2.symm
  rw [h.adjPairs_eq, Finset.prod_union hd1, Finset.prod_union hd2, Finset.prod_union hd3,
    Finset.prod_image fun a _ b _ hab => h.hinj (Prod.mk.injEq _ _ _ _ ▸ hab).2,
    Finset.prod_image fun a _ b _ hab => h.hinj (Prod.mk.injEq _ _ _ _ ▸ hab).1,
    Finset.prod_image fun a _ b _ hab => Prod.ext (h.hinj (Prod.mk.injEq _ _ _ _ ▸ hab).1)
      (h.hinj (Prod.mk.injEq _ _ _ _ ▸ hab).2),
    Finset.prod_filter, Fintype.prod_prod_type, Finset.prod_mul_distrib]
  ring

variable (G) in
theorem IsHangingClique.term_extend (h : IsHangingClique G S w x) (ω : V → ℕ → ℝ)
    (Ω : V → V → ℕ → ℕ → ℝ) (f : V → ℕ) (g : Fin r → ℕ) :
    term G (S ∪ univ.image x) ω Ω (Function.extend x g f) = term G S ω Ω f *
      ((∏ j, ω (x j) (g j)) * ((∏ j, Ω w (x j) (f w) (g j) * Ω (x j) w (g j) (f w))
        * ∏ j, ∏ j', if j ≠ j' then Ω (x j) (x j') (g j) (g j') else 1)) := by
  have hFS : ∀ z ∈ S, Function.extend x g f z = f z := by
    intro z hz
    refine Function.extend_apply' _ _ _ ?_
    rintro ⟨j, rfl⟩
    exact h.hxS j hz
  have hFx : ∀ j, Function.extend x g f (x j) = g j := fun j => h.hinj.extend_apply _ _ _
  unfold term
  rw [Finset.prod_union h.disjoint, Finset.prod_image fun a _ b _ hab => h.hinj hab,
    h.prod_adjPairs (fun p => Ω p.1 p.2 (Function.extend x g f p.1) (Function.extend x g f p.2))]
  have e1 : ∏ z ∈ S, ω z (Function.extend x g f z) = ∏ z ∈ S, ω z (f z) :=
    Finset.prod_congr rfl fun z hz => by rw [hFS z hz]
  have e3 : ∏ p ∈ adjPairs G S, Ω p.1 p.2 (Function.extend x g f p.1) (Function.extend x g f p.2)
      = ∏ p ∈ adjPairs G S, Ω p.1 p.2 (f p.1) (f p.2) :=
    Finset.prod_congr rfl fun p hp => by
      rw [mem_adjPairs] at hp
      rw [hFS _ hp.1, hFS _ hp.2.1]
  rw [e1, e3]
  simp only [hFx, hFS w h.hw]
  ring

variable (G) in
/-- **Adding a hanging clique.** The clique acts on its root as the vertex weight
`cliqueWeight`. -/
theorem IsHangingClique.ZG_eq (h : IsHangingClique G S w x) (L : V → Finset ℕ)
    (ω : V → ℕ → ℝ) (Ω : V → V → ℕ → ℕ → ℝ) :
    ZG G (S ∪ univ.image x) L ω Ω = ∑ f ∈ assignments S L, term G S ω Ω f *
      cliqueWeight (fun j => L (x j)) (fun j => ω (x j))
        (fun j c d => Ω w (x j) c d * Ω (x j) w d c) (fun j j' => Ω (x j) (x j')) (f w) := by
  rw [ZG_eq_sum_term, sum_assignments_union h.hinj h.hxS]
  refine Finset.sum_congr rfl fun f _ => ?_
  unfold cliqueWeight
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ => h.term_extend G ω Ω f g

variable (G) in
/-- A hanging clique of `r` vertices multiplies the constant-list count by `(k - 1)_r`. -/
theorem IsHangingClique.ZG_const (h : IsHangingClique G S w x) (k : ℕ) :
    ZG G (S ∪ univ.image x) (fun _ => range k) (fun _ _ => 1) neProfile
      = ZG G S (fun _ => range k) (fun _ _ => 1) neProfile * ((k - 1).descFactorial r : ℝ) := by
  rw [h.ZG_eq G, ZG_eq_sum_term, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f hf => ?_
  congr 1
  exact cliqueWeight_const ((mem_assignments.mp hf).1 w h.hw)

end Clique

/-! ### The induction -/

variable {G} in
theorem ZG_nonneg {S : Finset V} {L : V → Finset ℕ} {ω : V → ℕ → ℝ}
    {Ω : V → V → ℕ → ℕ → ℝ} (hω : ∀ z ∈ S, ∀ c ∈ L z, 0 < ω z c)
    (hΩ : ∀ x y c d, 0 ≤ Ω x y c d) : 0 ≤ ZG G S L ω Ω := by
  unfold ZG
  refine Finset.sum_nonneg fun f hf => mul_nonneg (Finset.prod_nonneg fun z hz => ?_)
    (Finset.prod_nonneg fun p _ => hΩ _ _ _ _)
  exact (hω z hz _ ((mem_assignments.mp hf).1 z hz)).le

variable {G} in
/-- **The clique step**: a hanging clique is absorbed into the weight of its root. -/
theorem step_clique {k r : ℕ} (hk : 3 ≤ k) {S : Finset V} {w : V} {x : Fin r → V}
    (hc : IsHangingClique G S w x) (L : V → Finset ℕ) (ω : V → ℕ → ℝ)
    (Ω : V → V → ℕ → ℕ → ℝ) (A : V → V → ℝ)
    (hcard : ∀ z ∈ S ∪ univ.image x, (L z).card = k)
    (hω : ∀ z ∈ S ∪ univ.image x, ∀ c ∈ L z, 0 < ω z c)
    (hΩ : ∀ x y c d, 0 ≤ Ω x y c d) (hA : ∀ x y, 0 < A x y)
    (hpot : ∀ a ∈ S ∪ univ.image x, ∀ b ∈ S ∪ univ.image x, G.Adj a b →
      HasPot (L a) (L b) (Ω a b) (A a b))
    (ih : ∀ ω' : V → ℕ → ℝ, (∀ z ∈ S, ∀ c ∈ L z, 0 < ω' z c) →
      ZG G S (fun _ => range k) (fun _ _ => 1) neProfile
          * (∏ z ∈ S, gmean (L z) (ω' z)) * ∏ p ∈ adjPairs G S, A p.1 p.2 ≤ ZG G S L ω' Ω) :
    ZG G (S ∪ univ.image x) (fun _ => range k) (fun _ _ => 1) neProfile
        * (∏ z ∈ S ∪ univ.image x, gmean (L z) (ω z))
        * ∏ p ∈ adjPairs G (S ∪ univ.image x), A p.1 p.2
      ≤ ZG G (S ∪ univ.image x) L ω Ω := by
  have hwm : w ∈ S ∪ univ.image x := mem_union_left _ hc.hw
  have hxm : ∀ j, x j ∈ S ∪ univ.image x := IsHangingClique.mem_x
  rw [hc.ZG_const G k]
  by_cases hr : r + 1 ≤ k
  swap
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, mul_zero, zero_mul,
      zero_mul]
    exact ZG_nonneg hω hΩ
  have hP : ∀ j, HasPot (L w) (L (x j)) (fun c d => Ω w (x j) c d * Ω (x j) w d c)
      (A w (x j) * A (x j) w) := fun j =>
    HasPot.mul (hA _ _).le (hA _ _).le
      (hpot w hwm (x j) (hxm j) ((hc.hold j w hc.hw).mpr rfl).symm)
      (hpot (x j) (hxm j) w hwm ((hc.hold j w hc.hw).mpr rfl)).swap
  have hQ : ∀ j j', j ≠ j' → HasPot (L (x j)) (L (x j')) (Ω (x j) (x j')) (A (x j) (x j')) :=
    fun j j' hjj => hpot _ (hxm j) _ (hxm j') ((hc.hnew j j').mpr hjj)
  obtain ⟨hFpos, hFge⟩ := cliqueWeight_ge (k := k) (by omega) hr (hcard w hwm)
    (fun j => hcard _ (hxm j)) (fun j => hω _ (hxm j))
    (fun j c d => mul_nonneg (hΩ _ _ _ _) (hΩ _ _ _ _)) (fun j j' c d => hΩ _ _ _ _)
    (fun j => mul_pos (hA _ _) (hA _ _)) (fun j j' => hA _ _) hP hQ
  set F := cliqueWeight (fun j => L (x j)) (fun j => ω (x j))
    (fun j c d => Ω w (x j) c d * Ω (x j) w d c) (fun j j' => Ω (x j) (x j')) with hF
  have ih' := ih (fun z => if z = w then fun d => ω w d * F d else ω z) (by
    intro z hz c hc'
    by_cases hzw : z = w
    · subst hzw
      simp only [ite_true]
      exact mul_pos (hω z hwm c hc') (hFpos c hc')
    · simp only [hzw, ite_false]
      exact hω z (mem_union_left _ hz) c hc')
  have hZ : ZG G (S ∪ univ.image x) L ω Ω
      = ZG G S L (fun z => if z = w then fun d => ω w d * F d else ω z) Ω := by
    rw [hc.ZG_eq G, ZG_update_vertex G hc.hw L ω Ω F]
  have hgm : ∏ z ∈ S, gmean (L z) ((fun z => if z = w then fun d => ω w d * F d else ω z) z)
      = (∏ z ∈ S, gmean (L z) (ω z)) * gmean (L w) F := by
    rw [← prod_mul_at S hc.hw (fun z => gmean (L z) (ω z))]
    refine Finset.prod_congr rfl fun z _ => ?_
    by_cases hzw : z = w
    · subst hzw
      simp only [ite_true]
      exact gmean_mul (hω z hwm) hFpos
    · simp only [hzw, ite_false]
  rw [hgm] at ih'
  rw [hZ, Finset.prod_union hc.disjoint, Finset.prod_image fun a _ b _ hab => hc.hinj hab,
    hc.prod_adjPairs (fun p => A p.1 p.2)]
  dsimp only
  have h0 : 0 ≤ ZG G S (fun _ => range k) (fun _ _ => 1) neProfile
      * (∏ z ∈ S, gmean (L z) (ω z)) * ∏ p ∈ adjPairs G S, A p.1 p.2 :=
    mul_nonneg (mul_nonneg (ZG_const_nonneg G k S)
      (Finset.prod_nonneg fun z _ => (gmean_pos _ _).le))
      (Finset.prod_nonneg fun p _ => (hA _ _).le)
  refine le_trans ?_ ih'
  calc ZG G S (fun _ => range k) (fun _ _ => 1) neProfile * ((k - 1).descFactorial r : ℝ)
        * ((∏ z ∈ S, gmean (L z) (ω z)) * ∏ j, gmean (L (x j)) (ω (x j)))
        * ((∏ p ∈ adjPairs G S, A p.1 p.2) * ((∏ j, A w (x j) * A (x j) w)
          * ∏ j, ∏ j', if j ≠ j' then A (x j) (x j') else 1))
      = (ZG G S (fun _ => range k) (fun _ _ => 1) neProfile
          * (∏ z ∈ S, gmean (L z) (ω z)) * ∏ p ∈ adjPairs G S, A p.1 p.2)
          * (((k - 1).descFactorial r : ℝ) * (∏ j, A w (x j) * A (x j) w)
            * (∏ j, ∏ j', if j ≠ j' then A (x j) (x j') else 1)
            * ∏ j, gmean (L (x j)) (ω (x j))) := by ring
    _ ≤ (ZG G S (fun _ => range k) (fun _ _ => 1) neProfile
          * (∏ z ∈ S, gmean (L z) (ω z)) * ∏ p ∈ adjPairs G S, A p.1 p.2) * gmean (L w) F :=
        mul_le_mul_of_nonneg_left hFge h0
    _ = _ := by ring

/-- The weighted lower bound for graphs built by pendant vertices, ears on edges and hanging
cliques. -/
theorem ZG_ge_clique {k m₀ : ℕ} (hk : 3 ≤ k) (hface : ∀ m, 1 ≤ m → m₀ ≤ m → FaceClosed k m)
    {S : Finset V} (hS : EarCliqueBuilt G m₀ S) :
    ∀ (L : V → Finset ℕ) (ω : V → ℕ → ℝ) (Ω : V → V → ℕ → ℕ → ℝ) (A : V → V → ℝ),
      (∀ x ∈ S, (L x).card = k) → (∀ x ∈ S, ∀ c ∈ L x, 0 < ω x c) →
      (∀ x y c d, 0 ≤ Ω x y c d) → (∀ x y, 0 < A x y) →
      (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → HasPot (L x) (L y) (Ω x y) (A x y)) →
      ZG G S (fun _ => range k) (fun _ _ => 1) neProfile
          * (∏ x ∈ S, gmean (L x) (ω x)) * ∏ p ∈ adjPairs G S, A p.1 p.2
        ≤ ZG G S L ω Ω := by
  induction hS with
  | empty =>
    intro L ω Ω A _ _ _ _ _
    have h : adjPairs G (∅ : Finset V) = ∅ := by simp [adjPairs]
    rw [ZG_empty, ZG_empty, h]
    simp
  | pendant S x hx hS hdeg ih =>
    intro L ω Ω A hcard hω hΩ hA hpot
    have hsub : ∀ z ∈ S, z ∈ insert x S := fun z hz => mem_insert_of_mem hz
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdeg with h0 | h1
    · have hiso : ∀ z ∈ S, ¬ G.Adj x z := by
        intro z hz hadj
        have : z ∈ S.filter (G.Adj x) := mem_filter.mpr ⟨hz, hadj⟩
        rw [Finset.card_eq_zero.mp h0] at this
        exact absurd this (Finset.notMem_empty z)
      exact step_isolated hk hx hiso L ω Ω A (hcard x (mem_insert_self x S))
        (hω x (mem_insert_self x S)) hA
        (ih L ω Ω A (fun z hz => hcard z (hsub z hz)) (fun z hz => hω z (hsub z hz)) hΩ hA
          fun a ha b hb => hpot a (hsub a ha) b (hsub b hb))
    · obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1
      have hyS : y ∈ S ∧ G.Adj x y := by
        have : y ∈ S.filter (G.Adj x) := by rw [hy]; exact mem_singleton_self y
        exact mem_filter.mp this
      have huniq : ∀ z ∈ S, G.Adj x z → z = y := by
        intro z hz hadj
        have : z ∈ S.filter (G.Adj x) := mem_filter.mpr ⟨hz, hadj⟩
        rw [hy] at this
        exact mem_singleton.mp this
      exact step_pendant hk hx hyS.1 hyS.2 huniq L ω Ω A hcard hω hΩ hA hpot
        fun ω' hω' => ih L ω' Ω A (fun z hz => hcard z (hsub z hz)) hω' hΩ hA
          fun a ha b hb => hpot a (hsub a ha) b (hsub b hb)
  | ear S m hm hm₀ u v hu hv huv x hinj hxS hS hold hnew ih =>
    intro L ω Ω A hcard hω hΩ hA hpot
    have he : IsEar G S u v x := ⟨hm, hu, hv, huv, hinj, hxS, hold, hnew⟩
    exact step_ear hk (hface m hm hm₀) he L ω Ω A hcard hω hΩ hA hpot
      fun Ω' A' hΩ' hA' hpot' => ih L ω Ω' A'
        (fun z hz => hcard z (mem_union_left _ hz)) (fun z hz => hω z (mem_union_left _ hz))
        hΩ' hA' hpot'
  | clique S w hw r x hinj hxS hS hold hnew ih =>
    intro L ω Ω A hcard hω hΩ hA hpot
    have hc : IsHangingClique G S w x := ⟨hw, hinj, hxS, hold, hnew⟩
    have hsub : ∀ z ∈ S, z ∈ S ∪ univ.image x := fun z hz => mem_union_left _ hz
    exact step_clique hk hc L ω Ω A hcard hω hΩ hA hpot
      fun ω' hω' => ih L ω' Ω A (fun z hz => hcard z (hsub z hz)) hω' hΩ hA
        fun a ha b hb => hpot a (hsub a ha) b (hsub b hb)

/-- Graphs built by pendant vertices, ears on edges and hanging cliques are `k`-ECC, given
closure under faces. -/
theorem ecc_of_earCliqueBuilt {k m₀ : ℕ} (hk : 3 ≤ k)
    (hface : ∀ m, 1 ≤ m → m₀ ≤ m → FaceClosed k m) (h : EarCliqueBuilt G m₀ univ) :
    G.ECCAt k := by
  intro L hL
  have key := ZG_ge_clique G hk hface h L (fun _ _ => 1) neProfile (fun _ _ => 1)
    (fun x _ => hL x) (fun _ _ _ _ => one_pos)
    (fun _ _ c d => by unfold neProfile; split_ifs <;> norm_num)
    (fun _ _ => one_pos) (fun x _ y _ _ => hasPot_ne (L x) (L y))
  have hg : ∀ x ∈ (univ : Finset V), gmean (L x) (fun _ => (1 : ℝ)) = 1 := fun x _ =>
    gmean_eq_one (fun _ _ => one_pos) (by simp)
  rw [Finset.prod_congr rfl hg, Finset.prod_const_one, Finset.prod_const_one, mul_one, mul_one,
    ZG_univ_eq_col, ZG_univ_eq_col] at key
  have key' : (G.colConst k : ℝ) ≤ (G.col L : ℝ) := key
  exact_mod_cast key'

/-- **Graphs built by pendant vertices, ears on edges and hanging cliques are `k`-ECC for
`k ≥ 4`.** -/
theorem ecc_of_earCliqueBuilt_of_four_le {k : ℕ} (hk : 4 ≤ k) (h : EarCliqueBuilt G 1 univ) :
    G.ECCAt k :=
  ecc_of_earCliqueBuilt G (by omega) (fun m hm _ => faceClosed_of_cl (by omega) hm
    (cl_four_le hk (m + 1) (by omega))) h

end Outerplanar
