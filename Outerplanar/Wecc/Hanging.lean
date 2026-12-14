/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Defs
import Outerplanar.CliqueBuilt

/-!
# Hanging a weighted-ECC block at a vertex

A *hanging block* at the vertex `w` of `S` is a copy of a graph `H` on `Fin (r + 1)` whose vertex
`0` is `w` and whose other vertices `x 0, …, x (r - 1)` are new; the new vertices have no
neighbours in `S` other than `w`. If `H` is weighted `k`-ECC (`WECC H k`), the block acts on `w`
as a vertex weight (`blockW`) whose geometric mean is at least `P(H, k) / k` times the edge
constants and the geometric means of the new vertices (`block_bound`). This is
Proposition 0 (a), (b) of the note, in the edge-profile form needed by the ear induction.

`EarBlockBuilt G m₀ k S` extends `EarCliqueBuilt` by hanging blocks that are weighted `k`-ECC.

* `ZG_ge_block` — the weighted lower bound for such graphs;
* `ecc_of_earBlockBuilt_of_four_le` — such graphs (with `m₀ = 1`) are `k`-ECC for `k ≥ 4`.

## Provenance

`ai_research_notes/k24free/FABLE_TWO_ROOT_IDEAS.md`, §1 (Proposition 0), refereed in
`ai_research_notes/k24free/REFEREE_TWO_ROOT.md` (2026-11 AI research collaboration on this
repository). The pendant, ear and clique steps are those of `Outerplanar/Graph.lean` and
`Outerplanar/CliqueBuilt.lean`.

Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar

open Finset Wecc

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The data of a hanging copy of `H` at the vertex `w` of `S`, with new vertices `x`. -/
structure IsHangingBlock (S : Finset V) (w : V) {r : ℕ} (x : Fin r → V)
    (H : SimpleGraph (Fin (r + 1))) : Prop where
  hw : w ∈ S
  hinj : Function.Injective x
  hxS : ∀ j, x j ∉ S
  hold : ∀ j, ∀ y ∈ S, G.Adj (x j) y ↔ y = w ∧ H.Adj j.succ 0
  hnew : ∀ j j', G.Adj (x j) (x j') ↔ H.Adj j.succ j'.succ

/-- The embedding of the block: `0 ↦ w`, `j + 1 ↦ x j`. -/
def blockEmb (w : V) {r : ℕ} (x : Fin r → V) : Fin (r + 1) → V := Fin.cons w x

section Block

variable {G} {S : Finset V} {w : V} {r : ℕ} {x : Fin r → V} {H : SimpleGraph (Fin (r + 1))}
  [DecidableRel H.Adj]

@[simp] theorem blockEmb_zero : blockEmb w x 0 = w := rfl
@[simp] theorem blockEmb_succ (j : Fin r) : blockEmb w x j.succ = x j := rfl

theorem IsHangingBlock.emb_inj (h : IsHangingBlock G S w x H) :
    Function.Injective (blockEmb w x) := by
  intro a b hab
  cases a using Fin.cases <;> cases b using Fin.cases <;>
    simp only [blockEmb_zero, blockEmb_succ] at hab
  · rfl
  · exact absurd (hab ▸ h.hw) (h.hxS _)
  · exact absurd (hab.symm ▸ h.hw) (h.hxS _)
  · exact congrArg _ (h.hinj hab)

theorem IsHangingBlock.emb_mem (h : IsHangingBlock G S w x H) (a : Fin (r + 1)) :
    blockEmb w x a ∈ S ∪ univ.image x := by
  refine Fin.cases ?_ (fun j => ?_) a
  · exact mem_union_left _ h.hw
  · exact mem_union_right _ (mem_image_of_mem _ (mem_univ j))

theorem IsHangingBlock.adj_emb (h : IsHangingBlock G S w x H) (a b : Fin (r + 1)) :
    G.Adj (blockEmb w x a) (blockEmb w x b) ↔ H.Adj a b := by
  refine Fin.cases ?_ (fun j => ?_) a <;> refine Fin.cases ?_ (fun j' => ?_) b
  · simp
  · simp only [blockEmb_zero, blockEmb_succ]
    rw [G.adj_comm, h.hold j' w h.hw, H.adj_comm]
    simp
  · simp only [blockEmb_zero, blockEmb_succ]
    rw [h.hold j w h.hw]
    simp
  · simp only [blockEmb_succ]
    exact h.hnew j j'

theorem IsHangingBlock.adjPairs_eq (h : IsHangingBlock G S w x H) :
    adjPairs G (S ∪ univ.image x) = adjPairs G S ∪
      (adjSet H).image (fun q => (blockEmb w x q.1, blockEmb w x q.2)) := by
  ext ⟨a, b⟩
  constructor
  · intro hp
    obtain ⟨ha, hb, hab⟩ := (mem_adjPairs G).mp hp
    by_cases hS : a ∈ S ∧ b ∈ S
    · exact mem_union_left _ ((mem_adjPairs G).mpr ⟨hS.1, hS.2, hab⟩)
    refine mem_union_right _ (mem_image.mpr ?_)
    -- both ends are in the block
    have hrange : ∀ z ∈ S ∪ univ.image x, ∀ z' ∈ S ∪ univ.image x, G.Adj z z' → z ∉ S →
        (∃ a', blockEmb w x a' = z) ∧ ∃ b', blockEmb w x b' = z' := by
      intro z hz z' hz' hzz hzS
      obtain ⟨j, _, rfl⟩ := mem_image.mp ((mem_union.mp hz).resolve_left hzS)
      refine ⟨⟨j.succ, rfl⟩, ?_⟩
      rcases mem_union.mp hz' with hz' | hz'
      · exact ⟨0, ((h.hold j z' hz').mp hzz).1.symm⟩
      · obtain ⟨j', _, rfl⟩ := mem_image.mp hz'
        exact ⟨j'.succ, rfl⟩
    obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ : (∃ a', blockEmb w x a' = a) ∧ ∃ b', blockEmb w x b' = b := by
      by_cases haS : a ∈ S
      · have hbS : b ∉ S := fun hb' => hS ⟨haS, hb'⟩
        obtain ⟨h1, h2⟩ := hrange b hb a ha hab.symm hbS
        exact ⟨h2, h1⟩
      · exact hrange a ha b hb hab haS
    exact ⟨(a', b'), mem_filter.mpr ⟨mem_univ _, (h.adj_emb a' b').mp hab⟩, rfl⟩
  · intro hp
    rw [mem_adjPairs]
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨ha, hb, hab⟩ := (mem_adjPairs G).mp hp
      exact ⟨mem_union_left _ ha, mem_union_left _ hb, hab⟩
    · obtain ⟨q, hq, e⟩ := mem_image.mp hp
      rw [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨h.emb_mem q.1, h.emb_mem q.2, (h.adj_emb q.1 q.2).mpr (mem_filter.mp hq).2⟩

theorem IsHangingBlock.prod_adjPairs (h : IsHangingBlock G S w x H) (g : V × V → ℝ) :
    ∏ p ∈ adjPairs G (S ∪ univ.image x), g p = (∏ p ∈ adjPairs G S, g p) *
      ∏ q ∈ adjSet H, g (blockEmb w x q.1, blockEmb w x q.2) := by
  have hd : Disjoint (adjPairs G S)
      ((adjSet H).image (fun q => (blockEmb w x q.1, blockEmb w x q.2))) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨hp1, hp2, -⟩ := (mem_adjPairs G).mp hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp'
    have hadj : H.Adj q.1 q.2 := (mem_filter.mp hq).2
    revert hp1 hp2 hadj
    refine Fin.cases ?_ (fun j => ?_) q.1
    · refine Fin.cases ?_ (fun j' => ?_) q.2
      · intro _ _ hadj; exact H.irrefl hadj
      · intro _ hp2 _; exact h.hxS j' hp2
    · intro hp1 _ _; exact h.hxS j hp1
  rw [h.adjPairs_eq, Finset.prod_union hd, Finset.prod_image fun a _ b _ hab =>
    Prod.ext (h.emb_inj (Prod.mk.injEq _ _ _ _ ▸ hab).1) (h.emb_inj (Prod.mk.injEq _ _ _ _ ▸ hab).2)]

theorem IsHangingBlock.extend_emb (h : IsHangingBlock G S w x H) (f : V → ℕ) (g : Fin r → ℕ)
    (a : Fin (r + 1)) :
    Function.extend x g f (blockEmb w x a) = (Fin.cons (f w) g : Fin (r + 1) → ℕ) a := by
  refine Fin.cases ?_ (fun j => ?_) a
  · simp only [blockEmb_zero, Fin.cons_zero]
    refine Function.extend_apply' _ _ _ ?_
    rintro ⟨j, hj⟩
    exact h.hxS j (hj ▸ h.hw)
  · simp only [blockEmb_succ, Fin.cons_succ]
    exact h.hinj.extend_apply _ _ _

variable (L : V → Finset ℕ) (ω : V → ℕ → ℝ) (Ω : V → V → ℕ → ℕ → ℝ)

variable (x H) in
/-- The weight that the hanging block puts on its root colour `c`. -/
noncomputable def blockW (w : V) (c : ℕ) : ℝ :=
  ∑ g ∈ Fintype.piFinset (fun j => L (x j)), (∏ j, ω (x j) (g j)) *
    ∏ q ∈ adjSet H, Ω (blockEmb w x q.1) (blockEmb w x q.2)
      ((Fin.cons c g : Fin (r + 1) → ℕ) q.1) ((Fin.cons c g : Fin (r + 1) → ℕ) q.2)

theorem IsHangingBlock.term_extend (h : IsHangingBlock G S w x H) (f : V → ℕ) (g : Fin r → ℕ) :
    term G (S ∪ univ.image x) ω Ω (Function.extend x g f) = term G S ω Ω f *
      ((∏ j, ω (x j) (g j)) * ∏ q ∈ adjSet H, Ω (blockEmb w x q.1) (blockEmb w x q.2)
        ((Fin.cons (f w) g : Fin (r + 1) → ℕ) q.1) ((Fin.cons (f w) g : Fin (r + 1) → ℕ) q.2)) := by
  have hFS : ∀ z ∈ S, Function.extend x g f z = f z := by
    intro z hz
    refine Function.extend_apply' _ _ _ ?_
    rintro ⟨j, rfl⟩
    exact h.hxS j hz
  have hdisj : Disjoint S (univ.image x) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨j, _, rfl⟩ := mem_image.mp hz'
    exact h.hxS j hz
  unfold term
  rw [Finset.prod_union hdisj, Finset.prod_image fun a _ b _ hab => h.hinj hab,
    h.prod_adjPairs (fun p => Ω p.1 p.2 (Function.extend x g f p.1) (Function.extend x g f p.2))]
  have e1 : ∏ z ∈ S, ω z (Function.extend x g f z) = ∏ z ∈ S, ω z (f z) :=
    Finset.prod_congr rfl fun z hz => by rw [hFS z hz]
  have e2 : ∏ p ∈ adjPairs G S, Ω p.1 p.2 (Function.extend x g f p.1) (Function.extend x g f p.2)
      = ∏ p ∈ adjPairs G S, Ω p.1 p.2 (f p.1) (f p.2) :=
    Finset.prod_congr rfl fun p hp => by
      rw [mem_adjPairs] at hp
      rw [hFS _ hp.1, hFS _ hp.2.1]
  have e3 : ∏ j, ω (x j) (Function.extend x g f (x j)) = ∏ j, ω (x j) (g j) :=
    Finset.prod_congr rfl fun j _ => by rw [h.hinj.extend_apply]
  simp only [h.extend_emb f g]
  rw [e1, e2, e3]
  ring

/-- **Adding a hanging block.** The block acts on its root as the vertex weight `blockW`. -/
theorem IsHangingBlock.ZG_eq (h : IsHangingBlock G S w x H) :
    ZG G (S ∪ univ.image x) L ω Ω =
      ∑ f ∈ assignments S L, term G S ω Ω f * blockW x H L ω Ω w (f w) := by
  rw [ZG_eq_sum_term, sum_assignments_union h.hinj h.hxS]
  refine Finset.sum_congr rfl fun f _ => ?_
  unfold blockW
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ => h.term_extend ω Ω f g

/-! ### The constant-list value of a block -/

/-- The block weight for constant lists, unit weights and plain edges, at a colour `c`. -/
theorem blockW_const_eq {k : ℕ} (c : ℕ) :
    blockW x H (fun _ => range k) (fun _ _ => 1) neProfile w c =
      ∑ g ∈ Fintype.piFinset (fun _ : Fin r => range k),
        ∏ q ∈ adjSet H, (if (Fin.cons c g : Fin (r + 1) → ℕ) q.1 ≠
          (Fin.cons c g : Fin (r + 1) → ℕ) q.2 then (1 : ℝ) else 0) := by
  unfold blockW
  refine Finset.sum_congr rfl fun g _ => ?_
  simp [neProfile]

/-- Recolouring by a permutation of the colours preserves the block weight of plain edges. -/
theorem blockW_const_swap {k : ℕ} {c c' : ℕ} (hc : c ∈ range k) (hc' : c' ∈ range k) :
    blockW x H (fun _ => range k) (fun _ _ => 1) neProfile w c =
      blockW x H (fun _ => range k) (fun _ _ => 1) neProfile w c' := by
  rw [blockW_const_eq, blockW_const_eq]
  set σ := Equiv.swap c c' with hσ
  have hσk : ∀ d ∈ range k, σ d ∈ range k := by
    intro d hd
    rw [hσ, Equiv.swap_apply_def]
    split_ifs <;> assumption
  refine Finset.sum_nbij' (fun g => σ ∘ g) (fun g => σ ∘ g) ?_ ?_ ?_ ?_ ?_
  · intro g hg
    rw [Fintype.mem_piFinset] at hg ⊢
    exact fun j => hσk _ (hg j)
  · intro g hg
    rw [Fintype.mem_piFinset] at hg ⊢
    exact fun j => hσk _ (hg j)
  · intro g _
    funext j
    simp [hσ]
  · intro g _
    funext j
    simp [hσ]
  · intro g _
    have hcons : (Fin.cons c' (σ ∘ g) : Fin (r + 1) → ℕ) = σ ∘ (Fin.cons c g : Fin (r + 1) → ℕ) := by
      funext a
      refine Fin.cases ?_ (fun j => ?_) a
      · simp [hσ]
      · simp
    rw [hcons]
    refine Finset.prod_congr rfl fun q _ => ?_
    simp only [Function.comp, ne_eq, σ.injective.eq_iff]

/-- With constant lists, the block weight at a colour of the palette is `P(H, k) / k`. -/
theorem blockW_const {k : ℕ} {c : ℕ} (hc : c ∈ range k) :
    (k : ℝ) * blockW x H (fun _ => range k) (fun _ _ => 1) neProfile w c = H.colConst k := by
  have hsum : ∑ c' ∈ range k, blockW x H (fun _ => range k) (fun _ _ => 1) neProfile w c'
      = H.colConst k := by
    simp only [blockW_const_eq]
    rw [SimpleGraph.colConst, SimpleGraph.col, SimpleGraph.colorings, Finset.card_filter,
      Nat.cast_sum]
    have := sum_piFinset_cons (fun _ : Fin (r + 1) => range k)
      (fun f => ∏ q ∈ adjSet H, (if f q.1 ≠ f q.2 then (1 : ℝ) else 0))
    erw [← this]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hp : H.IsProperColoring f
    · rw [ite_eq_left hp, Nat.cast_one]
      refine Finset.prod_eq_one fun q hq => ?_
      simp [hp (mem_filter.mp hq).2]
    · rw [ite_eq_right hp, Nat.cast_zero]
      have : ∃ a b, H.Adj a b ∧ f a = f b := by
        by_contra hne
        exact hp fun a b hab hfab => hne ⟨a, b, hab, hfab⟩
      obtain ⟨a, b, hab, hfab⟩ := this
      exact Finset.prod_eq_zero (i := (a, b)) (mem_filter.mpr ⟨mem_univ _, hab⟩) (by simp [hfab])
  rw [← hsum, Finset.sum_congr rfl fun c' hc' => blockW_const_swap (x := x) (H := H) (w := w)
    hc' hc, Finset.sum_const, card_range, nsmul_eq_mul]

/-! ### The bound -/

/-- **The block bound** (rooted edge-profile form of weighted ECC). -/
theorem IsHangingBlock.block_bound {k : ℕ} (hk : 1 ≤ k) (h : IsHangingBlock G S w x H)
    (hH : WECC H k) (hpos : 0 < H.colConst k) (A : V → V → ℝ)
    (hcard : ∀ z ∈ S ∪ univ.image x, (L z).card = k)
    (hω : ∀ z ∈ S ∪ univ.image x, ∀ c ∈ L z, 0 < ω z c)
    (hΩ : ∀ x y c d, 0 ≤ Ω x y c d) (hA : ∀ x y, 0 < A x y)
    (hpot : ∀ a ∈ S ∪ univ.image x, ∀ b ∈ S ∪ univ.image x, G.Adj a b →
      HasPot (L a) (L b) (Ω a b) (A a b)) :
    (∀ c ∈ L w, 0 < blockW x H L ω Ω w c) ∧
      (H.colConst k : ℝ) / k * (∏ q ∈ adjSet H, A (blockEmb w x q.1) (blockEmb w x q.2)) *
        (∏ j, gmean (L (x j)) (ω (x j))) ≤ gmean (L w) (blockW x H L ω Ω w) := by
  set e := blockEmb w x with he
  have hwm : w ∈ S ∪ univ.image x := mem_union_left _ h.hw
  have hxm : ∀ j, x j ∈ S ∪ univ.image x := fun j => mem_union_right _ (mem_image_of_mem _ (mem_univ j))
  set K := (H.colConst k : ℝ) * (∏ q ∈ adjSet H, A (e q.1) (e q.2)) *
    ∏ j, gmean (L (x j)) (ω (x j)) with hK
  have hKpos : 0 < K := mul_pos (mul_pos (by exact_mod_cast hpos)
    (Finset.prod_pos fun q _ => hA _ _)) (Finset.prod_pos fun j _ => gmean_pos _ _)
  have hF0 : ∀ c ∈ L w, 0 ≤ blockW x H L ω Ω w c := by
    intro c _
    refine Finset.sum_nonneg fun g hg => mul_nonneg (Finset.prod_nonneg fun j _ => ?_)
      (Finset.prod_nonneg fun q _ => hΩ _ _ _ _)
    exact (hω _ (hxm j) _ (Fintype.mem_piFinset.mp hg j)).le
  have key : ∀ a : ℕ → ℝ, (∀ c ∈ L w, 0 < a c) →
      K * gmean (L w) a ≤ ∑ c ∈ L w, a c * blockW x H L ω Ω w c := by
    intro a ha
    set ω' : Fin (r + 1) → ℕ → ℝ := Fin.cons a (fun j => ω (x j)) with hω'
    have hprof := hH.profile (fun b => L (e b)) (fun b => hcard _ (h.emb_mem b)) ω'
      (fun b => Fin.cases (fun c hc => ha c hc) (fun j c hc => hω _ (hxm j) c hc) b)
      (fun b b' => Ω (e b) (e b')) (fun _ _ _ _ => hΩ _ _ _ _) (fun b b' => A (e b) (e b'))
      (fun _ _ => hA _ _)
      (fun b b' hbb => hpot _ (h.emb_mem b) _ (h.emb_mem b') ((h.adj_emb b b').mpr hbb))
    have hg : ∏ b, gmean (L (e b)) (ω' b) = gmean (L w) a * ∏ j, gmean (L (x j)) (ω (x j)) := by
      rw [Fin.prod_univ_succ]
      rfl
    have hsum : ∑ f ∈ Fintype.piFinset (fun b => L (e b)),
        (∏ b, ω' b (f b)) * ∏ q ∈ adjSet H, Ω (e q.1) (e q.2) (f q.1) (f q.2)
        = ∑ c ∈ L w, a c * blockW x H L ω Ω w c := by
      rw [sum_piFinset_cons]
      refine Finset.sum_congr rfl fun c _ => ?_
      unfold blockW
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Fin.prod_univ_succ]
      simp only [hω', Fin.cons_zero, Fin.cons_succ]
      ring
    rw [hg, hsum] at hprof
    calc K * gmean (L w) a = (H.colConst k : ℝ) * (gmean (L w) a *
        ∏ j, gmean (L (x j)) (ω (x j))) * ∏ q ∈ adjSet H, A (e q.1) (e q.2) := by rw [hK]; ring
      _ ≤ _ := hprof
  obtain ⟨hFpos, hFge⟩ := rooted (hcard w hwm) hk hF0 hKpos key
  refine ⟨hFpos, ?_⟩
  calc (H.colConst k : ℝ) / k * (∏ q ∈ adjSet H, A (e q.1) (e q.2)) *
        (∏ j, gmean (L (x j)) (ω (x j))) = K / k := by rw [hK]; ring
    _ ≤ _ := hFge

/-! ### The block step -/

/-- **The block step**: a hanging weighted-ECC block is absorbed into the weight of its root. -/
theorem step_block {k : ℕ} (hk : 1 ≤ k) (h : IsHangingBlock G S w x H) (hH : WECC H k)
    (A : V → V → ℝ)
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
  have hwm : w ∈ S ∪ univ.image x := mem_union_left _ h.hw
  have hdisj : Disjoint S (univ.image x) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨j, _, rfl⟩ := mem_image.mp hz'
    exact h.hxS j hz
  -- the constant-list count
  have hconst : ZG G (S ∪ univ.image x) (fun _ => range k) (fun _ _ => 1) neProfile
      = ZG G S (fun _ => range k) (fun _ _ => 1) neProfile * ((H.colConst k : ℝ) / k) := by
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    rw [h.ZG_eq, ZG_eq_sum_term, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f hf => ?_
    congr 1
    have hc := (mem_assignments.mp hf).1 w h.hw
    have := blockW_const (x := x) (H := H) (w := w) hc
    field_simp
    linarith
  rw [hconst]
  rcases Nat.eq_zero_or_pos (H.colConst k) with h0 | hpos
  · rw [h0, Nat.cast_zero, zero_div, mul_zero, zero_mul, zero_mul]
    exact ZG_nonneg hω hΩ
  obtain ⟨hFpos, hFge⟩ := h.block_bound L ω Ω hk hH hpos A hcard hω hΩ hA hpot
  set F := blockW x H L ω Ω w with hF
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
    rw [h.ZG_eq, ZG_update_vertex G h.hw L ω Ω F]
  have hgm : ∏ z ∈ S, gmean (L z) ((fun z => if z = w then fun d => ω w d * F d else ω z) z)
      = (∏ z ∈ S, gmean (L z) (ω z)) * gmean (L w) F := by
    rw [← prod_mul_at S h.hw (fun z => gmean (L z) (ω z))]
    refine Finset.prod_congr rfl fun z _ => ?_
    by_cases hzw : z = w
    · subst hzw
      simp only [ite_true]
      exact gmean_mul (hω z hwm) hFpos
    · simp only [hzw, ite_false]
  rw [hgm] at ih'
  rw [hZ, Finset.prod_union hdisj, Finset.prod_image fun a _ b _ hab => h.hinj hab,
    h.prod_adjPairs (fun p => A p.1 p.2)]
  dsimp only
  have h0 : 0 ≤ ZG G S (fun _ => range k) (fun _ _ => 1) neProfile
      * (∏ z ∈ S, gmean (L z) (ω z)) * ∏ p ∈ adjPairs G S, A p.1 p.2 :=
    mul_nonneg (mul_nonneg (ZG_const_nonneg G k S)
      (Finset.prod_nonneg fun z _ => (gmean_pos _ _).le))
      (Finset.prod_nonneg fun p _ => (hA _ _).le)
  refine le_trans ?_ ih'
  calc ZG G S (fun _ => range k) (fun _ _ => 1) neProfile * ((H.colConst k : ℝ) / k)
        * ((∏ z ∈ S, gmean (L z) (ω z)) * ∏ j, gmean (L (x j)) (ω (x j)))
        * ((∏ p ∈ adjPairs G S, A p.1 p.2) *
          ∏ q ∈ adjSet H, A (blockEmb w x q.1) (blockEmb w x q.2))
      = (ZG G S (fun _ => range k) (fun _ _ => 1) neProfile
          * (∏ z ∈ S, gmean (L z) (ω z)) * ∏ p ∈ adjPairs G S, A p.1 p.2)
          * ((H.colConst k : ℝ) / k *
            (∏ q ∈ adjSet H, A (blockEmb w x q.1) (blockEmb w x q.2)) *
            ∏ j, gmean (L (x j)) (ω (x j))) := by ring
    _ ≤ (ZG G S (fun _ => range k) (fun _ _ => 1) neProfile
          * (∏ z ∈ S, gmean (L z) (ω z)) * ∏ p ∈ adjPairs G S, A p.1 p.2) * gmean (L w) F :=
        mul_le_mul_of_nonneg_left hFge h0
    _ = _ := by ring

end Block


/-! ### Graphs built with hanging blocks -/

/-- The induced subgraph on `S` is built by pendant vertices, by ears of at least `m₀` vertices
on edges, by hanging cliques, and by hanging blocks that are weighted `k`-ECC. -/
inductive EarBlockBuilt (m₀ k : ℕ) : Finset V → Prop
  | empty : EarBlockBuilt m₀ k ∅
  | pendant (S : Finset V) (x : V) (hx : x ∉ S) (hS : EarBlockBuilt m₀ k S)
      (hdeg : (S.filter (G.Adj x)).card ≤ 1) : EarBlockBuilt m₀ k (insert x S)
  | ear (S : Finset V) (m : ℕ) (hm : 1 ≤ m) (hm₀ : m₀ ≤ m) (u v : V) (hu : u ∈ S) (hv : v ∈ S)
      (huv : G.Adj u v) (x : Fin m → V) (hinj : Function.Injective x) (hxS : ∀ j, x j ∉ S)
      (hS : EarBlockBuilt m₀ k S)
      (hold : ∀ j, ∀ y ∈ S, G.Adj (x j) y ↔ (j.val = 0 ∧ y = u) ∨ (j.val + 1 = m ∧ y = v))
      (hnew : ∀ j j', G.Adj (x j) (x j') ↔ j.val + 1 = j'.val ∨ j'.val + 1 = j.val) :
      EarBlockBuilt m₀ k (S ∪ univ.image x)
  | clique (S : Finset V) (w : V) (hw : w ∈ S) (r : ℕ) (x : Fin r → V)
      (hinj : Function.Injective x) (hxS : ∀ j, x j ∉ S) (hS : EarBlockBuilt m₀ k S)
      (hold : ∀ j, ∀ y ∈ S, G.Adj (x j) y ↔ y = w)
      (hnew : ∀ j j', G.Adj (x j) (x j') ↔ j ≠ j') :
      EarBlockBuilt m₀ k (S ∪ univ.image x)
  | block (S : Finset V) (w : V) (r : ℕ) (x : Fin r → V) (H : SimpleGraph (Fin (r + 1)))
      [DecidableRel H.Adj] (hH : WECC H k) (hb : IsHangingBlock G S w x H)
      (hS : EarBlockBuilt m₀ k S) : EarBlockBuilt m₀ k (S ∪ univ.image x)

theorem EarCliqueBuilt.toEarBlockBuilt {m₀ k : ℕ} {S : Finset V} (h : EarCliqueBuilt G m₀ S) :
    EarBlockBuilt G m₀ k S := by
  induction h with
  | empty => exact .empty
  | pendant S x hx _ hdeg ih => exact .pendant S x hx ih hdeg
  | ear S m hm hm₀ u v hu hv huv x hinj hxS _ hold hnew ih =>
    exact .ear S m hm hm₀ u v hu hv huv x hinj hxS ih hold hnew
  | clique S w hw r x hinj hxS _ hold hnew ih => exact .clique S w hw r x hinj hxS ih hold hnew

/-- The weighted lower bound for graphs built by pendant vertices, ears on edges, hanging
cliques and hanging weighted-ECC blocks. -/
theorem ZG_ge_block {k m₀ : ℕ} (hk : 3 ≤ k) (hface : ∀ m, 1 ≤ m → m₀ ≤ m → FaceClosed k m)
    {S : Finset V} (hS : EarBlockBuilt G m₀ k S) :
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
  | block S w r x H hH hb hS ih =>
    intro L ω Ω A hcard hω hΩ hA hpot
    have hsub : ∀ z ∈ S, z ∈ S ∪ univ.image x := fun z hz => mem_union_left _ hz
    exact step_block L ω Ω (by omega) hb hH A hcard hω hΩ hA hpot
      fun ω' hω' => ih L ω' Ω A (fun z hz => hcard z (hsub z hz)) hω' hΩ hA
        fun a ha b hb => hpot a (hsub a ha) b (hsub b hb)

/-- Graphs built by pendant vertices, ears on edges, hanging cliques and hanging weighted-ECC
blocks are `k`-ECC, given closure under faces. -/
theorem ecc_of_earBlockBuilt {k m₀ : ℕ} (hk : 3 ≤ k)
    (hface : ∀ m, 1 ≤ m → m₀ ≤ m → FaceClosed k m) (h : EarBlockBuilt G m₀ k univ) :
    G.ECCAt k := by
  intro L hL
  have key := ZG_ge_block G hk hface h L (fun _ _ => 1) neProfile (fun _ _ => 1)
    (fun x _ => hL x) (fun _ _ _ _ => one_pos)
    (fun _ _ c d => by unfold neProfile; split_ifs <;> norm_num)
    (fun _ _ => one_pos) (fun x _ y _ _ => hasPot_ne (L x) (L y))
  have hg : ∀ x ∈ (univ : Finset V), gmean (L x) (fun _ => (1 : ℝ)) = 1 := fun x _ =>
    gmean_eq_one (fun _ _ => one_pos) (by simp)
  rw [Finset.prod_congr rfl hg, Finset.prod_const_one, Finset.prod_const_one, mul_one, mul_one,
    ZG_univ_eq_col, ZG_univ_eq_col] at key
  have key' : (G.colConst k : ℝ) ≤ (G.col L : ℝ) := key
  exact_mod_cast key'

/-- **Graphs built by pendant vertices, ears on edges, hanging cliques and hanging weighted
`k`-ECC blocks are `k`-ECC for `k ≥ 4`.** -/
theorem ecc_of_earBlockBuilt_of_four_le {k : ℕ} (hk : 4 ≤ k) (h : EarBlockBuilt G 1 k univ) :
    G.ECCAt k :=
  ecc_of_earBlockBuilt G (by omega) (fun m hm _ => faceClosed_of_cl (by omega) hm
    (cl_four_le hk (m + 1) (by omega))) h

/-- With plain edges, `ZG` on all vertices is the weighted number of proper colourings. -/
theorem ZG_univ_eq_wZ (L : V → Finset ℕ) (ω : V → ℕ → ℝ) :
    ZG G univ L ω neProfile = wZ G L ω := by
  have ha : assignments (univ : Finset V) L = Fintype.piFinset L := by simp [assignments]
  unfold ZG wZ SimpleGraph.colorings
  rw [ha, Finset.sum_filter]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hp : G.IsProperColoring f
  · rw [ite_eq_left hp]
    have : ∏ p ∈ adjPairs G univ, neProfile p.1 p.2 (f p.1) (f p.2) = 1 := by
      refine Finset.prod_eq_one fun p hp' => ?_
      have := hp ((mem_adjPairs G).mp hp').2.2
      simp [neProfile, this]
    rw [this, mul_one]
  · rw [ite_eq_right hp]
    have : ∃ a b, G.Adj a b ∧ f a = f b := by
      by_contra hne
      exact hp fun a b hab hfab => hne ⟨a, b, hab, hfab⟩
    obtain ⟨a, b, hab, hfab⟩ := this
    rw [Finset.prod_eq_zero (i := (a, b))
      ((mem_adjPairs G).mpr ⟨mem_univ a, mem_univ b, hab⟩) (by simp [neProfile, hfab]), mul_zero]

/-- **Graphs built by pendant vertices, ears on edges, hanging cliques and hanging weighted
`k`-ECC blocks are weighted `k`-ECC**, given closure under faces; so they may themselves be hung
as blocks. -/
theorem wecc_of_earBlockBuilt {k m₀ : ℕ} (hk : 3 ≤ k)
    (hface : ∀ m, 1 ≤ m → m₀ ≤ m → FaceClosed k m) (h : EarBlockBuilt G m₀ k univ) :
    WECC G k := by
  intro L hL ω hω
  have key := ZG_ge_block G hk hface h L ω neProfile (fun _ _ => 1)
    (fun x _ => hL x) (fun x _ c hc => hω x c hc)
    (fun _ _ c d => by unfold neProfile; split_ifs <;> norm_num)
    (fun _ _ => one_pos) (fun x _ y _ _ => hasPot_ne (L x) (L y))
  rw [Finset.prod_const_one, mul_one, ZG_univ_eq_col, ZG_univ_eq_wZ] at key
  exact key

/-- Graphs built by pendant vertices, ears on edges, hanging cliques and hanging weighted
`k`-ECC blocks are weighted `k`-ECC for `k ≥ 4`. -/
theorem wecc_of_earBlockBuilt_of_four_le {k : ℕ} (hk : 4 ≤ k) (h : EarBlockBuilt G 1 k univ) :
    WECC G k :=
  wecc_of_earBlockBuilt G (by omega) (fun m hm _ => faceClosed_of_cl (by omega) hm
    (cl_four_le hk (m + 1) (by omega))) h

end Outerplanar
