/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.StartBlock
import Outerplanar.Wecc.ThetaMain

/-!
# EMOT case (ii): three `xy`-outerplanar strips are weighted `k`-ECC for `k ≥ 4`

Case (ii) of the Ellingham–Marshall–Ozeki–Tsuchiya structure theorem for 2-connected
`K₂,₄`-minor-free graphs: three `xy`-strips `H₁, H₂, H₃` glued at `x` and `y`, with or without the
edge `xy`. A strip `H` (edge `xy ∉ H`, `H + xy` 2-connected outerplanar with `xy` on its outer
face) consists of the face path `x = p₀, p₁, …, p_m, p_{m+1} = y` of `H + xy` through `xy`
(`m ≥ 1`) and 2-connected outerplanar pieces on the edges `p_j p_{j+1}`, each of which is built
from its root edge by ears on edges. So a case-(ii) graph is a theta graph
`θ(m₁ + 1, m₂ + 1, m₃ + 1)` (`thG m`, `Outerplanar/Wecc/Theta.lean`), or a theta graph plus the
edge `xy` (`thXY m`), followed by ears on edges.

**The class covered.** A graph `G` on any finite vertex type that contains an induced copy
`φ : ThV n m → V` of `thG m` (resp. `thXY m`) and is obtained from it by pendant vertices, ears of
at least one vertex on edges, hanging cliques and hanging weighted `k`-ECC blocks
(`EarBlockExt G 1 k (univ.image φ) univ`, `Outerplanar/Wecc/StartBlock.lean`). This contains
every case-(ii) graph, together with anything hung at its cut vertices.

* `wecc_caseTwo` — no edge `xy`, three strips: weighted `k`-ECC for every `k ≥ 4`;
* `wecc_caseTwoN` — no edge `xy`, `n` strips, when every product of `n - 1` path ratios lies in
  `[sLo k, ρ²]` (the hypothesis of `wecc_thetaN`);
* `wecc_caseTwo_xy` — with the edge `xy`, any number of strips: weighted `k`-ECC for `k ≥ 4`
  (the graph is ear-built from the edge `xy`; `earBlockBuilt_image_thXY`);
* `wecc_thXY`, `wecc_of_iso_theta`, `wecc_of_iso_thXY` — the block hypotheses for hanging copies;
* `ecc_caseTwo`, `ecc_caseTwo_xy` — the unweighted corollaries.

Since the main theorems hold for every finite vertex type, they apply in particular to a graph on
`Fin (r + 1)`, so case-(ii) graphs (with their decorations) may themselves be hung as blocks in
`EarBlockBuilt`.

The reduction "strip → weighted path" (Lemma 1 of the note) is not stated separately: the face
paths form the theta core, and the rest of each strip consists of ears on edges, which the block
induction `ZG_ge_block` absorbs into pair profiles on the core edges (`WECC.profile`). This is
the same argument (Proposition 0 (c), applied top-down) and needs only `c ∈ L_x`, `d ∈ L_y`,
in accordance with Fix 1 of the referee report.

## Provenance

`ai_research_notes/k24free/FABLE_TWO_ROOT_IDEAS.md`, §2 (Lemma 1, Theorem 1) and the case (ii)
corollary, with `ai_research_notes/k24free/FABLE_SI_PATHS.md` (theta graphs), refereed in
`ai_research_notes/k24free/REFEREE_TWO_ROOT.md` (§2, Fix 1 and the outerplanarity caveat; §8: the
`xy` variant is ear-built) and `ai_research_notes/k24free/REFEREE_SI_PATHS.md`; milestone L.2b
of `ai_research_notes/K24_FIX_PLAN_2026-12-14.md`.

Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar

open Finset Wecc

/-! ### The theta graph plus the edge `xy` -/

section ThXY

variable {n : ℕ}

/-- The adjacency of `thXY m`: the theta graph plus the edge between the hubs. -/
def thXYAdj (m : Fin n → ℕ) (a b : ThV n m) : Prop :=
  (thG m).Adj a b ∨ (a = .inl 0 ∧ b = .inl 1) ∨ (a = .inl 1 ∧ b = .inl 0)

/-- **The theta graph `thG m` plus the edge `xy`.** -/
def thXY (m : Fin n → ℕ) : SimpleGraph (ThV n m) where
  Adj := thXYAdj m
  symm := ⟨by
    intro a b h
    rcases h with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h.2, h.1⟩)
    · exact Or.inr (Or.inl ⟨h.2, h.1⟩)⟩
  loopless := ⟨by
    intro a h
    rcases h with h | h | h
    · exact (thG m).loopless.irrefl _ h
    · exact absurd (h.1.symm.trans h.2) (by simp)
    · exact absurd (h.1.symm.trans h.2) (by simp)⟩

instance (m : Fin n → ℕ) : DecidableRel (thXY m).Adj := fun a b =>
  inferInstanceAs (Decidable ((thG m).Adj a b ∨ (a = .inl 0 ∧ b = .inl 1) ∨
    (a = .inl 1 ∧ b = .inl 0)))

theorem thXY_adj_inr_inl (m : Fin n → ℕ) (v : Σ i : Fin n, Fin (m i + 1)) (a : Fin 2) :
    (thXY m).Adj (.inr v) (.inl a) ↔ (a = 0 ∧ v.2 = 0) ∨ (a = 1 ∧ v.2 = Fin.last _) := by
  change thXYAdj m _ _ ↔ _
  unfold thXYAdj
  simp only [reduceCtorEq, false_and, or_false]
  rfl

theorem thXY_adj_inr_inr (m : Fin n → ℕ) (v w : Σ i : Fin n, Fin (m i + 1)) :
    (thXY m).Adj (.inr v) (.inr w) ↔
      v.1 = w.1 ∧ (v.2.val + 1 = w.2.val ∨ w.2.val + 1 = v.2.val) := by
  change thXYAdj m _ _ ↔ _
  unfold thXYAdj
  simp only [reduceCtorEq, false_and, or_false]
  rfl

/-- The hubs and the first `t` paths. -/
def lowSet (m : Fin n → ℕ) (t : ℕ) : Finset (ThV n m) :=
  {.inl 0, .inl 1} ∪ (univ.filter fun v : (Σ i : Fin n, Fin (m i + 1)) => v.1.val < t).image .inr

theorem lowSet_zero (m : Fin n → ℕ) : lowSet m 0 = {.inl 0, .inl 1} := by
  simp [lowSet]

theorem lowSet_n (m : Fin n → ℕ) : lowSet m n = univ := by
  ext a
  rcases a with a | v
  · fin_cases a <;> simp [lowSet]
  · simp [lowSet]

theorem lowSet_succ (m : Fin n → ℕ) {t : ℕ} (ht : t < n) :
    lowSet m (t + 1) = lowSet m t ∪
      univ.image fun j : Fin (m ⟨t, ht⟩ + 1) => (Sum.inr ⟨⟨t, ht⟩, j⟩ : ThV n m) := by
  ext a
  rcases a with a | ⟨i, j⟩
  · simp [lowSet]
  · simp only [lowSet, mem_union, mem_insert, mem_singleton, reduceCtorEq, false_or, mem_image,
      mem_filter, mem_univ, true_and, Sum.inr.injEq]
    constructor
    · rintro ⟨⟨i', j'⟩, hi', he⟩
      rw [← he]
      by_cases hlt : i'.val < t
      · exact Or.inl ⟨⟨i', j'⟩, hlt, rfl⟩
      · have hi'' : i'.val < t + 1 := hi'
        have hi : i' = ⟨t, ht⟩ := Fin.ext (show i'.val = t by omega)
        subst hi
        exact Or.inr ⟨j', rfl⟩
    · rintro (⟨⟨i', j'⟩, hi', he⟩ | ⟨j', he⟩)
      · exact ⟨⟨i', j'⟩, Nat.lt_succ_of_lt hi', he⟩
      · exact ⟨⟨⟨t, ht⟩, j'⟩, by simp, he⟩

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem earBlockBuilt_lowSet {k : ℕ} (m : Fin n → ℕ) (φ : ThV n m → V)
    (hφ : Function.Injective φ) (hadj : ∀ a b, G.Adj (φ a) (φ b) ↔ (thXY m).Adj a b) :
    ∀ t, t ≤ n → EarBlockBuilt G 1 k ((lowSet m t).image φ)
  | 0, _ => by
    have hne : φ (.inl 1) ≠ φ (.inl 0) := fun h => by simpa using hφ h
    have h1 := EarBlockBuilt.pendant (G := G) (m₀ := 1) (k := k) ∅ (φ (.inl 0))
      (Finset.notMem_empty _) .empty (by simp)
    have h2 := EarBlockBuilt.pendant (G := G) _ (φ (.inl 1)) (by simpa using hne) h1
      ((card_filter_le _ _).trans (by simp))
    convert h2 using 1
    rw [lowSet_zero]
    ext z
    simp [or_comm]
  | t + 1, ht => by
    have ih := earBlockBuilt_lowSet (k := k) m φ hφ hadj t (by omega)
    have htn : t < n := by omega
    set i : Fin n := ⟨t, htn⟩ with hi
    have hne : φ (.inl 0) ≠ φ (.inl 1) := fun h => by simpa using hφ h
    have hmem : ∀ a, a ∈ lowSet m t → φ a ∈ (lowSet m t).image φ := fun a ha =>
      mem_image_of_mem φ ha
    have h0 : (Sum.inl 0 : ThV n m) ∈ lowSet m t := by simp [lowSet]
    have h1 : (Sum.inl 1 : ThV n m) ∈ lowSet m t := by simp [lowSet]
    have hxy : G.Adj (φ (.inl 0)) (φ (.inl 1)) := (hadj _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have hnotin : ∀ j : Fin (m i + 1), (Sum.inr ⟨i, j⟩ : ThV n m) ∉ lowSet m t := by
      intro j hj
      simp [lowSet, hi] at hj
    have hstep := EarBlockBuilt.ear (G := G) (m₀ := 1) (k := k) ((lowSet m t).image φ) (m i + 1)
      (by omega) (by omega) (φ (.inl 0)) (φ (.inl 1)) (hmem _ h0) (hmem _ h1) hxy
      (fun j => φ (.inr ⟨i, j⟩))
      (fun j j' hjj => by simpa using hφ hjj)
      (fun j hj => by
        obtain ⟨a, ha, he⟩ := mem_image.mp hj
        rw [hφ he] at ha
        exact hnotin j ha)
      ih
      (by
        intro j y hy
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
        rw [hadj, hφ.eq_iff, hφ.eq_iff]
        rcases b with b | ⟨i', j'⟩
        · rw [thXY_adj_inr_inl]
          obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
          · constructor
            · rintro (⟨-, h⟩ | ⟨h, -⟩)
              · exact Or.inl ⟨by have h' : j = 0 := h; rw [h']; rfl, rfl⟩
              · exact absurd h (by decide)
            · rintro (⟨h, -⟩ | ⟨-, h⟩)
              · exact Or.inl ⟨rfl, Fin.ext h⟩
              · exact absurd (Sum.inl_injective h) (by decide)
          · constructor
            · rintro (⟨h, -⟩ | ⟨-, h⟩)
              · exact absurd h (by decide)
              · exact Or.inr ⟨by have h' : j = Fin.last _ := h; rw [h']; simp, rfl⟩
            · rintro (⟨-, h⟩ | ⟨h, -⟩)
              · exact absurd (Sum.inl_injective h) (by decide)
              · exact Or.inr ⟨rfl, Fin.ext (by simp only [Fin.val_last]; omega)⟩
        · have hi' : i' ≠ i := by
            intro e
            subst e
            exact hnotin j' hb
          rw [thXY_adj_inr_inr]
          simp [Ne.symm hi'])
      (by
        intro j j'
        rw [hadj, thXY_adj_inr_inr]
        simp)
    convert hstep using 1
    rw [lowSet_succ m htn, image_union, image_image]
    rfl

/-- **The theta graph plus the edge `xy` is ear-built** (from the edge `xy`, by one ear per
path); so is any induced copy of it. -/
theorem earBlockBuilt_image_thXY {k : ℕ} (m : Fin n → ℕ) (φ : ThV n m → V)
    (hφ : Function.Injective φ) (hadj : ∀ a b, G.Adj (φ a) (φ b) ↔ (thXY m).Adj a b) :
    EarBlockBuilt G 1 k (univ.image φ) := by
  have := earBlockBuilt_lowSet G (k := k) m φ hφ hadj n le_rfl
  rwa [lowSet_n] at this

end ThXY

/-! ### Case (ii) -/

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **EMOT case (ii) without the edge `xy`**: a graph obtained from an induced copy of a theta
graph `θ(m₀ + 1, m₁ + 1, m₂ + 1)` by pendant vertices, ears on edges, hanging cliques and hanging
weighted `k`-ECC blocks is weighted `k`-ECC for every `k ≥ 4`. -/
theorem wecc_caseTwo {k : ℕ} (hk : 4 ≤ k) (m : Fin 3 → ℕ) (φ : ThV 3 m → V)
    (hφ : Function.Injective φ) (hadj : ∀ a b, G.Adj (φ a) (φ b) ↔ (thG m).Adj a b)
    (hext : EarBlockExt G 1 k (univ.image φ) univ) : WECC G k :=
  wecc_of_core G (thG m) hk (wecc_theta hk m) φ hφ hadj (.inl 0) hext

/-- Case (ii) without the edge `xy`, with `n` strips: weighted `k`-ECC (`k ≥ 4`) when every
product of `n - 1` of the path ratios lies in `[sLo k, ρ²]`. -/
theorem wecc_caseTwoN {n k : ℕ} (hk : 4 ≤ k) (m : Fin n → ℕ)
    (hs : ∀ i, sOther k m i ∈ Set.Icc (sLo k) (rho k ^ 2)) (φ : ThV n m → V)
    (hφ : Function.Injective φ) (hadj : ∀ a b, G.Adj (φ a) (φ b) ↔ (thG m).Adj a b)
    (hext : EarBlockExt G 1 k (univ.image φ) univ) : WECC G k :=
  wecc_of_core G (thG m) hk (wecc_thetaN hk m hs) φ hφ hadj (.inl 0) hext

/-- **EMOT case (ii) with the edge `xy`** (any number of strips): a graph obtained from an
induced copy of a theta graph plus the edge `xy` by pendant vertices, ears on edges, hanging
cliques and hanging weighted `k`-ECC blocks is weighted `k`-ECC for every `k ≥ 4`. -/
theorem wecc_caseTwo_xy {n k : ℕ} (hk : 4 ≤ k) (m : Fin n → ℕ) (φ : ThV n m → V)
    (hφ : Function.Injective φ) (hadj : ∀ a b, G.Adj (φ a) (φ b) ↔ (thXY m).Adj a b)
    (hext : EarBlockExt G 1 k (univ.image φ) univ) : WECC G k :=
  wecc_of_earBlockBuilt_of_four_le G hk
    (hext.toEarBlockBuilt (earBlockBuilt_image_thXY G m φ hφ hadj))

/-- The unweighted corollary of `wecc_caseTwo`. -/
theorem ecc_caseTwo {k : ℕ} (hk : 4 ≤ k) (m : Fin 3 → ℕ) (φ : ThV 3 m → V)
    (hφ : Function.Injective φ) (hadj : ∀ a b, G.Adj (φ a) (φ b) ↔ (thG m).Adj a b)
    (hext : EarBlockExt G 1 k (univ.image φ) univ) : G.ECCAt k :=
  (wecc_caseTwo G hk m φ hφ hadj hext).eccAt

/-- The unweighted corollary of `wecc_caseTwo_xy`. -/
theorem ecc_caseTwo_xy {n k : ℕ} (hk : 4 ≤ k) (m : Fin n → ℕ) (φ : ThV n m → V)
    (hφ : Function.Injective φ) (hadj : ∀ a b, G.Adj (φ a) (φ b) ↔ (thXY m).Adj a b)
    (hext : EarBlockExt G 1 k (univ.image φ) univ) : G.ECCAt k :=
  (wecc_caseTwo_xy G hk m φ hφ hadj hext).eccAt

/-! ### Block hypotheses -/

/-- A theta graph plus the edge `xy` is weighted `k`-ECC for every `k ≥ 4`. -/
theorem wecc_thXY {n k : ℕ} (hk : 4 ≤ k) (m : Fin n → ℕ) : WECC (thXY m) k := by
  refine wecc_caseTwo_xy (thXY m) hk m id Function.injective_id (fun _ _ => Iff.rfl) ?_
  rw [image_id]
  exact .base

variable {r : ℕ} (H : SimpleGraph (Fin (r + 1))) [DecidableRel H.Adj]

/-- A copy of a theta graph is a weighted `k`-ECC block for every `k ≥ 4`. -/
theorem wecc_of_iso_theta {k : ℕ} (m : Fin 3 → ℕ) (e : H ≃g thG m) (hk : 4 ≤ k) : WECC H k :=
  (wecc_theta hk m).iso e.symm

/-- A copy of a theta graph plus the edge `xy` is a weighted `k`-ECC block for every `k ≥ 4`. -/
theorem wecc_of_iso_thXY {n k : ℕ} (m : Fin n → ℕ) (e : H ≃g thXY m) (hk : 4 ≤ k) :
    WECC H k :=
  (wecc_thXY hk m).iso e.symm

end Outerplanar
