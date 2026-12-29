import Mathlib
/-!
# Uniform thresholds for graphs without `K₂,ₜ` — a second set of challenge statements

`Challenge.lean` is close to the size at which a verifier rejects it, so these statements have a file and
a comparator run of their own: `thresholds.json`, solution `SubmissionThresholds.lean`.

A finite graph `G` is `k`-ECC (*enumeratively chromatic-choosable* at `k`) if no assignment of lists of `k`
colours has fewer proper colourings than the constant one. Weighted `k`-ECC (`WECC`) is a stronger property.
The claims determine, up to constant factors, from which `k` on every graph without a `K₂,ₜ` is `k`-ECC:

* `K₂,ₜ` excluded as a **minor**: order `t` (`threshold_linear`);
* `K₂,ₜ` excluded as a **topological minor**: order `t² / log t` (`threshold_top`).

For `K₂,₄` excluded as a minor there is a small explicit bound: every `k ≥ 7` (`ecc_of_not_K24`).

Not from Kirov–Naimi; see `provenance.md`, `Outerplanar/Wecc/LinearThreshold.md`,
`Outerplanar/Wecc/LogTopological.md` and `Outerplanar/Wecc/VertexRemoval.md`.
Proofs are `sorry` here. **Every definition below is given in full**, and
`thresholds.json` lists no `definition_names`: the comparator checks that the library uses the same definitions,
not only definitions of the same type.
-/

open Finset

universe u

/-! ### Colourings from lists -/

namespace SimpleGraph

/-- A **list assignment** gives each vertex a finite set of allowed colours. -/
abbrev ListAssignment (V : Type u) : Type u := V → Finset ℕ

/-- All lists have exactly `n` colours. -/
def IsNListAssignment {V : Type*} (L : ListAssignment V) (n : ℕ) : Prop := ∀ v, (L v).card = n

/-- The constant list assignment `{0, 1, …, n-1}`. -/
def constList (V : Type u) (n : ℕ) : ListAssignment V := fun _ => range n

/-- Adjacent vertices get distinct colours. -/
def IsProperColoring {V : Type*} (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  ∀ ⦃v w⦄, G.Adj v w → f v ≠ f w

instance instDecidableIsProperColoring {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → ℕ) : Decidable (G.IsProperColoring f) := by
  unfold IsProperColoring; infer_instance

/-- The proper colourings of `G` drawn from the lists `L`. -/
def colorings {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : ListAssignment V) : Finset (V → ℕ) :=
  (Fintype.piFinset L).filter G.IsProperColoring

/-- The number of proper colourings from the lists `L`. -/
def col {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : ListAssignment V) : ℕ := (G.colorings L).card

/-- The number of proper colourings with the colours `0, …, n-1`. -/
def colConst {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : ℕ) : ℕ := G.col (constList V n)

/-- `G` is **`n`-ECC**: lists of size `n` never allow fewer colourings than equal lists. -/
def ECCAt {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : ℕ) : Prop :=
  ∀ L : ListAssignment V, IsNListAssignment L n → G.colConst n ≤ G.col L

end SimpleGraph

/-! ### Weighted colourings -/

namespace Outerplanar

/-- The geometric mean of `v` over `F`, for positive `v`. -/
noncomputable def gmean (F : Finset ℕ) (v : ℕ → ℝ) : ℝ :=
  Real.exp ((F.card : ℝ)⁻¹ * ∑ c ∈ F, Real.log (v c))

namespace Wecc

variable {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]

/-- The number of proper colourings from the lists `L`, each counted with the product of its weights. -/
noncomputable def wZ (L : W → Finset ℕ) (ω : W → ℕ → ℝ) : ℝ :=
  ∑ f ∈ H.colorings L, ∏ v, ω v (f v)

/-- **Weighted `k`-ECC**: for lists of size `k` and positive weights the weighted number of colourings is at
least the number of `k`-colourings times the product over the vertices of the geometric means of the weights. -/
def WECC (k : ℕ) : Prop :=
  ∀ L : W → Finset ℕ, (∀ v, (L v).card = k) → ∀ ω : W → ℕ → ℝ, (∀ v, ∀ c ∈ L v, 0 < ω v c) →
    (H.colConst k : ℝ) * ∏ v, gmean (L v) (ω v) ≤ wZ H L ω

variable {H}

/-- Weighted `k`-ECC implies `k`-ECC. -/
theorem WECC.eccAt {k : ℕ} (h : WECC H k) : H.ECCAt k := sorry

end Wecc

/-! ### Minors, topological minors and classes of graphs -/

section Minors

variable {V : Type}

/-- `H` is a **minor** of `G`: pairwise disjoint nonempty branch sets, each connected in `G` through
its own vertices, with a `G`-edge between the branch sets of adjacent vertices of `H`. -/
def IsMinor {W : Type} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ B : W → Set V, (∀ w, (B w).Nonempty) ∧ (∀ w w', w ≠ w' → ∀ x ∈ B w, x ∉ B w') ∧
    (∀ w, ∀ x ∈ B w, ∀ y ∈ B w, ∃ p : G.Walk x y, ∀ z ∈ p.support, z ∈ B w) ∧
    ∀ w w', H.Adj w w' → ∃ x ∈ B w, ∃ y ∈ B w', G.Adj x y

/-- `H` is a **topological minor** of `G`, that is, `G` contains a subdivision of `H`: distinct branch
vertices `f w` and a path for every edge. A path contains no branch vertex except its ends, and the paths of
different edges meet only in branch vertices. (The paths chosen for the two orientations of an edge may differ;
one of them can be discarded.) -/
def Wecc.Dichotomy.IsTopMinor {W : Type} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ (f : W → V) (p : ∀ w w', H.Adj w w' → G.Walk (f w) (f w')), Function.Injective f ∧
    (∀ w w' h, (p w w' h).IsPath) ∧
    (∀ w w' h u, f u ∈ (p w w' h).support → u = w ∨ u = w') ∧
    ∀ w₁ w₁' h₁ w₂ w₂' h₂, s(w₁, w₁') ≠ s(w₂, w₂') →
      ∀ x ∈ (p w₁ w₁' h₁).support, x ∈ (p w₂ w₂' h₂).support → ∃ u, x = f u

end Minors

/-- All finite graphs of the class `C` are `k`-ECC. -/
def ClassECCAt (C : ∀ {V : Type}, SimpleGraph V → Prop) (k : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    C G → G.ECCAt k

namespace Wecc.Dichotomy

/-- Finite graphs of the class have their finite topological minors in the class. -/
def TopMinorClosed (C : ∀ {V : Type}, SimpleGraph V → Prop) : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W},
    C G → IsTopMinor H G → C H

/-! ### The claims for topological minors -/

/-- **The dichotomy.** A class of finite graphs closed under topological minors is `k`-ECC for all large `k`,
uniformly over the class, if and only if it excludes some `K₂,ₜ` as a topological minor. (For minors this is
`uniform_iff` in `Challenge.lean`.) -/
theorem topMinorClosed_iff {C : ∀ {V : Type}, SimpleGraph V → Prop} (hc : TopMinorClosed C) :
    (∃ k₀, ∀ k ≥ k₀, ClassECCAt C k) ↔
      ∃ t : ℕ, ∀ {V : Type} [Fintype V] {G : SimpleGraph V}, C G →
        ¬ IsTopMinor (completeBipartiteGraph (Fin 2) (Fin t)) G := sorry

/-- **A quadratic threshold.** -/
theorem wecc_of_not_isTopMinor {V : Type} {G : SimpleGraph V} {t : ℕ} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {k : ℕ} (h : ¬ IsTopMinor (completeBipartiteGraph (Fin 2) (Fin t)) G)
    (hk : (2688000000 * (t + 1)) ^ 2 ≤ k) : WECC G k := sorry

/-- **The threshold `t² / log t`**, with an explicit condition. -/
theorem wecc_of_not_isTopMinor_log {k t : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : ¬ IsTopMinor (completeBipartiteGraph (Fin 2) (Fin t)) G)
    (hk : 10 ^ 60 ≤ k) (ht : 4 * 10 ^ 8 * ((t : ℝ) + 1) ^ 2 ≤ k * Real.log k) : WECC G k := sorry

/-- **The order of the threshold for topological minors is `t² / log t`.** All graphs without `K₂,ₜ` as a
topological minor are `k`-ECC for `k ≥ 10 ^ 60 * t ^ 2 / log t`, and no uniform threshold is smaller than
`t ^ 2 / (13000 * log t)`. -/
theorem threshold_top {t : ℕ} (ht : 2 ≤ t) :
    (∀ k : ℕ, 10 ^ 60 * (t : ℝ) ^ 2 / Real.log t ≤ k → ClassECCAt
      (fun G => ¬ IsTopMinor (completeBipartiteGraph (Fin 2) (Fin t)) G) k) ∧
    ∀ K ≥ 1, (∀ k ≥ K, ClassECCAt
      (fun G => ¬ IsTopMinor (completeBipartiteGraph (Fin 2) (Fin t)) G) k) →
        (t : ℝ) ^ 2 / (13000 * Real.log t) ≤ K := sorry

/-! ### The claims for ordinary minors -/

/-- **A linear threshold.** -/
theorem wecc_of_not_minor_linear {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k]
    {G : SimpleGraph V} {t : ℕ} [DecidableRel G.Adj]
    (hG : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G)
    (hk : 10 ^ 13 * ((t : ℝ) + 1) ≤ k) : WECC G k := sorry

/-- **A threshold of order `t log t`**, better than the linear one for moderate `t`. -/
theorem wecc_of_not_minor_explicit {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k]
    {G : SimpleGraph V} {t : ℕ} [DecidableRel G.Adj]
    (hG : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G)
    (hk : 10 ^ 10 * ((t : ℝ) + 1) * (1 + Real.log (t + 1)) ≤ k) : WECC G k := sorry

/-- **The order of the threshold for minors is `t`.** The graphs without a `K₂,ₜ` minor are `k`-ECC for all
`k ≥ 10 ^ 13 * (t + 1)`, and if they are `k`-ECC for all `k ≥ K`, where `K ≥ 1`, then `t ≤ 2 * K + 2`. -/
theorem threshold_linear (t : ℕ) :
    (∀ k ≥ 10 ^ 13 * (t + 1), ClassECCAt
      (fun G => ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G) k) ∧
    ∀ K ≥ 1, (∀ k ≥ K, ClassECCAt
      (fun G => ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G) k) → t ≤ 2 * K + 2 := sorry

end Wecc.Dichotomy

/-! ### Graphs without a `K₂,₄` minor -/

namespace Wecc.VertexRemoval.K24

/-- **Every finite graph without a `K₂,₄` minor is weighted `k`-ECC for every `k ≥ 7`.** -/
theorem wecc_of_not_K24 {k : ℕ} (hk : 7 ≤ k) :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin 4)) G → WECC G k := sorry

/-- **Every finite graph without a `K₂,₄` minor is `k`-ECC for every `k ≥ 7`.** -/
theorem ecc_of_not_K24 {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} (hk : 7 ≤ k)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin 4)) G) : G.ECCAt k := sorry

end Wecc.VertexRemoval.K24

end Outerplanar
