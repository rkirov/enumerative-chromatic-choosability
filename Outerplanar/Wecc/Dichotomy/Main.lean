/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Minor.ECCObstruction
import Outerplanar.Wecc.Dichotomy.Cavity
import Outerplanar.Wecc.Dichotomy.Decomp.Main

/-!
# The minor-closed ECC dichotomy

* `wecc_of_not_K2t`: a finite graph without a `K₂,ₜ` minor is weighted `k`-ECC for every
  `k ≥ dichK t`, an explicit polynomial in `t`.
* `uniform_iff`: a minor-closed class of finite graphs is `k`-ECC for all large `k`, with one
  threshold for the whole class, if and only if it excludes some `K₂,ₜ` as a minor.
* `uniform_tfae`: the same for weighted `k`-ECC, and `k`-ECC at a single `k ≥ 2` already suffices.

The threshold is far from sharp, and nothing is said about small `k`. `Top/TopMinor.lean` proves the same
with a threshold quadratic in `t` (`wecc_of_not_isMinor`), by a different argument. `ClassECCAt` quantifies over
graphs on vertex types in `Type`, which is no restriction for finite graphs.

## Provenance

The dichotomy and the plan of the proof are from `Outerplanar/Wecc/MinorDichotomy.md` (Codex, 2026
AI research collaboration on this repository). Necessity is `Outerplanar/Minor/ECCObstruction.lean`,
which rests on Kaul et al., Lemma 11 (arXiv:2207.04831). The decomposition used here is the one of
`Decomp/Main.lean`, not §2 of the note. Formalized by Claude.
-/

namespace Outerplanar.Wecc.Dichotomy

open SimpleGraph

/-- The threshold for graphs without a `K₂,ₜ` minor. -/
def dichK (t : ℕ) : ℕ :=
  (21504 * (6 * decB t ^ 2 + 1) * (8 * decB t ^ 3 * decP t + 4 * decB t + 1)) ^ 2

/-- **Weighted `k`-ECC for graphs without a `K₂,ₜ` minor**, for every `k ≥ dichK t`. -/
theorem wecc_of_not_K2t {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {t k : ℕ} (h : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G)
    (hk : dichK t ≤ k) : WECC G k := by
  obtain ⟨T, hT⟩ := exists_treeDec_all G h
  exact wecc_of_treeDec T hT hk

/-- **`k`-ECC for graphs without a `K₂,ₜ` minor**, for every `k ≥ dichK t`. -/
theorem ecc_of_not_K2t {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {t k : ℕ} (h : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G)
    (hk : dichK t ≤ k) : G.ECCAt k :=
  (wecc_of_not_K2t h hk).eccAt

/-- One list size at which every finite member of a class is weighted `k`-ECC. -/
def ClassWECCAt (C : ∀ {V : Type}, SimpleGraph V → Prop) (k : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    C G → WECC G k

/-- The class has no finite member with a `K₂,ₜ` minor, for some `t`. -/
def ExcludesK2t (C : ∀ {V : Type}, SimpleGraph V → Prop) : Prop :=
  ∃ t : ℕ, ∀ {V : Type} [Fintype V] {G : SimpleGraph V}, C G →
    ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G

variable {C : ∀ {V : Type}, SimpleGraph V → Prop}

/-- **The minor-closed ECC dichotomy**, with its weighted form. For a minor-closed class of finite
graphs the following are equivalent: it is `k`-ECC for all large `k`; it is `k`-ECC for one `k ≥ 2`
(best possible, `eccAt_one`);
it excludes some `K₂,ₜ`; it is weighted `k`-ECC for all large `k`. -/
theorem uniform_tfae (hc : FiniteMinorClosed C) :
    List.TFAE [∃ k₀, ∀ k ≥ k₀, ClassECCAt C k, ∃ k ≥ 2, ClassECCAt C k, ExcludesK2t C,
      ∃ k₀, ∀ k ≥ k₀, ClassWECCAt C k] := by
  tfae_have 1 → 2 := fun ⟨k₀, h⟩ => ⟨max 2 k₀, le_max_left _ _, h _ (le_max_right _ _)⟩
  tfae_have 2 → 3 := fun ⟨_, hk, h⟩ => exists_excludes_K2t_of_classECCAt hc hk h
  tfae_have 3 → 4 := fun ⟨t, h⟩ => ⟨dichK t, fun _ hk _ _ _ _ _ hG => wecc_of_not_K2t (h hG) hk⟩
  tfae_have 4 → 1 := fun ⟨k₀, h⟩ => ⟨k₀, fun k hk _ _ _ G _ hG => (h k hk G hG).eccAt⟩
  tfae_finish

/-- **The minor-closed ECC dichotomy.** A minor-closed class of finite graphs is `k`-ECC for all
large `k`, uniformly over the class, if and only if it excludes some `K₂,ₜ` as a minor. -/
theorem uniform_iff (hc : FiniteMinorClosed C) :
    (∃ k₀, ∀ k ≥ k₀, ClassECCAt C k) ↔
      ∃ t : ℕ, ∀ {V : Type} [Fintype V] {G : SimpleGraph V}, C G →
        ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G :=
  (uniform_tfae hc).out 1 3

end Outerplanar.Wecc.Dichotomy

#print axioms Outerplanar.Wecc.Dichotomy.wecc_of_not_K2t
#print axioms Outerplanar.Wecc.Dichotomy.uniform_tfae
#print axioms Outerplanar.Wecc.Dichotomy.uniform_iff
