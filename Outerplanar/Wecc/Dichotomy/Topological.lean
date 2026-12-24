/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Main

/-!
# The topological K₂,ₜ obstruction

A subdivision has two hubs and t disjoint connected interiors attached to both.
Conversely, shortening inside each such interior gives the paths of a subdivision.
This description uses just the connectivity and attachment predicates of Minor.Defs.

The necessary direction is unconditional. For sufficiency we isolate the uniform
edge estimate from TopologicalDichotomy.md as an explicit hypothesis. It is proved
in Top/Main.lean, and Top/TopMinor.lean states the result for classes closed under
topological minors. We only need closure under extracting K₂,ₜ from its subdivisions.
-/

namespace Outerplanar.Wecc.Dichotomy

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {t : ℕ}

/-- Disjoint connected sets joining the same two distinct hubs, avoiding both hubs. -/
def HasTopK2t (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ (a b : V) (X : Fin t → Set V), a ≠ b ∧
    (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧
    ∀ i, a ∉ X i ∧ b ∉ X i ∧ IsConn G (X i) ∧ Attached G a (X i) ∧ Attached G b (X i)

/-- Subdivisions supply ordinary minors with singleton hub branch sets. -/
theorem HasTopK2t.isMinor (h : HasTopK2t G t) :
    IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G := by
  obtain ⟨a, b, X, hab, hd, hx⟩ := h
  let L : Fin 2 → Set V := ![{a}, {b}]
  have hL (i : Fin 2) : (L i).Nonempty ∧ IsConn G (L i) := by
    fin_cases i <;> exact ⟨Set.singleton_nonempty _, isConn_singleton G _⟩
  have hLL (i j : Fin 2) (hne : i ≠ j) : Disjoint (L i) (L j) := by
    fin_cases i <;> fin_cases j <;> simp_all [L, eq_comm]
  have hLR (i : Fin 2) (j : Fin t) : Disjoint (L i) (X j) := by
    fin_cases i <;> simp [L, (hx j).1, (hx j).2.1]
  have ha (i : Fin 2) (j : Fin t) : ∃ x ∈ L i, ∃ y ∈ X j, G.Adj x y := by
    fin_cases i
    · exact ⟨a, rfl, (hx j).2.2.2.1⟩
    · exact ⟨b, rfl, (hx j).2.2.2.2⟩
  refine ⟨Sum.elim L X, ?_, ?_, ?_, ?_⟩
  · rintro (i | j)
    · exact (hL i).1
    · exact ⟨_, (hx j).2.2.2.1.choose_spec.1⟩
  · rintro (i | i) (j | j) hne
    · exact Set.disjoint_left.mp (hLL i j (fun e => hne (e ▸ rfl)))
    · exact Set.disjoint_left.mp (hLR i j)
    · exact Set.disjoint_left.mp (hLR j i).symm
    · exact Set.disjoint_left.mp (hd i j (fun e => hne (e ▸ rfl)))
  · rintro (i | j) x hx' y hy
    · exact (hL i).2.walk hx' hy
    · exact (hx j).2.2.1.walk hx' hy
  · rintro (i | i) (j | j) hadj
    · simp at hadj
    · exact ha i j
    · obtain ⟨x, hx', y, hy, hxy⟩ := ha j i
      exact ⟨y, hy, x, hx', hxy.symm⟩
    · simp at hadj

/-- The graph itself supplies a certificate, using singleton interiors. -/
theorem hasTopK2t_self (t : ℕ) :
    HasTopK2t (completeBipartiteGraph (Fin 2) (Fin t)) t := by
  refine ⟨.inl 0, .inl 1, fun i => {.inr i}, by simp, ?_, ?_⟩
  · intro i j h
    simp [h]
  · intro i
    exact ⟨by simp, by simp, isConn_singleton _ _, ⟨_, rfl, by simp⟩, ⟨_, rfl, by simp⟩⟩

/-- In particular, a uniform degree bound implies a uniform topological exclusion. -/
theorem HasTopK2t.exists_degree_ge [Fintype V] [DecidableRel G.Adj] (h : HasTopK2t G t) :
    ∃ v, t ≤ G.degree v := by
  obtain ⟨a, b, X, _, hd, hx⟩ := h
  choose f hf using fun i => (hx i).2.2.2.1
  let g : Fin t → ↥(G.neighborFinset a) := fun i => ⟨f i, by simp [(hf i).2]⟩
  have hg : Function.Injective g := by
    intro i j he
    by_contra hne
    have eq : f i = f j := congrArg Subtype.val he
    exact Set.disjoint_left.mp (hd i j hne) (hf i).1 (eq.symm ▸ (hf j).1)
  exact ⟨a, by simpa only [Fintype.card_fin, Fintype.card_coe, card_neighborFinset_eq_degree] using
    Fintype.card_le_of_injective g hg⟩

/-- The only closure property used in the obstruction argument. -/
def ExtractsK2t (C : ∀ {V : Type}, SimpleGraph V → Prop) : Prop :=
  ∀ {V : Type} [Fintype V] {G : SimpleGraph V} {t : ℕ}, C G → HasTopK2t G t →
    C (completeBipartiteGraph (Fin 2) (Fin t))

/-- The same width works throughout the class. -/
def ExcludesTopK2t (C : ∀ {V : Type}, SimpleGraph V → Prop) : Prop :=
  ∃ t : ℕ, ∀ {V : Type} [Fintype V] {G : SimpleGraph V}, C G → ¬ HasTopK2t G t

variable {C : ∀ {V : Type}, SimpleGraph V → Prop}

theorem extractsK2t_of_minorClosed (hc : FiniteMinorClosed C) : ExtractsK2t C :=
  fun hG h => hc hG h.isMinor

/-- For these classes, excluding subdivisions amounts to missing just one graph. -/
theorem excludesTopK2t_iff (hc : ExtractsK2t C) :
    ExcludesTopK2t C ↔ ∃ t : ℕ, ¬ C (completeBipartiteGraph (Fin 2) (Fin t)) := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, fun h => ht h (hasTopK2t_self t)⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, fun hG h => ht (hc hG h)⟩

theorem excludesTopK2t_of_classECCAt (hc : ExtractsK2t C) {k : ℕ}
    (hk : 2 ≤ k) (he : ClassECCAt C k) : ExcludesTopK2t C := by
  obtain ⟨t, ht⟩ := exists_not_eccAt_K2t hk
  exact ⟨t, fun hG h => ht (he _ (hc hG h))⟩

/-- The analytic target in TopologicalDichotomy.md. Proved as `topEdgeEstimate` in Top/Main.lean. -/
def TopEdgeEstimate : Prop :=
  ∀ t : ℕ, ∃ B : ℝ, 1 ≤ B ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj],
    ¬ HasTopK2t G t → ∀ {k : ℕ} [NeZero k], (336 * B) ^ 2 ≤ k →
    ∀ E, Orients G E → EdgeEstimate E k B

/-- The sufficient direction requires no closure assumption on the class. -/
theorem eventual_wecc_of_excludesTopK2t (h : TopEdgeEstimate) (he : ExcludesTopK2t C) :
    ∃ k₀, ∀ k ≥ k₀, ClassWECCAt C k := by
  obtain ⟨t, ht⟩ := he
  obtain ⟨B, hB, hE⟩ := h t
  obtain ⟨n, hn⟩ := exists_nat_gt ((336 * B) ^ 2)
  refine ⟨n + 1, ?_⟩
  intro k hk V _ _ G _ hG
  have : NeZero k := ⟨by omega⟩
  have hk' : (336 * B) ^ 2 ≤ k := hn.le.trans (by exact_mod_cast (show n ≤ k by omega))
  exact wecc_of_forall_edgeEstimate hB hk' (hE (ht hG) hk')

/-- The topological classification, conditional on the uniform cavity estimate. -/
theorem top_uniform_tfae_of_edgeEstimate (hc : ExtractsK2t C) (h : TopEdgeEstimate) :
    List.TFAE [∃ k₀, ∀ k ≥ k₀, ClassECCAt C k, ∃ k ≥ 2, ClassECCAt C k, ExcludesTopK2t C,
      ∃ k₀, ∀ k ≥ k₀, ClassWECCAt C k] := by
  tfae_have 1 → 2 := fun ⟨k₀, h⟩ => ⟨max 2 k₀, le_max_left _ _, h _ (le_max_right _ _)⟩
  tfae_have 2 → 3 := fun ⟨_, hk, he⟩ => excludesTopK2t_of_classECCAt hc hk he
  tfae_have 3 → 4 := eventual_wecc_of_excludesTopK2t h
  tfae_have 4 → 1 := fun ⟨k₀, h⟩ => ⟨k₀, fun k hk _ _ _ G _ hG => (h k hk G hG).eccAt⟩
  tfae_finish

end Outerplanar.Wecc.Dichotomy

#print axioms Outerplanar.Wecc.Dichotomy.excludesTopK2t_of_classECCAt
#print axioms Outerplanar.Wecc.Dichotomy.top_uniform_tfae_of_edgeEstimate
