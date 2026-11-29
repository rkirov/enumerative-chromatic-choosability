/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Minors, restricted graphs and Theta certificates

* `IsMinor H G`: `H` is a minor of `G`, by branch sets;
* `restrict G U`: the graph on `V` keeping the edges of `G` with both ends in `U`;
* `IsConn H X`: any two points of `X` are joined by a walk of `H` inside `X`;
* `Theta H`: two hub vertices `a ≠ b` and three pairwise disjoint connected sets avoiding them,
  each containing a neighbour of `a` and a neighbour of `b`;
* `theta_isMinor`: a Theta certificate gives a `K₂,₃` minor;
* `IsMinor.of_restrict`: a minor of `restrict G U` is a minor of `G`.

## Provenance

Paper proof: `ai_research_notes/k23free/FABLE_EXISTENCE_IDEAS.md`, §1 (Fable subagent, refereed by
Claude, 2026-11-29).

Formalized by Claude.
-/

namespace Outerplanar

open SimpleGraph

variable {V : Type}

/-- `H` is a minor of `G`: pairwise disjoint nonempty branch sets, each connected in `G` through
its own vertices, with a `G`-edge between the branch sets of adjacent vertices of `H`. -/
def IsMinor {W : Type} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ B : W → Set V, (∀ w, (B w).Nonempty) ∧ (∀ w w', w ≠ w' → ∀ x ∈ B w, x ∉ B w') ∧
    (∀ w, ∀ x ∈ B w, ∀ y ∈ B w, ∃ p : G.Walk x y, ∀ z ∈ p.support, z ∈ B w) ∧
    ∀ w w', H.Adj w w' → ∃ x ∈ B w, ∃ y ∈ B w', G.Adj x y

/-- `G` restricted to `U`: the edges of `G` with both ends in `U`, on the same vertex type. -/
def restrict (G : SimpleGraph V) (U : Set V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ U ∧ y ∈ U
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

theorem restrict_adj {G : SimpleGraph V} {U : Set V} {x y : V} :
    (restrict G U).Adj x y ↔ G.Adj x y ∧ x ∈ U ∧ y ∈ U := Iff.rfl

theorem restrict_le (G : SimpleGraph V) (U : Set V) : restrict G U ≤ G :=
  fun _ _ h => h.1

/-- One step inside `T`: an edge of `H` whose far end is in `T`. -/
def Step (H : SimpleGraph V) (T : Set V) (p q : V) : Prop := H.Adj p q ∧ q ∈ T

/-- `X` is connected in `H`: any two of its points are joined by steps inside `X`. -/
def IsConn (H : SimpleGraph V) (X : Set V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, Relation.ReflTransGen (Step H X) x y

/-- `a` has a neighbour in `X`. -/
def Attached (H : SimpleGraph V) (a : V) (X : Set V) : Prop := ∃ x ∈ X, H.Adj a x

/-- **A Theta certificate**: hubs `a ≠ b` and three pairwise disjoint connected sets avoiding the
hubs, each attached to both hubs. -/
def Theta (H : SimpleGraph V) : Prop :=
  ∃ (a b : V) (X₁ X₂ X₃ : Set V), a ≠ b ∧
    Disjoint X₁ X₂ ∧ Disjoint X₁ X₃ ∧ Disjoint X₂ X₃ ∧
    a ∉ X₁ ∧ a ∉ X₂ ∧ a ∉ X₃ ∧ b ∉ X₁ ∧ b ∉ X₂ ∧ b ∉ X₃ ∧
    IsConn H X₁ ∧ IsConn H X₂ ∧ IsConn H X₃ ∧
    Attached H a X₁ ∧ Attached H a X₂ ∧ Attached H a X₃ ∧
    Attached H b X₁ ∧ Attached H b X₂ ∧ Attached H b X₃

/-- Steps inside `X` from a point of `X` give a walk inside `X`. -/
theorem exists_walk_of_reflTransGen {H : SimpleGraph V} {X : Set V} {x y : V}
    (h : Relation.ReflTransGen (Step H X) x y) (hx : x ∈ X) :
    ∃ p : H.Walk x y, ∀ z ∈ p.support, z ∈ X := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨Walk.nil, by simpa using hx⟩
  | head hab _ ih =>
    obtain ⟨p, hp⟩ := ih hab.2
    refine ⟨Walk.cons hab.1 p, ?_⟩
    intro z hz
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hx
    · exact hp z hz

theorem IsConn.walk {H : SimpleGraph V} {X : Set V} (hX : IsConn H X) {x y : V} (hx : x ∈ X)
    (hy : y ∈ X) : ∃ p : H.Walk x y, ∀ z ∈ p.support, z ∈ X :=
  exists_walk_of_reflTransGen (hX x hx y hy) hx

theorem isConn_singleton (H : SimpleGraph V) (a : V) : IsConn H {a} := by
  intro x hx y hy
  rw [Set.mem_singleton_iff] at hx hy
  subst hx hy
  exact Relation.ReflTransGen.refl

/-- **A Theta certificate gives a `K₂,₃` minor**, with branch sets `{a}`, `{b}`, `X₁`, `X₂`,
`X₃`. -/
theorem theta_isMinor {H : SimpleGraph V} (h : Theta H) :
    IsMinor (completeBipartiteGraph (Fin 2) (Fin 3)) H := by
  obtain ⟨a, b, X₁, X₂, X₃, hab, d12, d13, d23, ha1, ha2, ha3, hb1, hb2, hb3, c1, c2, c3,
    ta1, ta2, ta3, tb1, tb2, tb3⟩ := h
  let L : Fin 2 → Set V := ![{a}, {b}]
  let R : Fin 3 → Set V := ![X₁, X₂, X₃]
  have hL : ∀ i, IsConn H (L i) := by
    intro i; fin_cases i <;> exact isConn_singleton H _
  have hR : ∀ i, IsConn H (R i) := by
    intro i; fin_cases i
    exacts [c1, c2, c3]
  have hLne : ∀ i, (L i).Nonempty := by
    intro i; fin_cases i <;> exact Set.singleton_nonempty _
  have hRne : ∀ i, (R i).Nonempty := by
    intro i; fin_cases i
    exacts [⟨_, ta1.choose_spec.1⟩, ⟨_, ta2.choose_spec.1⟩, ⟨_, ta3.choose_spec.1⟩]
  have hLR : ∀ i j, Disjoint (L i) (R j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [L, R, *]
  have hLL : ∀ i j, i ≠ j → Disjoint (L i) (L j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [L, R, eq_comm]
  have hRR : ∀ i j, i ≠ j → Disjoint (R i) (R j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [L, R, disjoint_comm]
  have hatt : ∀ i j, ∃ x ∈ L i, ∃ y ∈ R j, H.Adj x y := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact ⟨a, rfl, ta1⟩ | exact ⟨a, rfl, ta2⟩ | exact ⟨a, rfl, ta3⟩
      | exact ⟨b, rfl, tb1⟩ | exact ⟨b, rfl, tb2⟩ | exact ⟨b, rfl, tb3⟩
  refine ⟨Sum.elim L R, ?_, ?_, ?_, ?_⟩
  · rintro (i | i)
    exacts [hLne i, hRne i]
  · rintro (i | i) (j | j) hne
    · exact Set.disjoint_left.mp (hLL i j (fun e => hne (e ▸ rfl)))
    · exact Set.disjoint_left.mp (hLR i j)
    · exact Set.disjoint_left.mp (hLR j i).symm
    · exact Set.disjoint_left.mp (hRR i j (fun e => hne (e ▸ rfl)))
  · rintro (i | i) x hx y hy
    exacts [(hL i).walk hx hy, (hR i).walk hx hy]
  · rintro (i | i) (j | j) hadj
    · simp at hadj
    · exact hatt i j
    · obtain ⟨x, hx, y, hy, hxy⟩ := hatt j i
      exact ⟨y, hy, x, hx, hxy.symm⟩
    · simp at hadj

/-- **A minor of `restrict G U` is a minor of `G`.** -/
theorem IsMinor.of_restrict {W : Type} {K : SimpleGraph W} {G : SimpleGraph V} {U : Set V}
    (h : IsMinor K (restrict G U)) : IsMinor K G := by
  obtain ⟨B, hne, hdisj, hconn, hadj⟩ := h
  refine ⟨B, hne, hdisj, ?_, ?_⟩
  · intro w x hx y hy
    obtain ⟨p, hp⟩ := hconn w x hx y hy
    refine ⟨p.mapLe (restrict_le G U), ?_⟩
    rw [Walk.support_mapLe_eq_support]
    exact hp
  · intro w w' h
    obtain ⟨x, hx, y, hy, hxy⟩ := hadj w w' h
    exact ⟨x, hx, y, hy, hxy.1⟩

end Outerplanar
