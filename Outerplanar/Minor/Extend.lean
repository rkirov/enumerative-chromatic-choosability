/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Dissection

/-!
# A polygon dissection extended by an ear on its closing edge

For a graph `H₀` on `Fin n` and `m ≥ 1`, `extH H₀ m` is the graph on `Fin (n + m)` with the
edges of `H₀` on the first `n` labels, the path `n - 1, n, …, n + m - 1` and the closing edge
`(0, n + m - 1)`. The old closing edge `(0, n - 1)` becomes a chord.

* `extH_diss`: if `H₀` is a polygon dissection, so is `extH H₀ m` (no new label carries a chord,
  and nothing with a label `≥ n` crosses the old closing edge);
* `extψ ψ₀ y`: the labelling `ψ₀` of the polygon followed by the labelling `y` of the ear;
* `extH_adj_iff`: if a graph `G₁` sees `ψ₀` as `H₀`, `y` as a path, and `y` attached exactly at
  `ψ₀ (n - 1)` (first vertex) and `ψ₀ 0` (last vertex), then `G₁` sees `extψ ψ₀ y` as
  `extH H₀ m`.

## Provenance

Paper proof: `ai_research_notes/k23free/FABLE_EXISTENCE_IDEAS.md`, §4, item 4 (Fable subagent,
refereed by Claude, 2026-11-29).

Formalized by Claude.
-/

namespace Outerplanar

open SimpleGraph

variable {V : Type} {n m : ℕ}

/-- The edges of `extH` in one direction: old edges, the ear path, the new closing edge. -/
def extRel (H₀ : SimpleGraph (Fin n)) (m : ℕ) (p q : Fin (n + m)) : Prop :=
  (∃ hp : p.val < n, ∃ hq : q.val < n, H₀.Adj ⟨p.val, hp⟩ ⟨q.val, hq⟩) ∨
    (p.val + 1 = q.val ∧ n ≤ q.val) ∨ (p.val = 0 ∧ q.val + 1 = n + m)

/-- **The polygon `H₀` extended by an ear of `m` vertices on its closing edge.** -/
def extH (H₀ : SimpleGraph (Fin n)) (m : ℕ) : SimpleGraph (Fin (n + m)) :=
  SimpleGraph.fromRel (extRel H₀ m)

theorem extH_adj {H₀ : SimpleGraph (Fin n)} {p q : Fin (n + m)} :
    (extH H₀ m).Adj p q ↔ p ≠ q ∧ (extRel H₀ m p q ∨ extRel H₀ m q p) :=
  fromRel_adj _ _ _

/-- An edge `p < q` of `extH` is old, a step of the ear, or the new closing edge. -/
theorem extH_adj_lt {H₀ : SimpleGraph (Fin n)} {p q : Fin (n + m)} (hpq : p.val < q.val)
    (h : (extH H₀ m).Adj p q) :
    (∃ hp : p.val < n, ∃ hq : q.val < n, H₀.Adj ⟨p.val, hp⟩ ⟨q.val, hq⟩) ∨
      q.val = p.val + 1 ∨ (p.val = 0 ∧ q.val + 1 = n + m) := by
  rcases (extH_adj.mp h).2 with (h | ⟨h1, -⟩ | h) | (⟨hq, hp, h⟩ | ⟨h1, -⟩ | ⟨h1, -⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inl h1.symm)
  · exact Or.inr (Or.inr h)
  · exact Or.inl ⟨hp, hq, h.symm⟩
  · omega
  · omega

/-- **The extension of a polygon dissection is a polygon dissection.** -/
theorem extH_diss {H₀ : SimpleGraph (Fin n)} (hd : IsDissection H₀) :
    IsDissection (extH H₀ m) := by
  refine ⟨fun i j hij => ?_, fun i j hi hj hij => ?_, fun a b c d hab hbc hcd hac hbd => ?_⟩
  · refine extH_adj.mpr ⟨fun e => by rw [e] at hij; omega, Or.inl ?_⟩
    by_cases hj : j.val < n
    · exact Or.inl ⟨by omega, hj, hd.1 _ _ hij⟩
    · exact Or.inr (Or.inl ⟨hij, by omega⟩)
  · exact extH_adj.mpr ⟨hij, Or.inl (Or.inr (Or.inr ⟨hi, hj⟩))⟩
  · have h1 : a.val < b.val := hab
    have h2 : b.val < c.val := hbc
    have h3 : c.val < d.val := hcd
    have hd' := d.isLt
    rcases extH_adj_lt (by omega) hac with ⟨ha, hc, hac'⟩ | e | ⟨-, e⟩
    · rcases extH_adj_lt (by omega) hbd with ⟨hb, hd'', hbd'⟩ | e | ⟨e, -⟩
      · exact hd.2.2 ⟨a.val, ha⟩ ⟨b.val, hb⟩ ⟨c.val, hc⟩ ⟨d.val, hd''⟩ h1 h2 h3 hac' hbd'
      · omega
      · omega
    · omega
    · omega

/-- The labelling of the extended polygon: `ψ₀` on the first `n` labels, then the ear `y`. -/
def extψ (ψ₀ : Fin n → V) (y : Fin m → V) (p : Fin (n + m)) : V :=
  if h : p.val < n then ψ₀ ⟨p.val, h⟩ else y ⟨p.val - n, by omega⟩

theorem extψ_lt (ψ₀ : Fin n → V) (y : Fin m → V) {p : Fin (n + m)} (h : p.val < n) :
    extψ ψ₀ y p = ψ₀ ⟨p.val, h⟩ := by simp only [extψ, h, ↓reduceDIte]

theorem extψ_ge (ψ₀ : Fin n → V) (y : Fin m → V) {p : Fin (n + m)} (h : ¬ p.val < n) :
    extψ ψ₀ y p = y ⟨p.val - n, by omega⟩ := by simp only [extψ, h, ↓reduceDIte]

/-- The labelling of the extended polygon is injective. -/
theorem extψ_injective {ψ₀ : Fin n → V} {y : Fin m → V} (h₀ : Function.Injective ψ₀)
    (hy : Function.Injective y) (hdisj : ∀ p j, ψ₀ p ≠ y j) :
    Function.Injective (extψ ψ₀ y) := by
  intro p q e
  by_cases hp : p.val < n <;> by_cases hq : q.val < n
  · rw [extψ_lt _ _ hp, extψ_lt _ _ hq] at e
    have := congrArg Fin.val (h₀ e)
    exact Fin.ext this
  · rw [extψ_lt _ _ hp, extψ_ge _ _ hq] at e
    exact absurd e (hdisj _ _)
  · rw [extψ_ge _ _ hp, extψ_lt _ _ hq] at e
    exact absurd e.symm (hdisj _ _)
  · rw [extψ_ge _ _ hp, extψ_ge _ _ hq] at e
    have := congrArg Fin.val (hy e)
    simp only at this
    exact Fin.ext (by omega)

/-- **The adjacency of the extended polygon.** If `G₁` sees `ψ₀` as `H₀`, the ear `y` as a path,
and the ear attached at `ψ₀ (n - 1)` (by `y 0`) and at `ψ₀ 0` (by `y (m - 1)`) only, then `G₁`
sees `extψ ψ₀ y` as `extH H₀ m`. -/
theorem extH_adj_iff {G₁ : SimpleGraph V} {H₀ : SimpleGraph (Fin n)} {ψ₀ : Fin n → V}
    {y : Fin m → V} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (h00 : ∀ p q, G₁.Adj (ψ₀ p) (ψ₀ q) ↔ H₀.Adj p q)
    (h10 : ∀ j p, G₁.Adj (y j) (ψ₀ p) ↔
      (j.val = 0 ∧ p.val + 1 = n) ∨ (j.val + 1 = m ∧ p.val = 0))
    (h11 : ∀ j j', G₁.Adj (y j) (y j') ↔ j.val + 1 = j'.val ∨ j'.val + 1 = j.val)
    (p q : Fin (n + m)) : (extH H₀ m).Adj p q ↔ G₁.Adj (extψ ψ₀ y p) (extψ ψ₀ y q) := by
  have hpl := p.isLt
  have hql := q.isLt
  rw [extH_adj, extRel, extRel, Ne, Fin.ext_iff]
  by_cases hp : p.val < n <;> by_cases hq : q.val < n
  · rw [extψ_lt _ _ hp, extψ_lt _ _ hq, h00]
    constructor
    · rintro ⟨-, (⟨_, _, h⟩ | ⟨-, h⟩ | ⟨-, h⟩) | (⟨_, _, h⟩ | ⟨-, h⟩ | ⟨-, h⟩)⟩
      · exact h
      · omega
      · omega
      · exact h.symm
      · omega
      · omega
    · intro h
      refine ⟨fun e => h.ne (Fin.ext e), Or.inl (Or.inl ⟨hp, hq, h⟩)⟩
  · rw [extψ_lt _ _ hp, extψ_ge _ _ hq, G₁.adj_comm, h10]
    simp only [hq, hp, exists_false, false_or, IsEmpty.exists_iff]
    omega
  · rw [extψ_ge _ _ hp, extψ_lt _ _ hq, h10]
    simp only [hq, hp, exists_false, false_or, IsEmpty.exists_iff]
    omega
  · rw [extψ_ge _ _ hp, extψ_ge _ _ hq, h11]
    simp only [hq, hp, false_or, IsEmpty.exists_iff]
    omega

end Outerplanar
