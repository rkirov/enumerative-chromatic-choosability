/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.ChainP1Loops

/-!
# Theorem CH₁ for small `k`: covering the enumeration piecewise

`Cov k ts left pre D`: every structure `pre ++ st` with `st` from `gen ts left` that passes the
budget test and is not the loops lies in `D`. `cov_split` splits on the multiplicity of the first
type, so the kernel only ever evaluates small pieces of the enumeration (the whole of `genF k`
does not fit in memory for `k ≥ 7`).

## Provenance

A device of this formalization of Proposition P1c (`ai_research_notes/k24free/FABLE_CHAINS.md`,
Lemma D, §2.2; refereed CORRECT in `ai_research_notes/k24free/REFEREE_CHAINS.md`).

Formalized by Claude.
-/

namespace Outerplanar.Wecc

/-- The structures to certify: the budget test, and not the loops. -/
def okSt (k : ℕ) (st : SType) : Bool :=
  decide (nS (Est st) (Nst st) + nF (Est st) (Nst st) ≤ k) && decide (st ≠ allLoops k)

/-- The structures `pre ++ st`, `st ∈ gen ts left`, to certify are in `D`. -/
def Cov (k : ℕ) (ts : List (ℕ × Bool × Bool)) (left : ℕ) (pre : SType) (D : List SType) :
    Prop :=
  ∀ st ∈ gen ts left, okSt k (pre ++ st) = true → pre ++ st ∈ D

instance (k : ℕ) (ts : List (ℕ × Bool × Bool)) (left : ℕ) (pre : SType) (D : List SType) :
    Decidable (Cov k ts left pre D) := by unfold Cov; infer_instance

theorem cov_mono {k : ℕ} {ts : List (ℕ × Bool × Bool)} {left : ℕ} {pre : SType}
    {D D' : List SType} (hD : ∀ x ∈ D, x ∈ D') (h : Cov k ts left pre D) :
    Cov k ts left pre D' :=
  fun st hst hok => hD _ (h st hst hok)

/-- **Splitting on the first type.** -/
theorem cov_split {k i left : ℕ} {pre : SType} {D : List SType} (t : ℕ × Bool × Bool)
    (ht : (TyL k).drop i = t :: (TyL k).drop (i + 1))
    (h : ∀ j, j < left / tySize t + 1 → Cov k ((TyL k).drop (i + 1)) (left - j * tySize t)
      (if j = 0 then pre else pre ++ [(t, j)]) D) :
    Cov k ((TyL k).drop i) left pre D := by
  intro st hst hok
  rw [ht] at hst
  simp only [gen, List.mem_flatMap, List.mem_range, List.mem_map] at hst
  obtain ⟨j, hj, st', hst', rfl⟩ := hst
  have hc := h j hj st' hst'
  by_cases h0 : j = 0
  · simp only [h0, ↓reduceIte] at hc hok ⊢
    exact hc hok
  · simp only [h0, ↓reduceIte, List.append_assoc, List.singleton_append] at hc hok ⊢
    exact hc hok

/-- The whole enumeration is covered. -/
theorem mem_of_cov {k : ℕ} {D : List SType} (h : Cov k ((TyL k).drop 0) k [] D) {st : SType}
    (hst : st ∈ genF k) (hl : st ≠ allLoops k) : st ∈ D := by
  unfold genF at hst
  rw [List.mem_filter] at hst
  have := h st (by simpa using hst.1) (by simp only [okSt, List.nil_append]; simpa [hl] using hst.2)
  simpa using this

end Outerplanar.Wecc
