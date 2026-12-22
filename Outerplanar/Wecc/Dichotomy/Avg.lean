/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# Averages over configurations with pinned coordinates

A configuration is a function `x : V → Fin k`; all averages are taken over the independent uniform
measure, written with `𝔼`. Functions of a subset of the coordinates are represented as functions
of the whole configuration, and the conditional average given the coordinates in `S` is

  `condE S f x = 𝔼 y, f (S.piecewise x y)`,

again a function of the whole configuration. The main facts are

* `condE_condE`: `condE S (condE T f) = condE (S ∩ T) f` (product averaging);
* `expect_coord`, `expect_coord₂`: one- and two-coordinate marginals of the uniform measure;
* `condE_le_of_coord`: a bound for one free coordinate bounds the conditional average.

## Provenance

Notation of `Outerplanar/Wecc/MinorDichotomy.md`, §3 (refereed in
`ai_research_notes/REFEREE_MINOR_DICHOTOMY.md`). Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k]

/-- The average of `f` over the coordinates outside `S`, those in `S` being pinned to `x`. -/
noncomputable def condE (S : Finset V) (f : (V → Fin k) → ℝ) (x : V → Fin k) : ℝ :=
  𝔼 y, f (S.piecewise x y)

theorem avg_const (c : ℝ) : 𝔼 _x : V → Fin k, c = c := Fintype.expect_const c

/-- Exchanging the coordinates outside `T` between two independent configurations. -/
theorem expect_swap (T : Finset V) (g : (V → Fin k) → (V → Fin k) → ℝ) :
    𝔼 y, 𝔼 z, g (T.piecewise y z) (T.piecewise z y) = 𝔼 y, 𝔼 z, g y z := by
  rw [← Finset.expect_product' univ univ (fun y z => g (T.piecewise y z) (T.piecewise z y)),
    ← Finset.expect_product' univ univ g]
  refine Finset.expect_nbij' (fun p => (T.piecewise p.1 p.2, T.piecewise p.2 p.1))
    (fun p => (T.piecewise p.1 p.2, T.piecewise p.2 p.1)) (by simp) (by simp) ?_ ?_ (by simp)
  all_goals
    rintro ⟨y, z⟩ _
    ext v <;> by_cases h : v ∈ T <;> simp [h]

/-- The mixture of two independent uniform configurations is uniform. -/
theorem expect_mix (T : Finset V) (h : (V → Fin k) → ℝ) :
    𝔼 y, 𝔼 z, h (T.piecewise y z) = 𝔼 y, h y := by
  rw [expect_swap T (fun y _ => h y)]
  simp

theorem condE_condE (S T : Finset V) (f : (V → Fin k) → ℝ) :
    condE S (condE T f) = condE (S ∩ T) f := by
  funext x
  unfold condE
  rw [← expect_mix T (fun w => f ((S ∩ T).piecewise x w))]
  refine Finset.expect_congr rfl fun y _ => Finset.expect_congr rfl fun z _ => ?_
  congr 1
  funext v
  by_cases h1 : v ∈ S <;> by_cases h2 : v ∈ T <;> simp [h1, h2]

theorem condE_empty (f : (V → Fin k) → ℝ) (x : V → Fin k) : condE ∅ f x = 𝔼 y, f y := by
  simp [condE]

theorem condE_univ (f : (V → Fin k) → ℝ) : condE univ f = f := by
  funext x; simp [condE]

theorem condE_mono {S : Finset V} {f g : (V → Fin k) → ℝ} (h : ∀ x, f x ≤ g x) (x : V → Fin k) :
    condE S f x ≤ condE S g x :=
  Finset.expect_le_expect fun _ _ => h _

theorem condE_const (S : Finset V) (c : ℝ) (x : V → Fin k) : condE S (fun _ => c) x = c :=
  avg_const c

theorem condE_add (S : Finset V) (f g : (V → Fin k) → ℝ) (x : V → Fin k) :
    condE S (fun y => f y + g y) x = condE S f x + condE S g x :=
  Finset.expect_add_distrib _ _ _

theorem condE_sub (S : Finset V) (f g : (V → Fin k) → ℝ) (x : V → Fin k) :
    condE S (fun y => f y - g y) x = condE S f x - condE S g x :=
  Finset.expect_sub_distrib _ _ _

theorem condE_const_mul (S : Finset V) (c : ℝ) (f : (V → Fin k) → ℝ) (x : V → Fin k) :
    condE S (fun y => c * f y) x = c * condE S f x :=
  (Finset.mul_expect _ _ _).symm

theorem abs_condE_le (S : Finset V) (f : (V → Fin k) → ℝ) (x : V → Fin k) :
    |condE S f x| ≤ condE S (fun y => |f y|) x :=
  Finset.abs_expect_le _ _

/-- A single coordinate of a uniform configuration is uniform. -/
theorem expect_coord (v : V) (φ : Fin k → ℝ) : 𝔼 x : V → Fin k, φ (x v) = 𝔼 i, φ i := by
  classical
  rw [Fintype.expect_equiv (Equiv.funSplitAt v (Fin k)) (fun x => φ (x v)) (fun p => φ p.1)
    (fun x => by simp)]
  rw [← Finset.univ_product_univ, Finset.expect_product]
  simp

/-- Two different coordinates of a uniform configuration are independent and uniform. -/
theorem expect_coord₂ {a b : V} (hab : a ≠ b) (U : Fin k → Fin k → ℝ) :
    𝔼 x : V → Fin k, U (x a) (x b) = 𝔼 i, 𝔼 j, U i j := by
  rw [← expect_mix {a} (fun x => U (x a) (x b))]
  have : ∀ y z : V → Fin k, U ((({a} : Finset V).piecewise y z) a)
      ((({a} : Finset V).piecewise y z) b) = U (y a) (z b) := by
    intro y z
    simp [Finset.piecewise, hab.symm]
  simp only [this]
  exact (Finset.expect_congr rfl fun y _ => expect_coord b (fun j => U (y a) j)).trans
    (expect_coord a (fun i => 𝔼 j, U i j))

/-- Averaging one coordinate only. -/
theorem condE_erase (v : V) (f : (V → Fin k) → ℝ) (x : V → Fin k) :
    condE (univ.erase v) f x = 𝔼 i, f (Function.update x v i) := by
  refine (Finset.expect_congr rfl fun y _ => ?_).trans
    (expect_coord v (fun i => f (Function.update x v i)))
  congr 1
  funext w
  by_cases h : w = v
  · subst h; simp
  · simp [h]

/-- A bound for the average over one free coordinate bounds the conditional average. -/
theorem condE_le_of_coord {S : Finset V} {v : V} (hv : v ∉ S) {f : (V → Fin k) → ℝ} {c : ℝ}
    (h : ∀ x, 𝔼 i, f (Function.update x v i) ≤ c) (x : V → Fin k) : condE S f x ≤ c := by
  have hS : S ∩ univ.erase v = S := by
    ext w; simp only [mem_inter, mem_erase, mem_univ, and_true, and_iff_left_iff_imp]
    rintro hw rfl; exact hv hw
  rw [← hS, ← condE_condE]
  calc condE S (condE (univ.erase v) f) x ≤ condE S (fun _ => c) x :=
        condE_mono (fun y => by rw [condE_erase]; exact h y) x
    _ = c := condE_const S c x

end Outerplanar.Wecc.Dichotomy
