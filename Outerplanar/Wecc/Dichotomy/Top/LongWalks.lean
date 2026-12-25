/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Top.Walks

/-!
# Separating paths of length two in the pair recurrence

For the sharp topological threshold in `LogTopological.md` (on paper; not yet in Lean).
`excess` sums the products at earlier sites after subtracting the direct
two-edge contribution. It includes walks with repetitions. Scaling at a
larger rate gives a second power of the rate in `long_fwd_le`.

Argument and formalization by Codex.
-/

namespace Outerplanar.Wecc.Dichotomy.LongWalks

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {t q : ℕ} {z y : ℝ} {v : V} {m : List V}

noncomputable def excess (G : SimpleGraph V) (z : ℝ) : List V → V → V → ℝ
  | [], _, _ => 0
  | a :: l, i, j => excess G z l i j +
      (R G z univ l i a * R G z univ l a j - adjR G i a * adjR G a j)

theorem step (G : SimpleGraph V) (z : ℝ) (a : V) (l : List V) (i j : V) :
    R G z univ (a :: l) i j = R G z univ l i j +
      z * R G z univ l i a * R G z univ l a j := by simp [R]

theorem scale (G : SimpleGraph V) (hz : 0 ≤ z) (hzy : z ≤ y)
    (l : List V) (i j : V) :
    adjR G i j ≤ R G z univ l i j ∧ R G z univ l i j ≤ R G y univ l i j ∧
    y * (R G z univ l i j - adjR G i j) ≤ z * (R G y univ l i j - adjR G i j) := by
  have hy := hz.trans hzy
  induction l generalizing i j with
  | nil => simp [R]
  | cons a l ih =>
    rw [step, step]
    have hp := mul_le_mul (ih i a).2.1 (ih a j).2.1 (R_nonneg hz _ _ _ _) (R_nonneg hy _ _ _ _)
    have hp0 := mul_nonneg (R_nonneg (G := G) hz univ l i a) (R_nonneg (G := G) hz univ l a j)
    refine ⟨?_, ?_, ?_⟩
    · linarith only [(ih i j).1, mul_nonneg hz hp0]
    · linarith only [(ih i j).2.1, mul_le_mul hzy hp hp0 hy]
    · linarith only [(ih i j).2.2, mul_le_mul_of_nonneg_left hp (mul_nonneg hz hy)]

theorem excess_le (G : SimpleGraph V) (hz : 0 ≤ z) (hzy : z ≤ y)
    (l : List V) (i j : V) :
    y ^ 2 * excess G z l i j ≤ z * (R G y univ l i j - adjR G i j) := by
  have hy := hz.trans hzy
  induction l with
  | nil => simp [excess, R]
  | cons a l ih =>
    rw [excess, step]
    have h₁ := scale G hz hzy l i a
    have h₂ := scale G hz hzy l a j
    have h₃ := mul_le_mul h₁.2.2 h₂.2.1 (R_nonneg hz _ _ _ _)
      (mul_nonneg hz (sub_nonneg.mpr (h₁.1.trans h₁.2.1)))
    have h₄ := mul_le_mul_of_nonneg_left h₂.2.2 (adjR_nonneg (G := G) i a)
    have h₅ := mul_nonneg hz (mul_nonneg (adjR_nonneg (G := G) i a) (adjR_nonneg (G := G) a j))
    have hp : y * (R G z univ l i a * R G z univ l a j - adjR G i a * adjR G a j) ≤
        z * (R G y univ l i a * R G y univ l a j) := by linarith only [h₃, h₄, h₅]
    linarith only [ih, mul_le_mul_of_nonneg_left hp hy]

/-- The rate times the sum of the excess products is the part of the
outgoing bound arising from walks of length at least three. -/
theorem long_fwd_le (hG : ¬ HasTopK2t G t) (hz : Small z t q)
    (hn : (v :: m).Nodup) (hc : CellList G q (v :: m)) :
    z * ∑ w ∈ rest (v :: m), excess G z m v w ≤ 256 * z^2 * (q : ℝ)^3 := by
  let y : ℝ := 1 / (16 * q)
  have hq : (0 : ℝ) < q := by linarith [hz.q_ge]
  have hy : 0 < y := by unfold y; positivity
  have hzy : z ≤ y := (le_div_iff₀ (by positivity : 0 < 16 * (q : ℝ))).mpr
    (by linarith [hz.z_le])
  have hyq : 16 * y * q = 1 := by unfold y; field_simp
  have hs : Small y t q := ⟨hy.le, hyq.le, hz.t_lt⟩
  have hb := (fwd_le hG hs hn hc).1
  have he := sum_le_sum (s := rest (v :: m)) fun w _ => excess_le G hz.z_nonneg hzy m v w
  rw [← mul_sum, ← mul_sum] at he
  have he' := he.trans (mul_le_mul_of_nonneg_left hb hz.z_nonneg)
  have ht : 8 * y * q * (t + q) ≤ 16 * y * q * q := by
    linarith only [mul_le_mul_of_nonneg_left hz.t_le (mul_nonneg hy.le hq.le)]
  have h := he'.trans (mul_le_mul_of_nonneg_left ht hz.z_nonneg)
  apply le_of_mul_le_mul_left _ (pow_pos hy 2)
  calc
    _ = z * (y ^ 2 * ∑ w ∈ rest (v :: m), excess G z m v w) := by ring
    _ ≤ z * (z * (16 * y * q * q)) := mul_le_mul_of_nonneg_left h hz.z_nonneg
    _ = _ := by unfold y; field_simp; ring

end Outerplanar.Wecc.Dichotomy.LongWalks
