/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.PairRow

/-!
# Rectangle certificates for the pair-row inequality

On a rectangle `[s₀, s₁] × [t₀, t₁]` take symmetric H1 and H2 plans whose three free entries
are affine functions of `(s, t)` (`plan1v`, `plan2v`; the other entries are then forced by the
row and column sums, and are affine as well). Then

* the entropy of the plans is a concave function of `(s, t)`, so it is at least the bilinear
  interpolation of its values at the four corners;
* `2 entC k s t = -2 (k - 1) (s log s + t log t)` is at most the affine function
  `Ufun = 2 (k - 1) (-s ℓs - s + cs - t ℓt - t + ct)` for any `ℓs ≤ log cs`, `ℓt ≤ log ct`
  (tangent line of `x log x`).

So `PRHyp` holds on the whole rectangle as soon as the plans are nonnegative at the corners and
the corner entropies dominate `Ufun` there (`prHyp_rect`). The corner entropies are bounded below
by rational numbers (`ent9LB_le`): `ent x ≥ -x ℓ - x² / z + x` for any `z > 0` with
`log z ≤ ℓ`, with `z = 2^a 3^b 5^c / (2^a' 3^b' 5^c')` and `ℓ` from Mathlib's bounds on
`log 2`, `log 3`, `log 5`.

## Provenance

The corner/concavity method is that of `ai_research_notes/k24free/FABLE_SI_PATHS.md`, §5.3, and of
the referee's rigorous certificate `ai_research_notes/k24free/referee2/pr_rig.py`
(`ai_research_notes/k24free/REFEREE_SI_PATHS.md`, §5a). The tangent-line bound for `entC`, the
affine families over whole rectangles and the rational logarithm bounds are new here (Claude,
2026-12-14).

Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc

open Finset Real

/-! ### Affine plan families -/

/-- An affine function of `(s, t)`. -/
def aff (a : ℝ × ℝ × ℝ) (s t : ℝ) : ℝ := a.1 + a.2.1 * s + a.2.2 * t

/-- The symmetric H1 plan with free entries `A = x(0,0)`, `E = x(1,0)`, `D = x(1,1)`. -/
noncomputable def plan1v (k : ℕ) (s t A E D : ℝ) : Fin 9 → ℝ :=
  ![A, 0, (s * ((k : ℝ) - 1) - A) / ((k : ℝ) - 2), E, D, (t + (k : ℝ) - 2 - E - D) / ((k : ℝ) - 2),
    (t * ((k : ℝ) - 1) - A - E) / ((k : ℝ) - 2), (s + (k : ℝ) - 2 - D) / ((k : ℝ) - 2),
    (t + (k : ℝ) - 2 - (t * ((k : ℝ) - 1) - A - E) / ((k : ℝ) - 2)
      - (s + (k : ℝ) - 2 - D) / ((k : ℝ) - 2)) / ((k : ℝ) - 3)]

/-- The symmetric H2 plan with free entries `A = x(0,0)`, `B = x(0,1)`, `D = x(1,1)`. -/
noncomputable def plan2v (k : ℕ) (s t A B D : ℝ) : Fin 9 → ℝ :=
  ![A, B, (s * ((k : ℝ) - 1) - A - B) / ((k : ℝ) - 2), 0, D, (t + (k : ℝ) - 2 - D) / ((k : ℝ) - 2),
    (t * ((k : ℝ) - 1) - A) / ((k : ℝ) - 2), (s + (k : ℝ) - 2 - B - D) / ((k : ℝ) - 2),
    (t + (k : ℝ) - 2 - (t * ((k : ℝ) - 1) - A) / ((k : ℝ) - 2)
      - (s + (k : ℝ) - 2 - B - D) / ((k : ℝ) - 2)) / ((k : ℝ) - 3)]

/-- The symmetric plan with entries `x`. -/
def gp (x : Fin 9 → ℝ) : ℕ → ℕ → ℝ := genPlan (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8)

/-- The entropy of the symmetric plan with entries `x`. -/
noncomputable def ent9 (k : ℕ) (x : Fin 9 → ℝ) : ℝ :=
  negMulLog (x 0) + negMulLog (x 1) + ((k : ℝ) - 2) * negMulLog (x 2)
    + (negMulLog (x 3) + negMulLog (x 4) + ((k : ℝ) - 2) * negMulLog (x 5))
    + ((k : ℝ) - 2) * (negMulLog (x 6) + negMulLog (x 7) + ((k : ℝ) - 3) * negMulLog (x 8))

theorem planEnt_gp {k : ℕ} (hk : 2 ≤ k) (x : Fin 9 → ℝ) : planEnt k (gp x) = ent9 k x :=
  genPlan_ent hk _ _ _ _ _ _ _ _ _

theorem plan1v_ok {k : ℕ} (hk : 4 ≤ k) {s t A E D : ℝ} (h : ∀ j, 0 ≤ plan1v k s t A E D j) :
    PlanOK k s t (gp (plan1v k s t A E D)) := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (k : ℝ) - 2 ≠ 0 := by linarith
  have h3 : (k : ℝ) - 3 ≠ 0 := by linarith
  refine genPlan_ok (by omega) (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) (h 8) ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [plan1v, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    field_simp <;> ring

theorem plan2v_ok {k : ℕ} (hk : 4 ≤ k) {s t A B D : ℝ} (h : ∀ j, 0 ≤ plan2v k s t A B D j) :
    PlanOK k s t (gp (plan2v k s t A B D)) := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (k : ℝ) - 2 ≠ 0 := by linarith
  have h3 : (k : ℝ) - 3 ≠ 0 := by linarith
  refine genPlan_ok (by omega) (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) (h 8) ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [plan2v, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    field_simp <;> ring

theorem prHyp_of_v {k : ℕ} (hk : 4 ≤ k) {s t A E D A' B' D' : ℝ}
    (h1 : ∀ j, 0 ≤ plan1v k s t A E D j) (h2 : ∀ j, 0 ≤ plan2v k s t A' B' D' j)
    (he : 2 * entC k s t ≤ ent9 k (plan1v k s t A E D) + ent9 k (plan2v k s t A' B' D')) :
    PRHyp k s t := by
  refine ⟨_, _, plan1v_ok hk h1, ?_, fun i hi _ => ?_, plan2v_ok hk h2, ?_, fun i hi _ => ?_, ?_⟩
  · simp [gp, genPlan, plan1v]
  · simp [gp, genPlan, show i ≠ 0 by omega, show i ≠ 1 by omega]
  · simp [gp, genPlan, plan2v]
  · simp [gp, genPlan, show i ≠ 0 by omega, show i ≠ 1 by omega]
  · rw [planEnt_gp (by omega), planEnt_gp (by omega)]; exact he

/-! ### Concavity on a rectangle -/

theorem negMulLog_concave4 {w0 w1 w2 w3 x0 x1 x2 x3 : ℝ} (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1)
    (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3) (hw : w0 + w1 + w2 + w3 = 1) (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1)
    (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) :
    w0 * negMulLog x0 + w1 * negMulLog x1 + w2 * negMulLog x2 + w3 * negMulLog x3
      ≤ negMulLog (w0 * x0 + w1 * x1 + w2 * x2 + w3 * x3) := by
  have h := concaveOn_negMulLog.le_map_sum (t := univ) (w := ![w0, w1, w2, w3])
    (p := ![x0, x1, x2, x3]) (fun i _ => by fin_cases i <;> simpa)
    (by simp [Fin.sum_univ_four, hw]) (fun i _ => by fin_cases i <;> simpa)
  simpa [Fin.sum_univ_four] using h

/-- The upper bound for `2 entC` (tangent line of `x log x` at `cs`, `ct`). -/
noncomputable def Ufun (k : ℕ) (cs ct ℓs ℓt s t : ℝ) : ℝ :=
  2 * ((k : ℝ) - 1) * (-s * ℓs - s + cs - t * ℓt - t + ct)

theorem negMulLog_le_tangent {x c ℓ : ℝ} (hx : 0 < x) (hc : 0 < c) (hℓ : ℓ ≤ Real.log c) :
    negMulLog x ≤ -x * ℓ - x + c := by
  have h := Real.log_le_sub_one_of_pos (div_pos hc hx)
  rw [Real.log_div hc.ne' hx.ne'] at h
  have h2 : x * (Real.log c - Real.log x) ≤ x * (c / x - 1) := mul_le_mul_of_nonneg_left h hx.le
  have e : x * (c / x - 1) = c - x := by field_simp
  rw [e] at h2
  have h3 : x * ℓ ≤ x * Real.log c := mul_le_mul_of_nonneg_left hℓ hx.le
  simp only [negMulLog]
  nlinarith

theorem entC_le_Ufun {k : ℕ} (hk : 1 ≤ k) {cs ct ℓs ℓt s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hcs : 0 < cs) (hct : 0 < ct) (hℓs : ℓs ≤ Real.log cs) (hℓt : ℓt ≤ Real.log ct) :
    2 * entC k s t ≤ Ufun k cs ct ℓs ℓt s t := by
  have hk' : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h1 := negMulLog_le_tangent hs hcs hℓs
  have h2 := negMulLog_le_tangent ht hct hℓt
  rw [entC, Ufun]
  have := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hk'
  nlinarith

/-- The corner conditions of a rectangle certificate. -/
def CornerOK (k : ℕ) (a1 e1 d1 a2 b2 d2 : ℝ × ℝ × ℝ) (cs ct ℓs ℓt s t : ℝ) : Prop :=
  (∀ j, 0 ≤ plan1v k s t (aff a1 s t) (aff e1 s t) (aff d1 s t) j) ∧
  (∀ j, 0 ≤ plan2v k s t (aff a2 s t) (aff b2 s t) (aff d2 s t) j) ∧
  Ufun k cs ct ℓs ℓt s t ≤ ent9 k (plan1v k s t (aff a1 s t) (aff e1 s t) (aff d1 s t))
    + ent9 k (plan2v k s t (aff a2 s t) (aff b2 s t) (aff d2 s t))

theorem ent9_concave4 {k : ℕ} (hk : 3 ≤ k) {w0 w1 w2 w3 : ℝ} (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1)
    (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3) (hw : w0 + w1 + w2 + w3 = 1) {x0 x1 x2 x3 x : Fin 9 → ℝ}
    (h0 : ∀ j, 0 ≤ x0 j) (h1 : ∀ j, 0 ≤ x1 j) (h2 : ∀ j, 0 ≤ x2 j) (h3 : ∀ j, 0 ≤ x3 j)
    (hx : ∀ j, x j = w0 * x0 j + w1 * x1 j + w2 * x2 j + w3 * x3 j) :
    w0 * ent9 k x0 + w1 * ent9 k x1 + w2 * ent9 k x2 + w3 * ent9 k x3 ≤ ent9 k x := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have c : ∀ j, w0 * negMulLog (x0 j) + w1 * negMulLog (x1 j) + w2 * negMulLog (x2 j)
      + w3 * negMulLog (x3 j) ≤ negMulLog (x j) := fun j => by
    rw [hx j]; exact negMulLog_concave4 hw0 hw1 hw2 hw3 hw (h0 j) (h1 j) (h2 j) (h3 j)
  have m2 : (0 : ℝ) ≤ (k : ℝ) - 2 := by linarith
  have m3 : (0 : ℝ) ≤ ((k : ℝ) - 2) * ((k : ℝ) - 3) := by nlinarith
  have c2 := mul_le_mul_of_nonneg_left (c 2) m2
  have c5 := mul_le_mul_of_nonneg_left (c 5) m2
  have c6 := mul_le_mul_of_nonneg_left (c 6) m2
  have c7 := mul_le_mul_of_nonneg_left (c 7) m2
  have c8 := mul_le_mul_of_nonneg_left (c 8) m3
  unfold ent9
  nlinarith [c 0, c 1, c 3, c 4]

/-- Convex combinations of four numbers. -/
def cc4 (w : Fin 4 → ℝ) (x0 x1 x2 x3 : ℝ) : ℝ := w 0 * x0 + w 1 * x1 + w 2 * x2 + w 3 * x3

theorem aff_cc4 (a : ℝ × ℝ × ℝ) {w : Fin 4 → ℝ} (hw : w 0 + w 1 + w 2 + w 3 = 1)
    (s0 s1 s2 s3 t0 t1 t2 t3 : ℝ) :
    aff a (cc4 w s0 s1 s2 s3) (cc4 w t0 t1 t2 t3)
      = cc4 w (aff a s0 t0) (aff a s1 t1) (aff a s2 t2) (aff a s3 t3) := by
  have h3 : w 3 = 1 - w 0 - w 1 - w 2 := by linarith
  simp only [aff, cc4, h3]; ring

theorem plan1v_cc4 {k : ℕ} (hk : 4 ≤ k) {w : Fin 4 → ℝ} (hw : w 0 + w 1 + w 2 + w 3 = 1)
    (s0 s1 s2 s3 t0 t1 t2 t3 A0 A1 A2 A3 E0 E1 E2 E3 D0 D1 D2 D3 : ℝ) (j : Fin 9) :
    plan1v k (cc4 w s0 s1 s2 s3) (cc4 w t0 t1 t2 t3) (cc4 w A0 A1 A2 A3) (cc4 w E0 E1 E2 E3)
      (cc4 w D0 D1 D2 D3) j
      = cc4 w (plan1v k s0 t0 A0 E0 D0 j) (plan1v k s1 t1 A1 E1 D1 j)
          (plan1v k s2 t2 A2 E2 D2 j) (plan1v k s3 t3 A3 E3 D3 j) := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (k : ℝ) - 2 ≠ 0 := by linarith
  have h3' : (k : ℝ) - 3 ≠ 0 := by linarith
  have h3 : w 3 = 1 - w 0 - w 1 - w 2 := by linarith
  fin_cases j <;> simp only [plan1v, cc4, h3, Fin.zero_eta, Fin.mk_one, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk] <;> field_simp <;> ring

theorem plan2v_cc4 {k : ℕ} (hk : 4 ≤ k) {w : Fin 4 → ℝ} (hw : w 0 + w 1 + w 2 + w 3 = 1)
    (s0 s1 s2 s3 t0 t1 t2 t3 A0 A1 A2 A3 E0 E1 E2 E3 D0 D1 D2 D3 : ℝ) (j : Fin 9) :
    plan2v k (cc4 w s0 s1 s2 s3) (cc4 w t0 t1 t2 t3) (cc4 w A0 A1 A2 A3) (cc4 w E0 E1 E2 E3)
      (cc4 w D0 D1 D2 D3) j
      = cc4 w (plan2v k s0 t0 A0 E0 D0 j) (plan2v k s1 t1 A1 E1 D1 j)
          (plan2v k s2 t2 A2 E2 D2 j) (plan2v k s3 t3 A3 E3 D3 j) := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (k : ℝ) - 2 ≠ 0 := by linarith
  have h3' : (k : ℝ) - 3 ≠ 0 := by linarith
  have h3 : w 3 = 1 - w 0 - w 1 - w 2 := by linarith
  fin_cases j <;> simp only [plan2v, cc4, h3, Fin.zero_eta, Fin.mk_one, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk] <;> field_simp <;> ring

/-- **The rectangle certificate.** -/
theorem prHyp_rect {k : ℕ} (hk : 4 ≤ k) {s0 s1 t0 t1 : ℝ} (hs : s0 < s1) (ht : t0 < t1)
    (hs0 : 0 < s0) (ht0 : 0 < t0) (a1 e1 d1 a2 b2 d2 : ℝ × ℝ × ℝ) {cs ct ℓs ℓt : ℝ}
    (hcs : 0 < cs) (hct : 0 < ct) (hℓs : ℓs ≤ Real.log cs) (hℓt : ℓt ≤ Real.log ct)
    (h00 : CornerOK k a1 e1 d1 a2 b2 d2 cs ct ℓs ℓt s0 t0)
    (h10 : CornerOK k a1 e1 d1 a2 b2 d2 cs ct ℓs ℓt s1 t0)
    (h01 : CornerOK k a1 e1 d1 a2 b2 d2 cs ct ℓs ℓt s0 t1)
    (h11 : CornerOK k a1 e1 d1 a2 b2 d2 cs ct ℓs ℓt s1 t1) :
    ∀ s ∈ Set.Icc s0 s1, ∀ t ∈ Set.Icc t0 t1, PRHyp k s t := by
  intro s hs' t ht'
  obtain ⟨a, ha0, ha1, has⟩ : ∃ a, 0 ≤ a ∧ a ≤ 1 ∧ s = s0 + a * (s1 - s0) :=
    ⟨(s - s0) / (s1 - s0), div_nonneg (by linarith [hs'.1]) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith [hs'.2]), by field_simp; ring⟩
  obtain ⟨b, hb0, hb1, hbt⟩ : ∃ b, 0 ≤ b ∧ b ≤ 1 ∧ t = t0 + b * (t1 - t0) :=
    ⟨(t - t0) / (t1 - t0), div_nonneg (by linarith [ht'.1]) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith [ht'.2]), by field_simp; ring⟩
  let w : Fin 4 → ℝ := ![(1 - a) * (1 - b), a * (1 - b), (1 - a) * b, a * b]
  have hw0 : 0 ≤ w 0 := mul_nonneg (by linarith) (by linarith)
  have hw1 : 0 ≤ w 1 := mul_nonneg ha0 (by linarith)
  have hw2 : 0 ≤ w 2 := mul_nonneg (by linarith) hb0
  have hw3 : 0 ≤ w 3 := mul_nonneg ha0 hb0
  have hw : w 0 + w 1 + w 2 + w 3 = 1 := by simp only [w]; simp; ring
  have hsw : s = cc4 w s0 s1 s0 s1 := by rw [has]; simp only [cc4, w]; simp; ring
  have htw : t = cc4 w t0 t0 t1 t1 := by rw [hbt]; simp only [cc4, w]; simp; ring
  have hs0' : 0 < s := by rw [has]; nlinarith
  have ht0' : 0 < t := by rw [hbt]; nlinarith
  subst hsw htw
  have i1 := plan1v_cc4 (k := k) hk hw s0 s1 s0 s1 t0 t0 t1 t1
    (aff a1 s0 t0) (aff a1 s1 t0) (aff a1 s0 t1) (aff a1 s1 t1)
    (aff e1 s0 t0) (aff e1 s1 t0) (aff e1 s0 t1) (aff e1 s1 t1)
    (aff d1 s0 t0) (aff d1 s1 t0) (aff d1 s0 t1) (aff d1 s1 t1)
  simp only [← aff_cc4 _ hw] at i1
  have i2 := plan2v_cc4 (k := k) hk hw s0 s1 s0 s1 t0 t0 t1 t1
    (aff a2 s0 t0) (aff a2 s1 t0) (aff a2 s0 t1) (aff a2 s1 t1)
    (aff b2 s0 t0) (aff b2 s1 t0) (aff b2 s0 t1) (aff b2 s1 t1)
    (aff d2 s0 t0) (aff d2 s1 t0) (aff d2 s0 t1) (aff d2 s1 t1)
  simp only [← aff_cc4 _ hw] at i2
  have nn1 := fun j => (i1 j).symm ▸ (show 0 ≤ cc4 w _ _ _ _ from by
    unfold cc4
    have := h00.1 j; have := h10.1 j; have := h01.1 j; have := h11.1 j
    positivity)
  have nn2 := fun j => (i2 j).symm ▸ (show 0 ≤ cc4 w _ _ _ _ from by
    unfold cc4
    have := h00.2.1 j; have := h10.2.1 j; have := h01.2.1 j; have := h11.2.1 j
    positivity)
  refine prHyp_of_v hk nn1 nn2 ?_
  have e1c := ent9_concave4 (k := k) (by omega) hw0 hw1 hw2 hw3 hw h00.1 h10.1 h01.1 h11.1 i1
  have e2c := ent9_concave4 (k := k) (by omega) hw0 hw1 hw2 hw3 hw h00.2.1 h10.2.1 h01.2.1
    h11.2.1 i2
  have hC := entC_le_Ufun (k := k) (by omega) hs0' ht0' hcs hct hℓs hℓt
  have hU : Ufun k cs ct ℓs ℓt (cc4 w s0 s1 s0 s1) (cc4 w t0 t0 t1 t1)
      = w 0 * Ufun k cs ct ℓs ℓt s0 t0 + w 1 * Ufun k cs ct ℓs ℓt s1 t0
        + w 2 * Ufun k cs ct ℓs ℓt s0 t1 + w 3 * Ufun k cs ct ℓs ℓt s1 t1 := by
    have h3 : w 3 = 1 - w 0 - w 1 - w 2 := by linarith
    simp only [Ufun, cc4, h3]; ring
  have c0 := mul_le_mul_of_nonneg_left h00.2.2 hw0
  have c1 := mul_le_mul_of_nonneg_left h10.2.2 hw1
  have c2 := mul_le_mul_of_nonneg_left h01.2.2 hw2
  have c3 := mul_le_mul_of_nonneg_left h11.2.2 hw3
  rw [hU] at hC
  linarith

/-! ### Rational lower bounds for the corner entropies -/

/-- The 5-smooth number `2^a 3^b 5^c / (2^a' 3^b' 5^c')`. -/
noncomputable def smoothZ (e : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℝ :=
  (2 ^ e.1 * 3 ^ e.2.1 * 5 ^ e.2.2.1) / (2 ^ e.2.2.2.1 * 3 ^ e.2.2.2.2.1 * 5 ^ e.2.2.2.2.2)

/-- An upper bound for `log (smoothZ e)`. -/
noncomputable def logUp (e : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℝ :=
  e.1 * 0.6931471808 - e.2.2.2.1 * 0.6931471803 + e.2.1 * 1.0986122888
    - e.2.2.2.2.1 * 1.0986122885 + e.2.2.1 * 1.6094379126 - e.2.2.2.2.2 * 1.6094379123

/-- A lower bound for `log (smoothZ e)`. -/
noncomputable def logLo (e : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℝ :=
  e.1 * 0.6931471803 - e.2.2.2.1 * 0.6931471808 + e.2.1 * 1.0986122885
    - e.2.2.2.2.1 * 1.0986122888 + e.2.2.1 * 1.6094379123 - e.2.2.2.2.2 * 1.6094379126

theorem smoothZ_pos (e : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : 0 < smoothZ e := by
  unfold smoothZ; positivity

theorem log_smoothZ (e : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :
    Real.log (smoothZ e) = e.1 * Real.log 2 - e.2.2.2.1 * Real.log 2 + e.2.1 * Real.log 3
      - e.2.2.2.2.1 * Real.log 3 + e.2.2.1 * Real.log 5 - e.2.2.2.2.2 * Real.log 5 := by
  unfold smoothZ
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_pow, Real.log_pow, Real.log_pow]
  ring

theorem log_smoothZ_le (e : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Real.log (smoothZ e) ≤ logUp e := by
  rw [log_smoothZ, logUp]
  have := Real.log_two_gt_d9; have := Real.log_two_lt_d9
  have := Real.log_three_gt_d9; have := Real.log_three_lt_d9
  have := Real.log_five_gt_d9; have := Real.log_five_lt_d9
  have h1 : (e.1 : ℝ) * Real.log 2 ≤ e.1 * 0.6931471808 :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have h2 : (e.2.2.2.1 : ℝ) * 0.6931471803 ≤ e.2.2.2.1 * Real.log 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have h3 : (e.2.1 : ℝ) * Real.log 3 ≤ e.2.1 * 1.0986122888 :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have h4 : (e.2.2.2.2.1 : ℝ) * 1.0986122885 ≤ e.2.2.2.2.1 * Real.log 3 :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have h5 : (e.2.2.1 : ℝ) * Real.log 5 ≤ e.2.2.1 * 1.6094379126 :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have h6 : (e.2.2.2.2.2 : ℝ) * 1.6094379123 ≤ e.2.2.2.2.2 * Real.log 5 :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  linarith

theorem logLo_le_log (e : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : logLo e ≤ Real.log (smoothZ e) := by
  rw [log_smoothZ, logLo]
  have := Real.log_two_gt_d9; have := Real.log_two_lt_d9
  have := Real.log_three_gt_d9; have := Real.log_three_lt_d9
  have := Real.log_five_gt_d9; have := Real.log_five_lt_d9
  have h1 : (e.1 : ℝ) * 0.6931471803 ≤ e.1 * Real.log 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have h2 : (e.2.2.2.1 : ℝ) * Real.log 2 ≤ e.2.2.2.1 * 0.6931471808 :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have h3 : (e.2.1 : ℝ) * 1.0986122885 ≤ e.2.1 * Real.log 3 :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have h4 : (e.2.2.2.2.1 : ℝ) * Real.log 3 ≤ e.2.2.2.2.1 * 1.0986122888 :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have h5 : (e.2.2.1 : ℝ) * 1.6094379123 ≤ e.2.2.1 * Real.log 5 :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have h6 : (e.2.2.2.2.2 : ℝ) * Real.log 5 ≤ e.2.2.2.2.2 * 1.6094379126 :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  linarith

/-- The rational lower bound `-x ℓ - x² / z + x` for `ent x`. -/
noncomputable def LBent (x : ℝ) (e : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℝ :=
  -x * logUp e - x ^ 2 / smoothZ e + x

theorem LBent_le {x : ℝ} (hx : 0 ≤ x) (e : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : LBent x e ≤ negMulLog x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]; simp [LBent]
  · have hz := smoothZ_pos e
    have h1 := Real.log_le_sub_one_of_pos (div_pos h hz)
    rw [Real.log_div h.ne' hz.ne'] at h1
    have h2 := log_smoothZ_le e
    have h3 : Real.log x ≤ logUp e + x / smoothZ e - 1 := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 h.le
    have e1 : x * (x / smoothZ e) = x ^ 2 / smoothZ e := by ring
    simp only [LBent, negMulLog]
    nlinarith

/-- The rational lower bound for `ent9`. -/
noncomputable def ent9LB (k : ℕ) (x : Fin 9 → ℝ) (e : Fin 9 → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℝ :=
  LBent (x 0) (e 0) + LBent (x 1) (e 1) + ((k : ℝ) - 2) * LBent (x 2) (e 2)
    + (LBent (x 3) (e 3) + LBent (x 4) (e 4) + ((k : ℝ) - 2) * LBent (x 5) (e 5))
    + ((k : ℝ) - 2) * (LBent (x 6) (e 6) + LBent (x 7) (e 7) + ((k : ℝ) - 3) * LBent (x 8) (e 8))

theorem ent9LB_le {k : ℕ} (hk : 3 ≤ k) {x : Fin 9 → ℝ} (hx : ∀ j, 0 ≤ x j)
    (e : Fin 9 → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ent9LB k x e ≤ ent9 k x := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have c := fun j => LBent_le (hx j) (e j)
  have m2 : (0 : ℝ) ≤ (k : ℝ) - 2 := by linarith
  have m3 : (0 : ℝ) ≤ ((k : ℝ) - 2) * ((k : ℝ) - 3) := by nlinarith
  have c2 := mul_le_mul_of_nonneg_left (c 2) m2
  have c5 := mul_le_mul_of_nonneg_left (c 5) m2
  have c6 := mul_le_mul_of_nonneg_left (c 6) m2
  have c7 := mul_le_mul_of_nonneg_left (c 7) m2
  have c8 := mul_le_mul_of_nonneg_left (c 8) m3
  unfold ent9LB ent9
  nlinarith [c 0, c 1, c 3, c 4]

end Outerplanar.Wecc

namespace Outerplanar.Wecc

/-- A corner condition from rational data: nonnegative plans, and the rational lower bound for
the entropies above `Ufun` (with the tangent points `smoothZ es`, `smoothZ et`). -/
theorem cornerOK_of {k : ℕ} (hk : 3 ≤ k) {a1 e1 d1 a2 b2 d2 : ℝ × ℝ × ℝ} {s t : ℝ}
    (es et : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (E1 E2 : Fin 9 → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
    (h1 : ∀ j, 0 ≤ plan1v k s t (aff a1 s t) (aff e1 s t) (aff d1 s t) j)
    (h2 : ∀ j, 0 ≤ plan2v k s t (aff a2 s t) (aff b2 s t) (aff d2 s t) j)
    (hU : Ufun k (smoothZ es) (smoothZ et) (logLo es) (logLo et) s t
      ≤ ent9LB k (plan1v k s t (aff a1 s t) (aff e1 s t) (aff d1 s t)) E1
        + ent9LB k (plan2v k s t (aff a2 s t) (aff b2 s t) (aff d2 s t)) E2) :
    CornerOK k a1 e1 d1 a2 b2 d2 (smoothZ es) (smoothZ et) (logLo es) (logLo et) s t :=
  ⟨h1, h2, hU.trans (add_le_add (ent9LB_le hk h1 E1) (ent9LB_le hk h2 E2))⟩

end Outerplanar.Wecc
