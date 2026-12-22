/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Avg

/-!
# Admissible edge matrices and the small-bag estimate

`Adm k M`: the local hypotheses on an edge matrix in §3 of the note. The entries lie in
`[0, 1 + 4 / k]`, the rows and columns average to one, and each row and column has total deviation
at most `3` from one.

For a finite set `F` of at most `m` ordered pairs, none inside the pinned set `S`, and a log weight
`J` of zero conditional mean given `S` with `|J| ≤ A / k`:

* `half_le_condE`, `abs_log_condE_le` — the bound (8):
  `|log E[Q e^J | S]| ≤ 8 (6 m + 1) / k`, where `Q` is the product of the matrices on `F`;
* `abs_log_condE_sub_le` — its Lipschitz version, with constant `4 (6 m + A) / k`.

The hypotheses on `k` are the inequalities `8 m ≤ k`, `2 (12 m + 1) ≤ k`, `A² ≤ k`, `2 A ≤ k`.

## Provenance

`Outerplanar/Wecc/MinorDichotomy.md`, §3.1, refereed in
`ai_research_notes/REFEREE_MINOR_DICHOTOMY.md`. Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k]

/-- The admissible edge matrices of §3. -/
structure Adm (k : ℕ) (M : Fin k → Fin k → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ M i j
  le : ∀ i j, M i j ≤ 1 + 4 / k
  row : ∀ i, ∑ j, M i j = k
  col : ∀ j, ∑ i, M i j = k
  row_dev : ∀ i, ∑ j, |M i j - 1| ≤ 3
  col_dev : ∀ j, ∑ i, |M i j - 1| ≤ 3

/-- The product of the matrices of a set of ordered pairs of vertices. -/
noncomputable def edgeProd (F : Finset (V × V)) (P : V × V → Fin k → Fin k → ℝ)
    (x : V → Fin k) : ℝ :=
  ∏ e ∈ F, P e (x e.1) (x e.2)

theorem edgeProd_nonneg {F : Finset (V × V)} {P : V × V → Fin k → Fin k → ℝ}
    (hP : ∀ e ∈ F, Adm k (P e)) (x : V → Fin k) : 0 ≤ edgeProd F P x :=
  Finset.prod_nonneg fun e he => (hP e he).nonneg _ _

/-- Partial products of at most `m` admissible matrices are at most `2`. -/
theorem edgeProd_le_two {F : Finset (V × V)} {P : V × V → Fin k → Fin k → ℝ} {m : ℕ}
    (hP : ∀ e ∈ F, Adm k (P e)) (hm : F.card ≤ m) (hk : 8 * m ≤ k) (x : V → Fin k) :
    edgeProd F P x ≤ 2 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hkm : (8 : ℝ) * F.card ≤ k := by exact_mod_cast (Nat.mul_le_mul_left 8 hm).trans hk
  calc edgeProd F P x ≤ ∏ _e ∈ F, Real.exp (4 / k) :=
        Finset.prod_le_prod₀ (fun e he => (hP e he).nonneg _ _) fun e he =>
          ((hP e he).le _ _).trans (by rw [add_comm]; exact Real.add_one_le_exp _)
    _ = Real.exp (F.card * (4 / k)) := by rw [Finset.prod_const, Real.exp_nat_mul]
    _ ≤ Real.exp (1 / 2) := by
        apply Real.exp_le_exp.mpr
        rw [mul_div_assoc', div_le_iff₀ hk0]; linarith
    _ ≤ 2 := by
        have h := Real.abs_exp_sub_one_sub_id_le (x := 1 / 2) (by norm_num [abs_of_pos])
        have := (abs_le.mp h).2
        norm_num at this ⊢
        linarith

/-- The mean deviation of one factor with a free end. -/
theorem condE_dev {S : Finset V} {e : V × V} (hne : e.1 ≠ e.2) (hS : ¬ (e.1 ∈ S ∧ e.2 ∈ S))
    {M : Fin k → Fin k → ℝ} (hM : Adm k M) (x : V → Fin k) :
    condE S (fun y => |M (y e.1) (y e.2) - 1|) x ≤ 3 / k := by
  by_cases h1 : e.1 ∈ S
  · refine condE_le_of_coord (v := e.2) (fun h2 => hS ⟨h1, h2⟩) (fun y => ?_) x
    simp only [Function.update_self, Function.update_of_ne hne]
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    exact div_le_div_of_nonneg_right (hM.row_dev _) (Nat.cast_nonneg k)
  · refine condE_le_of_coord (v := e.1) h1 (fun y => ?_) x
    simp only [Function.update_self, Function.update_of_ne hne.symm]
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    exact div_le_div_of_nonneg_right (hM.col_dev _) (Nat.cast_nonneg k)

/-- The mean deviation of the product, by telescoping. -/
theorem condE_edgeProd_dev {S : Finset V} {m : ℕ} (hk : 8 * m ≤ k)
    {P : V × V → Fin k → Fin k → ℝ} (F : Finset (V × V)) (hm : F.card ≤ m)
    (hP : ∀ e ∈ F, Adm k (P e)) (hF : ∀ e ∈ F, e.1 ≠ e.2 ∧ ¬ (e.1 ∈ S ∧ e.2 ∈ S))
    (x : V → Fin k) :
    condE S (fun y => |edgeProd F P y - 1|) x ≤ 6 * F.card / k := by
  induction F using Finset.induction_on with
  | empty => simp [edgeProd, condE]
  | insert e F he ih =>
    have hc : F.card ≤ m := (Finset.card_le_card (Finset.subset_insert e F)).trans hm
    have hP' : ∀ e ∈ F, Adm k (P e) := fun e he => hP e (Finset.mem_insert_of_mem he)
    have ih' := ih hc hP' (fun e he => hF e (Finset.mem_insert_of_mem he))
    have hd := condE_dev (hF e (Finset.mem_insert_self _ _)).1 (hF e (Finset.mem_insert_self _ _)).2
      (hP e (Finset.mem_insert_self _ _)) x
    have hstep : ∀ y, |edgeProd (insert e F) P y - 1|
        ≤ 2 * |P e (y e.1) (y e.2) - 1| + |edgeProd F P y - 1| := by
      intro y
      have h0 := edgeProd_nonneg hP' y
      have h2 := edgeProd_le_two hP' hc hk y
      rw [edgeProd, Finset.prod_insert he, ← edgeProd]
      have : P e (y e.1) (y e.2) * edgeProd F P y - 1
          = (P e (y e.1) (y e.2) - 1) * edgeProd F P y + (edgeProd F P y - 1) := by ring
      rw [this]
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_mul, abs_of_nonneg h0, mul_comm]
      exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    refine (condE_mono hstep x).trans ?_
    rw [condE_add, condE_const_mul, Finset.card_insert_of_notMem he]
    push_cast
    have : (6 : ℝ) * (F.card + 1) / k = 2 * (3 / k) + 6 * F.card / k := by ring
    rw [this]
    linarith

section Bag

/-- The hypotheses of the small-bag estimate. -/
structure SmallBag (S : Finset V) (F : Finset (V × V)) (P : V × V → Fin k → Fin k → ℝ)
    (m : ℕ) (A : ℝ) : Prop where
  card_le : F.card ≤ m
  adm : ∀ e ∈ F, Adm k (P e)
  free : ∀ e ∈ F, e.1 ≠ e.2 ∧ ¬ (e.1 ∈ S ∧ e.2 ∈ S)
  A_nonneg : 0 ≤ A
  k_m : 2 * (12 * m + 1) ≤ k
  k_A : 2 * A ≤ k
  k_sq : A ^ 2 ≤ k

/-- A log weight of zero conditional mean and small norm. -/
structure SmallWeight (S : Finset V) (A : ℝ) (J : (V → Fin k) → ℝ) : Prop where
  mean : ∀ x, condE S J x = 0
  bound : ∀ x, |J x| ≤ A / k

variable {S : Finset V} {F : Finset (V × V)} {P : V × V → Fin k → Fin k → ℝ} {m : ℕ} {A : ℝ}
  {J J' : (V → Fin k) → ℝ}

theorem k_pos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)

theorem div_k_le_half (h : 2 * A ≤ k) : A / k ≤ 1 / 2 := by
  rw [div_le_iff₀ (k_pos (k := k))]; linarith

theorem SmallBag.dev (h : SmallBag S F P m A) (x : V → Fin k) :
    condE S (fun y => |edgeProd F P y - 1|) x ≤ 6 * m / k := by
  refine (condE_edgeProd_dev (m := m) (by have := h.k_m; omega) F h.card_le h.adm h.free x).trans ?_
  have : (F.card : ℝ) ≤ m := by exact_mod_cast h.card_le
  gcongr

theorem SmallBag.exp_le_two (h : SmallBag S F P m A) (hJ : SmallWeight S A J) (y : V → Fin k) :
    Real.exp (J y) ≤ 2 := by
  have h1 : |J y| ≤ 1 / 2 := (hJ.bound y).trans (div_k_le_half h.k_A)
  have h2 := (abs_le.mp (Real.abs_exp_sub_one_le (h1.trans (by norm_num)))).2
  linarith

/-- The expectation of `Q e^J` is close to one. -/
theorem SmallBag.abs_condE_sub_one_le (h : SmallBag S F P m A) (hJ : SmallWeight S A J)
    (x : V → Fin k) :
    |condE S (fun y => edgeProd F P y * Real.exp (J y)) x - 1| ≤ (12 * m + 1) / k := by
  have hk := k_pos (k := k)
  have heq : condE S (fun y => edgeProd F P y * Real.exp (J y)) x - 1
      = condE S (fun y => (edgeProd F P y - 1) * Real.exp (J y) + (Real.exp (J y) - 1 - J y)) x := by
    have h1 : ∀ y : V → Fin k, edgeProd F P y * Real.exp (J y)
        = ((edgeProd F P y - 1) * Real.exp (J y) + (Real.exp (J y) - 1 - J y)) + (1 + J y) := by
      intro y; ring
    simp only [h1]
    rw [condE_add S (fun y => (edgeProd F P y - 1) * Real.exp (J y) + (Real.exp (J y) - 1 - J y)),
      condE_add S (fun _ => (1 : ℝ)), condE_const, hJ.mean]
    ring
  rw [heq]
  have hpt : ∀ y, |(edgeProd F P y - 1) * Real.exp (J y) + (Real.exp (J y) - 1 - J y)|
      ≤ 2 * |edgeProd F P y - 1| + 1 / k := by
    intro y
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
      exact mul_le_mul_of_nonneg_right (h.exp_le_two hJ y) (abs_nonneg _)
    · have hb := hJ.bound y
      have h1 : |J y| ≤ 1 := (hb.trans (div_k_le_half h.k_A)).trans (by norm_num)
      refine (Real.abs_exp_sub_one_sub_id_le h1).trans ?_
      rw [← sq_abs]
      calc |J y| ^ 2 ≤ (A / k) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
        _ = A ^ 2 / k / k := by ring
        _ ≤ 1 / k := by
            apply div_le_div_of_nonneg_right _ hk.le
            rw [div_le_one hk]; exact h.k_sq
  refine ((abs_condE_le S _ x).trans (condE_mono hpt x)).trans ?_
  rw [condE_add, condE_const_mul, condE_const]
  have := h.dev x
  have e : (12 * (m : ℝ) + 1) / k = 2 * (6 * m / k) + 1 / k := by ring
  rw [e]; linarith

theorem SmallBag.err_le_half (h : SmallBag S F P m A) : (12 * (m : ℝ) + 1) / k ≤ 1 / 2 := by
  apply div_k_le_half
  exact_mod_cast h.k_m

/-- **Positivity in (8).** -/
theorem SmallBag.half_le_condE (h : SmallBag S F P m A) (hJ : SmallWeight S A J)
    (x : V → Fin k) : 1 / 2 ≤ condE S (fun y => edgeProd F P y * Real.exp (J y)) x := by
  have := (abs_le.mp (h.abs_condE_sub_one_le hJ x)).1
  have := h.err_le_half
  linarith

/-- `|log t| ≤ 2 |t - 1|` near one. -/
theorem abs_log_le_two_mul {t : ℝ} (ht : 1 / 2 ≤ t) : |Real.log t| ≤ 2 * |t - 1| := by
  have h0 : 0 < t := by linarith
  have h1 := Real.log_le_sub_one_of_pos h0
  have h2 := Real.one_sub_inv_le_log_of_pos h0
  have h3 : 1 - t⁻¹ = (t - 1) / t := by field_simp
  rw [abs_le]
  constructor
  · rw [h3] at h2
    refine le_trans ?_ h2
    rw [le_div_iff₀ h0]
    rcases le_total 0 (t - 1) with h | h
    · rw [abs_of_nonneg h]; nlinarith
    · rw [abs_of_nonpos h]; nlinarith
  · linarith [le_abs_self (t - 1), abs_nonneg (t - 1)]

/-- **The small-bag estimate (8).** -/
theorem SmallBag.abs_log_condE_le (h : SmallBag S F P m A) (hJ : SmallWeight S A J)
    (x : V → Fin k) :
    |Real.log (condE S (fun y => edgeProd F P y * Real.exp (J y)) x)| ≤ 8 * (6 * m + 1) / k := by
  have hk := k_pos (k := k)
  refine (abs_log_le_two_mul (h.half_le_condE hJ x)).trans ?_
  have h1 := h.abs_condE_sub_one_le hJ x
  calc _ ≤ 2 * ((12 * (m : ℝ) + 1) / k) := by linarith
    _ = (24 * m + 2) / k := by ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hk.le
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith

/-- The mean deviation of `Q e^J`. -/
theorem SmallBag.condE_abs_sub_one_le (h : SmallBag S F P m A) (hJ : SmallWeight S A J)
    (x : V → Fin k) :
    condE S (fun y => |edgeProd F P y * Real.exp (J y) - 1|) x ≤ 2 * (6 * m + A) / k := by
  have hpt : ∀ y, |edgeProd F P y * Real.exp (J y) - 1|
      ≤ 2 * |edgeProd F P y - 1| + 2 * (A / k) := by
    intro y
    have e : edgeProd F P y * Real.exp (J y) - 1
        = (edgeProd F P y - 1) * Real.exp (J y) + (Real.exp (J y) - 1) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
      exact mul_le_mul_of_nonneg_right (h.exp_le_two hJ y) (abs_nonneg _)
    · have hb := hJ.bound y
      have h1 : |J y| ≤ 1 := (hb.trans (div_k_le_half h.k_A)).trans (by norm_num)
      exact (Real.abs_exp_sub_one_le h1).trans (by linarith)
  refine (condE_mono hpt x).trans ?_
  rw [condE_add, condE_const_mul, condE_const]
  have := h.dev x
  have e : 2 * (6 * (m : ℝ) + A) / k = 2 * (6 * m / k) + 2 * (A / k) := by ring
  rw [e]; linarith

/-- One direction of the Lipschitz estimate, by the tangent inequality `e^t ≥ 1 + t`. -/
theorem SmallBag.log_condE_sub_le (h : SmallBag S F P m A) (hJ : SmallWeight S A J)
    (hJ' : SmallWeight S A J') {η : ℝ} (hη : ∀ x, |J x - J' x| ≤ η) (x : V → Fin k) :
    Real.log (condE S (fun y => edgeProd F P y * Real.exp (J y)) x)
      - Real.log (condE S (fun y => edgeProd F P y * Real.exp (J' y)) x)
      ≤ 4 * (6 * m + A) / k * η := by
  have hk := k_pos (k := k)
  set u := condE S (fun y => edgeProd F P y * Real.exp (J y)) x with hu
  set w := condE S (fun y => edgeProd F P y * Real.exp (J' y)) x with hw
  have hu2 : 1 / 2 ≤ u := h.half_le_condE hJ x
  have hw2 : 1 / 2 ≤ w := h.half_le_condE hJ' x
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hη x)
  -- the first-order term
  set D := condE S (fun y => (edgeProd F P y * Real.exp (J y)) * (J' y - J y)) x with hD
  have hD1 : |D| ≤ 2 * (6 * m + A) / k * η := by
    have e : D = condE S (fun y => (edgeProd F P y * Real.exp (J y) - 1) * (J' y - J y)) x := by
      have h1 : ∀ y : V → Fin k, (edgeProd F P y * Real.exp (J y)) * (J' y - J y)
          = (edgeProd F P y * Real.exp (J y) - 1) * (J' y - J y) + (J' y - J y) := by
        intro y; ring
      rw [hD]
      simp only [h1]
      rw [condE_add S (fun y => (edgeProd F P y * Real.exp (J y) - 1) * (J' y - J y)),
        condE_sub, hJ.mean, hJ'.mean]
      ring
    rw [e]
    refine (abs_condE_le S _ x).trans ?_
    have hpt : ∀ y, |(edgeProd F P y * Real.exp (J y) - 1) * (J' y - J y)|
        ≤ η * |edgeProd F P y * Real.exp (J y) - 1| := by
      intro y
      rw [abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_sub_comm]; exact hη y
    refine (condE_mono hpt x).trans ?_
    rw [condE_const_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (h.condE_abs_sub_one_le hJ x) hη0
  -- `w ≥ u exp (D / u)`
  have hu0 : 0 < u := by linarith
  have hw0 : 0 < w := by linarith
  have key : u * Real.exp (D / u) ≤ w := by
    have hpt : ∀ y, Real.exp (D / u) * ((edgeProd F P y * Real.exp (J y)) * (1 - D / u)
          + (edgeProd F P y * Real.exp (J y)) * (J' y - J y))
        ≤ edgeProd F P y * Real.exp (J' y) := by
      intro y
      have h0 := edgeProd_nonneg h.adm y
      have h1 := Real.add_one_le_exp (J' y - J y - D / u)
      have e1 : Real.exp (J' y)
          = Real.exp (J y) * (Real.exp (D / u) * Real.exp (J' y - J y - D / u)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [e1]
      have h2 : 0 ≤ edgeProd F P y * Real.exp (J y) * Real.exp (D / u) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 h2]
    have h3 := condE_mono (S := S) hpt x
    rw [condE_const_mul, condE_add] at h3
    have h4 : condE S (fun y => (edgeProd F P y * Real.exp (J y)) * (1 - D / u)) x
        = (1 - D / u) * u := by
      simp only [mul_comm _ (1 - D / u)]
      exact condE_const_mul S _ _ x
    rw [h4, ← hD, ← hw] at h3
    have h5 : (1 - D / u) * u + D = u := by field_simp; ring
    rw [h5] at h3
    linarith
  have hlog : Real.log u + D / u ≤ Real.log w := by
    rw [← Real.log_exp (D / u), ← Real.log_mul hu0.ne' (Real.exp_pos _).ne']
    exact Real.log_le_log (by positivity) key
  have h6 : -(D / u) ≤ 2 * |D| := by
    rw [← neg_div, div_le_iff₀ hu0]
    nlinarith [neg_abs_le D, abs_nonneg D]
  have e : 4 * (6 * (m : ℝ) + A) / k * η = 2 * (2 * (6 * m + A) / k * η) := by ring
  rw [e]
  linarith

/-- **The Lipschitz version of (8).** -/
theorem SmallBag.abs_log_condE_sub_le (h : SmallBag S F P m A) (hJ : SmallWeight S A J)
    (hJ' : SmallWeight S A J') {η : ℝ} (hη : ∀ x, |J x - J' x| ≤ η) (x : V → Fin k) :
    |Real.log (condE S (fun y => edgeProd F P y * Real.exp (J y)) x)
      - Real.log (condE S (fun y => edgeProd F P y * Real.exp (J' y)) x)|
      ≤ 4 * (6 * m + A) / k * η := by
  rw [abs_le]
  constructor
  · have := h.log_condE_sub_le hJ' hJ (η := η) (fun y => by rw [abs_sub_comm]; exact hη y) x
    linarith
  · exact h.log_condE_sub_le hJ hJ' hη x

end Bag

end Outerplanar.Wecc.Dichotomy
