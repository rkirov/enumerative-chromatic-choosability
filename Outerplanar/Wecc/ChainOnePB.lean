/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.PairRowRect

/-!
# The payer inequalities (PB½) and (PB3D)

With `Γ(u, y) = log ((u + y)² / (4 u y)) ≥ 0` (`Gam`):

* `pb_half` — (PB½): `-log (1 - y) + Γ(u, y) ≥ -(1/3) log (1 - u)` for `u, y > 0`, `u + y < 1`;
* `pb3d` — (PB3D) with the constant `27/100`: for `u, v, y > 0`, `u + v + y < 1`,
  `-log (1 - y) + Γ(u, y)/2 + Γ(v, y)/2
     ≥ (27/100) (-log (1 - u - v) + log (1 - u)/2 + log (1 - v)/2)`.

The proof of (PB3D) here is not the paper's: the arithmetic–geometric mean inequality gives
`Γ(u,y)/2 + Γ(v,y)/2 ≥ max(0, log ((u + v + y) / (4 y)) / 2)` and
`log (1 - u)/2 + log (1 - v)/2 ≤ log (1 - w/2)`, `w = u + v`; the result is decreasing in `y`
for `y ≤ w/3`, which leaves two functions of `w` alone (`pbF1`, `pbF2`), bounded on
finitely many intervals with rational logarithm bounds. The constant `27/100` (instead of the
paper's `3/10`) suffices for `k ≥ 10`.

## Provenance

`ai_research_notes/k24free/FABLE_WHEELS.md`, §2.1 (Lemma (PB3D)) and `FABLE_SIT.md` §4.2 (Lemma PB,
(PB½), proof followed here), refereed in `REFEREE_WHEELS.md` and `REFEREE_SIT.md`. The reduction of
(PB3D) to `pbF1`, `pbF2` is new here (Claude).

Formalized by Claude.
-/

namespace Outerplanar.Wecc

open Real

/-- `Γ(u, y) = log ((u + y)² / (4 u y))`. -/
noncomputable def Gam (u y : ℝ) : ℝ := 2 * Real.log ((u + y) / 2) - Real.log u - Real.log y

theorem gam_nonneg {u y : ℝ} (hu : 0 < u) (hy : 0 < y) : 0 ≤ Gam u y := by
  unfold Gam
  have h : u * y ≤ ((u + y) / 2) ^ 2 := by nlinarith [sq_nonneg (u - y)]
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_mul hu.ne' hy.ne', Real.log_pow] at h2
  push_cast at h2
  linarith

theorem log_le_smooth {x : ℝ} (hx : 0 < x) (e : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :
    Real.log x ≤ logUp e + x / smoothZ e - 1 := by
  have hz := smoothZ_pos e
  have h := Real.log_le_sub_one_of_pos (div_pos hx hz)
  rw [Real.log_div hx.ne' hz.ne'] at h
  linarith [log_smoothZ_le e]

theorem log_ge_smooth {x : ℝ} (hx : 0 < x) (e : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :
    logLo e + 1 - smoothZ e / x ≤ Real.log x := by
  have hz := smoothZ_pos e
  have h := Real.log_le_sub_one_of_pos (div_pos hz hx)
  rw [Real.log_div hz.ne' hx.ne'] at h
  linarith [logLo_le_log e]

/-! ### (PB½) -/

theorem pb_half_poly {u y a : ℝ} (hu : 0 < u) (hy : 0 < y) (ha : 0 < a) (ha3 : a ^ 3 = 1 - u)
    (huy : u + y < 1) : 4 * u * y * (1 - y) ≤ a * (u + y) ^ 2 := by
  rcases le_or_gt u (4 / 5) with h | h
  · have hp : 1 ≤ (a * (1 + u)) ^ 3 := by
      rw [mul_pow, ha3]
      have : 0 ≤ 2 - 2 * u ^ 2 - u ^ 3 := by nlinarith [mul_pos hu hu, mul_pos (mul_pos hu hu) hu]
      nlinarith [mul_nonneg hu.le this]
    have h1 : 1 ≤ a * (1 + u) := by
      by_contra hc
      push Not at hc
      have h0 : 0 ≤ a * (1 + u) := by positivity
      have : (a * (1 + u)) ^ 3 < 1 := by
        calc (a * (1 + u)) ^ 3 < 1 ^ 3 := by gcongr
          _ = 1 := by norm_num
      linarith
    have h4 : 0 < a + 4 * u := by linarith
    have key : (a + 4 * u) * (a * (u + y) ^ 2 - 4 * u * y * (1 - y))
        = ((a + 4 * u) * y - u * (2 - a)) ^ 2 + 4 * u ^ 2 * (a * (1 + u) - 1) := by ring
    have hk : 0 ≤ (a + 4 * u) * (a * (u + y) ^ 2 - 4 * u * y * (1 - y)) := by
      rw [key]; exact add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (by linarith))
    have := nonneg_of_mul_nonneg_right (by linarith [hk] : 0 ≤ (a + 4 * u) *
      (a * (u + y) ^ 2 - 4 * u * y * (1 - y))) h4
    have := (mul_nonneg_iff_of_pos_left h4).mp hk
    linarith
  · have ha3' : a ^ 3 < 1 / 5 := by rw [ha3]; linarith
    have ha59 : a < 59 / 100 := by
      by_contra hc
      push Not at hc
      have : (59 / 100 : ℝ) ^ 3 ≤ a ^ 3 := by gcongr
      norm_num at this
      linarith
    have hya : y < a ^ 3 := by rw [ha3]; linarith
    have hu1 : u < 1 := by nlinarith [pow_pos ha 3]
    -- the bracket is negative
    have hbr : (a + 4 * u) * (y + a ^ 3) - 2 * u * (2 - a) ≤ 0 := by
      have e1 : (a + 4 * u) * (y + a ^ 3) ≤ (a + 4 * u) * (2 * a ^ 3) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have e2 : a ^ 4 = a * a ^ 3 := by ring
      have e3 : a * a ^ 3 ≤ 59 / 100 * (1 / 5) :=
        mul_le_mul ha59.le ha3'.le (by positivity) (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left ha3'.le hu.le, mul_le_mul_of_nonneg_left ha59.le hu.le]
    -- the value at y = a³
    have h2ua : 2 * u * a < 1 := by
      have hq : u ^ 3 * (1 - u) ≤ 27 / 256 := by
        nlinarith [mul_nonneg (sq_nonneg (u - 3 / 4))
          (by nlinarith : (0 : ℝ) ≤ u ^ 2 + u / 2 + 3 / 16)]
      have hc : (2 * u * a) ^ 3 < 1 := by
        rw [mul_pow, mul_pow, ha3]; nlinarith
      by_contra hc'
      push Not at hc'
      have : (1 : ℝ) ^ 3 ≤ (2 * u * a) ^ 3 := by gcongr
      linarith
    have hval : 0 ≤ a * (1 - (2 * u * a) ^ 2) := by
      apply mul_nonneg ha.le
      have h0 : 0 < 2 * u * a := by positivity
      nlinarith [mul_lt_mul_of_pos_left h2ua h0]
    have hid : a * (u + y) ^ 2 - 4 * u * y * (1 - y)
        = a * (1 - (2 * u * a) ^ 2) + (y - a ^ 3) * ((a + 4 * u) * (y + a ^ 3) - 2 * u * (2 - a))
          + (a * (u + a ^ 3) ^ 2 - a - 4 * u * a ^ 3 * (1 - a ^ 3) + 4 * u ^ 2 * a ^ 3) := by
      ring
    have hz : a * (u + a ^ 3) ^ 2 - a - 4 * u * a ^ 3 * (1 - a ^ 3) + 4 * u ^ 2 * a ^ 3 = 0 := by
      have : u + a ^ 3 = 1 := by rw [ha3]; ring
      rw [this, show 1 - a ^ 3 = u by rw [ha3]; ring]; ring
    have hneg : 0 ≤ (y - a ^ 3) * ((a + 4 * u) * (y + a ^ 3) - 2 * u * (2 - a)) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) hbr
    linarith

/-- **(PB½)**. -/
theorem pb_half {u y : ℝ} (hu : 0 < u) (hy : 0 < y) (huy : u + y < 1) :
    -Real.log (1 - u) / 3 ≤ -Real.log (1 - y) + Gam u y := by
  have h1u : 0 < 1 - u := by linarith
  have h1y : 0 < 1 - y := by linarith
  set a := (1 - u) ^ ((1 : ℝ) / 3) with hadef
  have ha : 0 < a := Real.rpow_pos_of_pos h1u _
  have ha3 : a ^ 3 = 1 - u := by
    rw [hadef, ← Real.rpow_natCast, ← Real.rpow_mul h1u.le]; norm_num
  have hloga : Real.log a = Real.log (1 - u) / 3 := by
    rw [hadef, Real.log_rpow h1u]; ring
  have hp := pb_half_poly hu hy ha ha3 huy
  have hl := Real.log_le_log (by positivity) hp
  rw [Real.log_mul (by positivity) h1y.ne', Real.log_mul (by positivity) hy.ne',
    Real.log_mul (by norm_num) hu.ne', Real.log_mul ha.ne' (by positivity), Real.log_pow,
    hloga] at hl
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  unfold Gam
  rw [Real.log_div (by positivity) (by norm_num)]
  push_cast at hl
  linarith

/-! ### Two functions of one variable -/

/-- The bound in the region `y ≥ w/3` (and at `y = w/3`). -/
noncomputable def pbF1 (w : ℝ) : ℝ :=
  -Real.log (1 - w / 3) - 27 / 100 * (Real.log (1 - w / 2) - Real.log (1 - w))

/-- The bound at `y = 1 - w`. -/
noncomputable def pbF2 (w : ℝ) : ℝ :=
  -Real.log w - Real.log 2 - Real.log (1 - w) / 2
    - 27 / 100 * (Real.log (1 - w / 2) - Real.log (1 - w))

theorem pbF1_int {a b w : ℝ} (ha : a ≤ w) (hb : w ≤ b) (_ha0 : 0 ≤ a) (hb1 : b < 1)
    (e1 e2 e3 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
    (h : 0 ≤ -(logUp e1 + (1 - a / 3) / smoothZ e1 - 1) - 27 / 100 * (logUp e2
      + (1 - a / 2) / smoothZ e2 - 1) + 27 / 100 * (logLo e3 + 1 - smoothZ e3 / (1 - b))) :
    0 ≤ pbF1 w := by
  unfold pbF1
  have l1 := Real.log_le_log (by linarith) (show 1 - w / 3 ≤ 1 - a / 3 by linarith)
  have l2 := Real.log_le_log (by linarith) (show 1 - w / 2 ≤ 1 - a / 2 by linarith)
  have l3 := Real.log_le_log (by linarith) (show 1 - b ≤ 1 - w by linarith)
  have m1 := log_le_smooth (show 0 < 1 - a / 3 by linarith) e1
  have m2 := log_le_smooth (show 0 < 1 - a / 2 by linarith) e2
  have m3 := log_ge_smooth (show 0 < 1 - b by linarith) e3
  linarith

theorem pbF2_int {a b w : ℝ} (ha : a ≤ w) (hb : w ≤ b) (ha0 : 0 < a) (hb1 : b < 1)
    (e1 e2 e3 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
    (h : 0 ≤ -(logUp e1 + b / smoothZ e1 - 1) - 0.6931471808 + (27 / 100 - 1 / 2) * (logUp e2
      + (1 - a) / smoothZ e2 - 1) - 27 / 100 * (logUp e3 + (1 - a / 2) / smoothZ e3 - 1)) :
    0 ≤ pbF2 w := by
  unfold pbF2
  have l1 := Real.log_le_log (by linarith) hb
  have l2 := Real.log_le_log (by linarith) (show 1 - w ≤ 1 - a by linarith)
  have l3 := Real.log_le_log (by linarith) (show 1 - w / 2 ≤ 1 - a / 2 by linarith)
  have m1 := log_le_smooth (show 0 < b by linarith) e1
  have m2 := log_le_smooth (show 0 < 1 - a by linarith) e2
  have m3 := log_le_smooth (show 0 < 1 - a / 2 by linarith) e3
  have := Real.log_two_lt_d9
  linarith

theorem pbF1_nonneg {w : ℝ} (hw0 : 0 < w) (hw : w ≤ 3 / 4) : 0 ≤ pbF1 w := by
  rcases le_or_gt w (4 / 7) with ha | ha
  · unfold pbF1
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 - w / 3 by linarith)
    have h2 := Real.log_le_sub_one_of_pos
      (show 0 < (1 - w / 2) / (1 - w) by apply div_pos <;> linarith)
    rw [Real.log_div (by linarith) (by linarith)] at h2
    have h3 : (1 - w / 2) / (1 - w) - 1 ≤ 7 / 6 * w := by
      rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have ha := ha.le
  rcases le_or_gt w (3 / 5 : ℝ) with h0 | h0
  · exact pbF1_int (a := (4 / 7 : ℝ)) (b := (3 / 5 : ℝ)) ha h0
      (by norm_num) (by norm_num) (0, 4, 0, 2, 0, 2) (0, 6, 0, 10, 0, 0)
      (1, 0, 0, 0, 0, 1) (by norm_num [logUp, logLo, smoothZ])
  rcases le_or_gt w (5 / 8 : ℝ) with h1 | h1
  · exact pbF1_int (a := (3 / 5 : ℝ)) (b := (5 / 8 : ℝ)) h0.le h1
      (by norm_num) (by norm_num) (2, 0, 0, 0, 0, 1) (9, 0, 0, 0, 6, 0)
      (0, 1, 0, 3, 0, 0) (by norm_num [logUp, logLo, smoothZ])
  rcases le_or_gt w (2 / 3 : ℝ) with h2 | h2
  · exact pbF1_int (a := (5 / 8 : ℝ)) (b := (2 / 3 : ℝ)) h1.le h2
      (by norm_num) (by norm_num) (0, 4, 1, 9, 0, 0) (2, 0, 3, 0, 6, 0)
      (0, 0, 0, 0, 1, 0) (by norm_num [logUp, logLo, smoothZ])
  rcases le_or_gt w (7 / 10 : ℝ) with h3 | h3
  · exact pbF1_int (a := (2 / 3 : ℝ)) (b := (7 / 10 : ℝ)) h2.le h3
      (by norm_num) (by norm_num) (1, 5, 0, 0, 0, 4) (1, 0, 0, 0, 1, 0)
      (0, 1, 0, 1, 0, 1) (by norm_num [logUp, logLo, smoothZ])
  rcases le_or_gt w (18 / 25 : ℝ) with h4 | h4
  · exact pbF1_int (a := (7 / 10 : ℝ)) (b := (18 / 25 : ℝ)) h3.le h4
      (by norm_num) (by norm_num) (5, 1, 0, 0, 0, 3) (0, 0, 3, 6, 1, 0)
      (0, 2, 0, 5, 0, 0) (by norm_num [logUp, logLo, smoothZ])
  exact pbF1_int (a := (18 / 25 : ℝ)) (b := (3 / 4 : ℝ)) h4.le hw
    (by norm_num) (by norm_num) (0, 5, 0, 6, 0, 1) (4, 0, 0, 0, 0, 2)
    (0, 0, 0, 2, 0, 0) (by norm_num [logUp, logLo, smoothZ])

theorem pbF2_nonneg {w : ℝ} (hw : 3 / 4 ≤ w) (hw1 : w < 1) : 0 ≤ pbF2 w := by
  rcases le_or_gt w (24 / 25) with hb | hb
  · have ha := hw
    rcases le_or_gt w (77 / 100 : ℝ) with h0 | h0
    · exact pbF2_int (a := (3 / 4 : ℝ)) (b := (77 / 100 : ℝ)) ha h0
        (by norm_num) (by norm_num) (0, 0, 3, 1, 4, 0) (0, 0, 0, 2, 0, 0)
        (0, 0, 1, 3, 0, 0) (by norm_num [logUp, logLo, smoothZ])
    rcases le_or_gt w (79 / 100 : ℝ) with h1 | h1
    · exact pbF2_int (a := (77 / 100 : ℝ)) (b := (79 / 100 : ℝ)) h0.le h1
        (by norm_num) (by norm_num) (6, 0, 0, 0, 4, 0) (4, 2, 0, 0, 0, 4)
        (7, 1, 0, 0, 0, 4) (by norm_num [logUp, logLo, smoothZ])
    rcases le_or_gt w (81 / 100 : ℝ) with h2 | h2
    · exact pbF2_int (a := (79 / 100 : ℝ)) (b := (81 / 100 : ℝ)) h1.le h2
        (by norm_num) (by norm_num) (0, 4, 0, 2, 0, 2) (8, 0, 0, 0, 5, 1)
        (0, 5, 0, 4, 0, 2) (by norm_num [logUp, logLo, smoothZ])
    rcases le_or_gt w (83 / 100 : ℝ) with h3 | h3
    · exact pbF2_int (a := (81 / 100 : ℝ)) (b := (83 / 100 : ℝ)) h2.le h3
        (by norm_num) (by norm_num) (0, 0, 1, 1, 1, 0) (0, 5, 0, 8, 0, 1)
        (0, 5, 1, 11, 0, 0) (by norm_num [logUp, logLo, smoothZ])
    rcases le_or_gt w (17 / 20 : ℝ) with h4 | h4
    · exact pbF2_int (a := (83 / 100 : ℝ)) (b := (17 / 20 : ℝ)) h3.le h4
        (by norm_num) (by norm_num) (6, 0, 0, 0, 1, 2) (6, 0, 0, 0, 1, 3)
        (8, 0, 1, 0, 7, 0) (by norm_num [logUp, logLo, smoothZ])
    rcases le_or_gt w (22 / 25 : ℝ) with h5 | h5
    · exact pbF2_int (a := (17 / 20 : ℝ)) (b := (22 / 25 : ℝ)) h4.le h5
        (by norm_num) (by norm_num) (0, 2, 2, 8, 0, 0) (0, 1, 0, 2, 0, 1)
        (3, 2, 0, 0, 0, 3) (by norm_num [logUp, logLo, smoothZ])
    rcases le_or_gt w (23 / 25 : ℝ) with h6 | h6
    · exact pbF2_int (a := (22 / 25 : ℝ)) (b := (23 / 25 : ℝ)) h5.le h6
        (by norm_num) (by norm_num) (6, 2, 0, 0, 0, 4) (0, 1, 0, 0, 0, 2)
        (0, 2, 0, 4, 0, 0) (by norm_num [logUp, logLo, smoothZ])
    exact pbF2_int (a := (23 / 25 : ℝ)) (b := (24 / 25 : ℝ)) h6.le hb
      (by norm_num) (by norm_num) (3, 1, 0, 0, 0, 2) (1, 0, 0, 0, 0, 2)
      (0, 3, 0, 1, 0, 2) (by norm_num [logUp, logLo, smoothZ])
  · unfold pbF2
    have l1 : Real.log w ≤ 0 := Real.log_nonpos (by linarith) hw1.le
    have l2 : Real.log (1 - w) ≤ Real.log (1 / 25) := Real.log_le_log (by linarith) (by linarith)
    have l3 : Real.log (1 - w / 2) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    have l4 : Real.log (1 / 25 : ℝ) = -(2 * Real.log 5) := by
      rw [one_div, Real.log_inv, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    have := Real.log_five_gt_d9
    nlinarith

/-! ### (PB3D) -/

theorem pb_mono_y {w y y' : ℝ} (hy : 0 < y) (hyy : y ≤ y') (h3 : 3 * y' ≤ w) (h1 : y' + w ≤ 1) :
    -Real.log (1 - y') + (Real.log (w + y') - Real.log y') / 2
      ≤ -Real.log (1 - y) + (Real.log (w + y) - Real.log y) / 2 := by
  have hy4 : y' ≤ 1 / 4 := by linarith
  have hA : 0 ≤ (1 - 2 * y') ^ 2 - y' ^ 2 := by nlinarith
  have hA' : (1 - 2 * y') ^ 2 - y' ^ 2 ≤ (1 - y - y') ^ 2 - y * y' := by nlinarith
  have hB : y * y' * (2 - y - y') ≤ 2 * y' ^ 2 := by nlinarith [mul_pos hy hy]
  have hq : 0 ≤ 3 - 14 * y' + 9 * y' ^ 2 := by nlinarith
  have hC : 0 ≤ w * ((1 - y - y') ^ 2 - y * y') - y * y' * (2 - y - y') := by
    have e1 : 3 * y' * ((1 - 2 * y') ^ 2 - y' ^ 2) ≤ w * ((1 - y - y') ^ 2 - y * y') :=
      mul_le_mul h3 hA' hA (by linarith)
    nlinarith
  have hD : (w + y') * y * (1 - y) ^ 2 ≤ (w + y) * y' * (1 - y') ^ 2 := by
    have : (w + y) * y' * (1 - y') ^ 2 - (w + y') * y * (1 - y) ^ 2
        = (y' - y) * (w * ((1 - y - y') ^ 2 - y * y') - y * y' * (2 - y - y')) := by ring
    nlinarith [mul_nonneg (sub_nonneg.mpr hyy) hC]
  have hy' : 0 < y' := by linarith
  have h1y : 0 < 1 - y := by linarith
  have h1y' : 0 < 1 - y' := by linarith
  have hw : 0 < w := by linarith
  have hl := Real.log_le_log (by positivity) hD
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hy.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hy'.ne',
    Real.log_pow, Real.log_pow] at hl
  push_cast at hl
  linarith

/-- **(PB3D)** with the constant `27/100`. -/
theorem pb3d {u v y : ℝ} (hu : 0 < u) (hv : 0 < v) (hy : 0 < y) (h : u + v + y < 1) :
    27 / 100 * (-Real.log (1 - u - v) + Real.log (1 - u) / 2 + Real.log (1 - v) / 2)
      ≤ -Real.log (1 - y) + Gam u y / 2 + Gam v y / 2 := by
  obtain ⟨w, hw⟩ : ∃ w, w = u + v := ⟨_, rfl⟩
  have hw0 : 0 < w := by linarith
  -- the row part
  have S1 : Real.log (1 - u) / 2 + Real.log (1 - v) / 2 ≤ Real.log (1 - w / 2) := by
    have hp : (1 - u) * (1 - v) ≤ (1 - w / 2) ^ 2 := by rw [hw]; nlinarith [sq_nonneg (u - v)]
    have := Real.log_le_log (by nlinarith) hp
    rw [Real.log_mul (by linarith) (by linarith), Real.log_pow] at this
    push_cast at this
    linarith
  have huv : 1 - u - v = 1 - w := by rw [hw]; ring
  rw [huv]
  -- the Γ part
  have Q0 : 0 ≤ Gam u y / 2 + Gam v y / 2 := by
    have := gam_nonneg hu hy; have := gam_nonneg hv hy; linarith
  have Q1 : (Real.log (w + y) - Real.log y) / 2 - Real.log 2
      ≤ Gam u y / 2 + Gam v y / 2 := by
    have hp : 4 * (u * v) * (y * (w + y)) ≤ ((u + y) * (v + y)) ^ 2 := by
      rw [hw]; nlinarith [sq_nonneg (u * v - y * (u + v + y))]
    have := Real.log_le_log (by positivity) hp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_mul hu.ne' hv.ne', Real.log_mul hy.ne' (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (by positivity)] at this
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    unfold Gam
    rw [Real.log_div (by positivity) (by norm_num), Real.log_div (by positivity) (by norm_num)]
    push_cast at this
    linarith
  have hc : (0 : ℝ) ≤ 27 / 100 := by norm_num
  have S1' := mul_le_mul_of_nonneg_left S1 hc
  rcases le_or_gt (w / 3) y with hyw | hyw
  · -- `y ≥ w/3`
    have hw34 : w ≤ 3 / 4 := by linarith
    have hF := pbF1_nonneg hw0 hw34
    unfold pbF1 at hF
    have := Real.log_le_log (by linarith) (show 1 - y ≤ 1 - w / 3 by linarith)
    linarith
  rcases le_or_gt w (3 / 4) with hw34 | hw34
  · have hm := pb_mono_y (w := w) (y' := w / 3) hy hyw.le (by linarith) (by linarith)
    have e : Real.log (w + w / 3) - Real.log (w / 3) = 2 * Real.log 2 := by
      rw [← Real.log_div (by positivity) (by positivity),
        show (w + w / 3) / (w / 3) = 2 ^ 2 by field_simp; norm_num, Real.log_pow]; norm_num
    have hF := pbF1_nonneg hw0 hw34
    unfold pbF1 at hF
    linarith
  · have hyw' : y ≤ 1 - w := by linarith
    have hm := pb_mono_y (y' := 1 - w) (w := w) hy hyw' (by linarith) (by linarith)
    rw [show w + (1 - w) = 1 by ring, Real.log_one, show 1 - (1 - w) = w by ring] at hm
    have hF := pbF2_nonneg hw34.le (by linarith)
    unfold pbF2 at hF
    linarith

end Outerplanar.Wecc
