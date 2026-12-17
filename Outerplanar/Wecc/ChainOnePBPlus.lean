/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.ChainOnePB

/-!
# (PB3D_γ): the payer inequality of Lemma CH1⁺

For `u, v, y > 0`, `u + v + y < 1` (`pb3d_plus`):
`-log (1 - y) + (23/20) (Γ(u, y)/2 + Γ(v, y)/2)
   ≥ (31/100) (-log (1 - u - v) + log (1 - u)/2 + log (1 - v)/2)`.

The proof is that of `pb3d` (`ChainOnePB.lean`) with the factor `γ = 23/20` on the `Γ` part:
the two one-variable functions become `pbG1`, `pbG2`, bounded on finitely many intervals with
rational logarithm bounds (the margins are ≈ 0.0036, at `w = 3/4`).

## Provenance

`ai_research_notes/k24free/FABLE_WHEELS.md`, §2.1, Lemma CH1⁺ ((PB3D_γ) with `γ = 1.16`,
`c = 0.31`; here `γ = 23/20`), refereed in `REFEREE_WHEELS.md`. The reduction to `pbG1`, `pbG2`
is that of `pb3d` (Claude).

Formalized by Claude.
-/

namespace Outerplanar.Wecc

open Real

/-- The bound in the region `y ≥ w/3`, constant `31/100`. -/
noncomputable def pbG1 (w : ℝ) : ℝ :=
  -Real.log (1 - w / 3) - 31 / 100 * (Real.log (1 - w / 2) - Real.log (1 - w))

/-- The bound at `y = 1 - w`, with `γ = 23/20`. -/
noncomputable def pbG2 (w : ℝ) : ℝ :=
  -Real.log w - 23 / 20 * Real.log 2 - 23 / 40 * Real.log (1 - w)
    - 31 / 100 * (Real.log (1 - w / 2) - Real.log (1 - w))

theorem pbG1_int {a b w : ℝ} (ha : a ≤ w) (hb : w ≤ b) (_ha0 : 0 ≤ a) (hb1 : b < 1)
    (e1 e2 e3 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
    (h : 0 ≤ -(logUp e1 + (1 - a / 3) / smoothZ e1 - 1) - 31 / 100 * (logUp e2
      + (1 - a / 2) / smoothZ e2 - 1) + 31 / 100 * (logLo e3 + 1 - smoothZ e3 / (1 - b))) :
    0 ≤ pbG1 w := by
  unfold pbG1
  have l1 := Real.log_le_log (by linarith) (show 1 - w / 3 ≤ 1 - a / 3 by linarith)
  have l2 := Real.log_le_log (by linarith) (show 1 - w / 2 ≤ 1 - a / 2 by linarith)
  have l3 := Real.log_le_log (by linarith) (show 1 - b ≤ 1 - w by linarith)
  have m1 := log_le_smooth (show 0 < 1 - a / 3 by linarith) e1
  have m2 := log_le_smooth (show 0 < 1 - a / 2 by linarith) e2
  have m3 := log_ge_smooth (show 0 < 1 - b by linarith) e3
  linarith

theorem pbG2_int {a b w : ℝ} (ha : a ≤ w) (hb : w ≤ b) (ha0 : 0 < a) (hb1 : b < 1)
    (e1 e2 e3 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
    (h : 0 ≤ -(logUp e1 + b / smoothZ e1 - 1) - 23 / 20 * 0.6931471808
      + (31 / 100 - 23 / 40) * (logUp e2 + (1 - a) / smoothZ e2 - 1)
      - 31 / 100 * (logUp e3 + (1 - a / 2) / smoothZ e3 - 1)) :
    0 ≤ pbG2 w := by
  unfold pbG2
  have l1 := Real.log_le_log (by linarith) hb
  have l2 := Real.log_le_log (by linarith) (show 1 - w ≤ 1 - a by linarith)
  have l3 := Real.log_le_log (by linarith) (show 1 - w / 2 ≤ 1 - a / 2 by linarith)
  have m1 := log_le_smooth (show 0 < b by linarith) e1
  have m2 := log_le_smooth (show 0 < 1 - a by linarith) e2
  have m3 := log_le_smooth (show 0 < 1 - a / 2 by linarith) e3
  have := Real.log_two_lt_d9
  linarith

theorem pbG1_nonneg {w : ℝ} (hw0 : 0 < w) (hb : w ≤ 3 / 4) : 0 ≤ pbG1 w := by
  rcases le_or_gt w (1 / 2) with ha | ha
  · unfold pbG1
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 - w / 3 by linarith)
    have h2 := Real.log_le_sub_one_of_pos
      (show 0 < (1 - w / 2) / (1 - w) by apply div_pos <;> linarith)
    rw [Real.log_div (by linarith) (by linarith)] at h2
    have h3 : (1 - w / 2) / (1 - w) - 1 ≤ w := by
      rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have ha := ha.le
  rcases le_or_gt w (281 / 500 : ℝ) with h0 | h0
  · exact pbG1_int (a := (1 / 2 : ℝ)) (b := (281 / 500 : ℝ)) ha h0
      (by norm_num) (by norm_num) (0, 0, 1, 1, 1, 0) (0, 1, 0, 2, 0, 0)
      (6, 0, 1, 0, 6, 0) (by norm_num [logUp, logLo, smoothZ])
  rcases le_or_gt w (5 / 8 : ℝ) with h1 | h1
  · exact pbG1_int (a := (281 / 500 : ℝ)) (b := (5 / 8 : ℝ)) h0.le h1
      (by norm_num) (by norm_num) (0, 0, 4, 8, 1, 0) (1, 2, 0, 0, 0, 2)
      (0, 1, 0, 3, 0, 0) (by norm_num [logUp, logLo, smoothZ])
  rcases le_or_gt w (82 / 125 : ℝ) with h2 | h2
  · exact pbG1_int (a := (5 / 8 : ℝ)) (b := (82 / 125 : ℝ)) h1.le h2
      (by norm_num) (by norm_num) (0, 4, 1, 9, 0, 0) (2, 0, 3, 0, 6, 0)
      (1, 0, 3, 0, 6, 0) (by norm_num [logUp, logLo, smoothZ])
  rcases le_or_gt w (86 / 125 : ℝ) with h3 | h3
  · exact pbG1_int (a := (82 / 125 : ℝ)) (b := (86 / 125 : ℝ)) h2.le h3
      (by norm_num) (by norm_num) (0, 0, 2, 5, 0, 0) (0, 3, 0, 3, 0, 1)
      (0, 0, 1, 4, 0, 0) (by norm_num [logUp, logLo, smoothZ])
  rcases le_or_gt w (88 / 125 : ℝ) with h4 | h4
  · exact pbG1_int (a := (86 / 125 : ℝ)) (b := (88 / 125 : ℝ)) h3.le h4
      (by norm_num) (by norm_num) (0, 0, 3, 1, 4, 0) (5, 0, 1, 0, 5, 0)
      (3, 0, 0, 0, 3, 0) (by norm_num [logUp, logLo, smoothZ])
  rcases le_or_gt w (719 / 1000 : ℝ) with h5 | h5
  · exact pbG1_int (a := (88 / 125 : ℝ)) (b := (719 / 1000 : ℝ)) h4.le h5
      (by norm_num) (by norm_num) (5, 1, 0, 0, 0, 3) (0, 4, 0, 0, 0, 3)
      (0, 2, 0, 5, 0, 0) (by norm_num [logUp, logLo, smoothZ])
  rcases le_or_gt w (367 / 500 : ℝ) with h6 | h6
  · exact pbG1_int (a := (719 / 1000 : ℝ)) (b := (367 / 500 : ℝ)) h5.le h6
      (by norm_num) (by norm_num) (0, 5, 0, 6, 0, 1) (4, 0, 0, 0, 0, 2)
      (2, 0, 0, 0, 1, 1) (by norm_num [logUp, logLo, smoothZ])
  rcases le_or_gt w (371 / 500 : ℝ) with h7 | h7
  · exact pbG1_int (a := (367 / 500 : ℝ)) (b := (371 / 500 : ℝ)) h6.le h7
      (by norm_num) (by norm_num) (9, 0, 0, 0, 3, 2) (0, 4, 0, 7, 0, 0)
      (0, 0, 3, 1, 5, 0) (by norm_num [logUp, logLo, smoothZ])
  rcases le_or_gt w (373 / 500 : ℝ) with h8 | h8
  · exact pbG1_int (a := (371 / 500 : ℝ)) (b := (373 / 500 : ℝ)) h7.le h8
      (by norm_num) (by norm_num) (0, 1, 0, 2, 0, 0) (8, 0, 0, 0, 4, 1)
      (0, 4, 0, 6, 0, 1) (by norm_num [logUp, logLo, smoothZ])
  exact pbG1_int (a := (373 / 500 : ℝ)) (b := (3 / 4 : ℝ)) h8.le hb
    (by norm_num) (by norm_num) (0, 1, 0, 2, 0, 0) (0, 0, 1, 3, 0, 0)
    (0, 0, 0, 2, 0, 0) (by norm_num [logUp, logLo, smoothZ])

theorem pbG2_nonneg {w : ℝ} (hw : 3 / 4 ≤ w) (hw1 : w < 1) : 0 ≤ pbG2 w := by
  rcases le_or_gt w (24 / 25) with hb | hb
  swap
  · unfold pbG2
    have l1 : Real.log w ≤ 0 := Real.log_nonpos (by linarith) hw1.le
    have l2 : Real.log (1 - w) ≤ Real.log (1 / 25) := Real.log_le_log (by linarith) (by linarith)
    have l3 : Real.log (1 - w / 2) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    have l4 : Real.log (1 / 25 : ℝ) = -(2 * Real.log 5) := by
      rw [one_div, Real.log_inv, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    have := Real.log_five_gt_d9
    nlinarith
  rcases le_or_gt w (94 / 125 : ℝ) with h0 | h0
  · exact pbG2_int (a := (3 / 4 : ℝ)) (b := (94 / 125 : ℝ)) hw h0
      (by norm_num) (by norm_num) (0, 1, 0, 2, 0, 0) (0, 0, 0, 2, 0, 0)
      (0, 0, 1, 3, 0, 0) (by norm_num [logUp, logLo, smoothZ])
  rcases le_or_gt w (753 / 1000 : ℝ) with h1 | h1
  · exact pbG2_int (a := (94 / 125 : ℝ)) (b := (753 / 1000 : ℝ)) h0.le h1
      (by norm_num) (by norm_num) (0, 1, 0, 2, 0, 0) (2, 0, 1, 0, 4, 0)
      (0, 0, 1, 3, 0, 0) (by norm_num [logUp, logLo, smoothZ])
  rcases le_or_gt w (377 / 500 : ℝ) with h2 | h2
  · exact pbG2_int (a := (753 / 1000 : ℝ)) (b := (377 / 500 : ℝ)) h1.le h2
      (by norm_num) (by norm_num) (0, 1, 0, 2, 0, 0) (2, 0, 1, 0, 4, 0)
      (0, 0, 1, 3, 0, 0) (by norm_num [logUp, logLo, smoothZ])
  rcases le_or_gt w (189 / 250 : ℝ) with h3 | h3
  · exact pbG2_int (a := (377 / 500 : ℝ)) (b := (189 / 250 : ℝ)) h2.le h3
      (by norm_num) (by norm_num) (9, 0, 0, 0, 3, 2) (2, 0, 1, 0, 4, 0)
      (0, 0, 1, 3, 0, 0) (by norm_num [logUp, logLo, smoothZ])
  rcases le_or_gt w (379 / 500 : ℝ) with h4 | h4
  · exact pbG2_int (a := (189 / 250 : ℝ)) (b := (379 / 500 : ℝ)) h3.le h4
      (by norm_num) (by norm_num) (9, 0, 0, 0, 3, 2) (0, 0, 3, 9, 0, 0)
      (0, 0, 1, 3, 0, 0) (by norm_num [logUp, logLo, smoothZ])
  rcases le_or_gt w (19 / 25 : ℝ) with h5 | h5
  · exact pbG2_int (a := (379 / 500 : ℝ)) (b := (19 / 25 : ℝ)) h4.le h5
      (by norm_num) (by norm_num) (0, 5, 0, 6, 0, 1) (0, 0, 4, 5, 4, 0)
      (1, 0, 2, 0, 4, 0) (by norm_num [logUp, logLo, smoothZ])
  rcases le_or_gt w (381 / 500 : ℝ) with h6 | h6
  · exact pbG2_int (a := (19 / 25 : ℝ)) (b := (381 / 500 : ℝ)) h5.le h6
      (by norm_num) (by norm_num) (0, 5, 0, 6, 0, 1) (1, 1, 0, 0, 0, 2)
      (1, 0, 2, 0, 4, 0) (by norm_num [logUp, logLo, smoothZ])
  rcases le_or_gt w (763 / 1000 : ℝ) with h7 | h7
  · exact pbG2_int (a := (381 / 500 : ℝ)) (b := (763 / 1000 : ℝ)) h6.le h7
      (by norm_num) (by norm_num) (0, 5, 0, 6, 0, 1) (0, 5, 0, 10, 0, 0)
      (1, 0, 2, 0, 4, 0) (by norm_num [logUp, logLo, smoothZ])
  rcases le_or_gt w (191 / 250 : ℝ) with h8 | h8
  · exact pbG2_int (a := (763 / 1000 : ℝ)) (b := (191 / 250 : ℝ)) h7.le h8
      (by norm_num) (by norm_num) (5, 1, 0, 0, 0, 3) (5, 0, 0, 0, 3, 1)
      (1, 0, 2, 0, 4, 0) (by norm_num [logUp, logLo, smoothZ])
  rcases le_or_gt w (383 / 500 : ℝ) with h9 | h9
  · exact pbG2_int (a := (191 / 250 : ℝ)) (b := (383 / 500 : ℝ)) h8.le h9
      (by norm_num) (by norm_num) (5, 1, 0, 0, 0, 3) (5, 0, 0, 0, 3, 1)
      (1, 0, 2, 0, 4, 0) (by norm_num [logUp, logLo, smoothZ])
  rcases le_or_gt w (96 / 125 : ℝ) with h10 | h10
  · exact pbG2_int (a := (383 / 500 : ℝ)) (b := (96 / 125 : ℝ)) h9.le h10
      (by norm_num) (by norm_num) (5, 1, 0, 0, 0, 3) (9, 0, 0, 0, 7, 0)
      (1, 0, 2, 0, 4, 0) (by norm_num [logUp, logLo, smoothZ])
  rcases le_or_gt w (77 / 100 : ℝ) with h11 | h11
  · exact pbG2_int (a := (96 / 125 : ℝ)) (b := (77 / 100 : ℝ)) h10.le h11
      (by norm_num) (by norm_num) (0, 0, 3, 1, 4, 0) (0, 0, 2, 2, 3, 0)
      (1, 0, 2, 0, 4, 0) (by norm_num [logUp, logLo, smoothZ])
  rcases le_or_gt w (773 / 1000 : ℝ) with h12 | h12
  · exact pbG2_int (a := (77 / 100 : ℝ)) (b := (773 / 1000 : ℝ)) h11.le h12
      (by norm_num) (by norm_num) (0, 0, 3, 1, 4, 0) (4, 2, 0, 0, 0, 4)
      (7, 1, 0, 0, 0, 4) (by norm_num [logUp, logLo, smoothZ])
  rcases le_or_gt w (97 / 125 : ℝ) with h13 | h13
  · exact pbG2_int (a := (773 / 1000 : ℝ)) (b := (97 / 125 : ℝ)) h12.le h13
      (by norm_num) (by norm_num) (1, 5, 0, 0, 0, 4) (8, 0, 0, 0, 2, 3)
      (7, 1, 0, 0, 0, 4) (by norm_num [logUp, logLo, smoothZ])
  rcases le_or_gt w (779 / 1000 : ℝ) with h14 | h14
  · exact pbG2_int (a := (97 / 125 : ℝ)) (b := (779 / 1000 : ℝ)) h13.le h14
      (by norm_num) (by norm_num) (1, 5, 0, 0, 0, 4) (0, 2, 0, 3, 0, 1)
      (0, 0, 4, 10, 0, 0) (by norm_num [logUp, logLo, smoothZ])
  rcases le_or_gt w (391 / 500 : ℝ) with h15 | h15
  · exact pbG2_int (a := (779 / 1000 : ℝ)) (b := (391 / 500 : ℝ)) h14.le h15
      (by norm_num) (by norm_num) (0, 0, 2, 5, 0, 0) (1, 0, 0, 0, 2, 0)
      (0, 0, 4, 10, 0, 0) (by norm_num [logUp, logLo, smoothZ])
  rcases le_or_gt w (393 / 500 : ℝ) with h16 | h16
  · exact pbG2_int (a := (391 / 500 : ℝ)) (b := (393 / 500 : ℝ)) h15.le h16
      (by norm_num) (by norm_num) (6, 0, 0, 0, 4, 0) (0, 0, 3, 6, 2, 0)
      (0, 0, 4, 10, 0, 0) (by norm_num [logUp, logLo, smoothZ])
  rcases le_or_gt w (789 / 1000 : ℝ) with h17 | h17
  · exact pbG2_int (a := (393 / 500 : ℝ)) (b := (789 / 1000 : ℝ)) h16.le h17
      (by norm_num) (by norm_num) (6, 0, 0, 0, 4, 0) (0, 0, 4, 2, 6, 0)
      (0, 5, 0, 4, 0, 2) (by norm_num [logUp, logLo, smoothZ])
  rcases le_or_gt w (99 / 125 : ℝ) with h18 | h18
  · exact pbG2_int (a := (789 / 1000 : ℝ)) (b := (99 / 125 : ℝ)) h17.le h18
      (by norm_num) (by norm_num) (0, 4, 1, 9, 0, 0) (0, 3, 0, 7, 0, 0)
      (0, 5, 0, 4, 0, 2) (by norm_num [logUp, logLo, smoothZ])
  rcases le_or_gt w (199 / 250 : ℝ) with h19 | h19
  · exact pbG2_int (a := (99 / 125 : ℝ)) (b := (199 / 250 : ℝ)) h18.le h19
      (by norm_num) (by norm_num) (2, 0, 0, 0, 0, 1) (0, 0, 1, 3, 1, 0)
      (0, 5, 0, 4, 0, 2) (by norm_num [logUp, logLo, smoothZ])
  rcases le_or_gt w (401 / 500 : ℝ) with h20 | h20
  · exact pbG2_int (a := (199 / 250 : ℝ)) (b := (401 / 500 : ℝ)) h19.le h20
      (by norm_num) (by norm_num) (2, 0, 0, 0, 0, 1) (7, 0, 0, 0, 0, 4)
      (0, 1, 0, 0, 0, 1) (by norm_num [logUp, logLo, smoothZ])
  rcases le_or_gt w (101 / 125 : ℝ) with h21 | h21
  · exact pbG2_int (a := (401 / 500 : ℝ)) (b := (101 / 125 : ℝ)) h20.le h21
      (by norm_num) (by norm_num) (0, 4, 0, 2, 0, 2) (0, 4, 1, 11, 0, 0)
      (0, 1, 0, 0, 0, 1) (by norm_num [logUp, logLo, smoothZ])
  rcases le_or_gt w (163 / 200 : ℝ) with h22 | h22
  · exact pbG2_int (a := (101 / 125 : ℝ)) (b := (163 / 200 : ℝ)) h21.le h22
      (by norm_num) (by norm_num) (0, 0, 4, 8, 1, 0) (3, 1, 0, 0, 0, 3)
      (0, 5, 1, 11, 0, 0) (by norm_num [logUp, logLo, smoothZ])
  rcases le_or_gt w (207 / 250 : ℝ) with h23 | h23
  · exact pbG2_int (a := (163 / 200 : ℝ)) (b := (207 / 250 : ℝ)) h22.le h23
      (by norm_num) (by norm_num) (3, 0, 2, 0, 5, 0) (0, 0, 1, 0, 3, 0)
      (4, 0, 0, 0, 3, 0) (by norm_num [logUp, logLo, smoothZ])
  rcases le_or_gt w (421 / 500 : ℝ) with h24 | h24
  · exact pbG2_int (a := (207 / 250 : ℝ)) (b := (421 / 500 : ℝ)) h23.le h24
      (by norm_num) (by norm_num) (10, 0, 0, 0, 5, 1) (0, 0, 3, 0, 6, 0)
      (0, 1, 2, 7, 0, 0) (by norm_num [logUp, logLo, smoothZ])
  rcases le_or_gt w (171 / 200 : ℝ) with h25 | h25
  · exact pbG2_int (a := (421 / 500 : ℝ)) (b := (171 / 200 : ℝ)) h24.le h25
      (by norm_num) (by norm_num) (0, 7, 0, 9, 0, 1) (6, 0, 0, 0, 4, 1)
      (0, 0, 3, 3, 3, 0) (by norm_num [logUp, logLo, smoothZ])
  rcases le_or_gt w (441 / 500 : ℝ) with h26 | h26
  · exact pbG2_int (a := (171 / 200 : ℝ)) (b := (441 / 500 : ℝ)) h25.le h26
      (by norm_num) (by norm_num) (0, 2, 2, 8, 0, 0) (0, 0, 3, 5, 3, 0)
      (1, 0, 4, 0, 7, 0) (by norm_num [logUp, logLo, smoothZ])
  rcases le_or_gt w (227 / 250 : ℝ) with h27 | h27
  · exact pbG2_int (a := (441 / 500 : ℝ)) (b := (227 / 250 : ℝ)) h26.le h27
      (by norm_num) (by norm_num) (10, 0, 0, 0, 2, 3) (4, 0, 0, 0, 3, 1)
      (0, 0, 1, 0, 2, 0) (by norm_num [logUp, logLo, smoothZ])
  exact pbG2_int (a := (227 / 250 : ℝ)) (b := (24 / 25 : ℝ)) h27.le hb
    (by norm_num) (by norm_num) (3, 1, 0, 0, 0, 2) (3, 0, 2, 0, 7, 0)
    (10, 0, 0, 0, 1, 4) (by norm_num [logUp, logLo, smoothZ])

/-- **(PB3D_γ)** with `γ = 23/20` and the constant `31/100`. -/
theorem pb3d_plus {u v y : ℝ} (hu : 0 < u) (hv : 0 < v) (hy : 0 < y) (h : u + v + y < 1) :
    31 / 100 * (-Real.log (1 - u - v) + Real.log (1 - u) / 2 + Real.log (1 - v) / 2)
      ≤ -Real.log (1 - y) + 23 / 20 * (Gam u y / 2 + Gam v y / 2) := by
  obtain ⟨w, hw⟩ : ∃ w, w = u + v := ⟨_, rfl⟩
  have hw0 : 0 < w := by linarith
  have S1 : Real.log (1 - u) / 2 + Real.log (1 - v) / 2 ≤ Real.log (1 - w / 2) := by
    have hp : (1 - u) * (1 - v) ≤ (1 - w / 2) ^ 2 := by rw [hw]; nlinarith [sq_nonneg (u - v)]
    have := Real.log_le_log (by nlinarith) hp
    rw [Real.log_mul (by linarith) (by linarith), Real.log_pow] at this
    push_cast at this
    linarith
  have huv : 1 - u - v = 1 - w := by rw [hw]; ring
  rw [huv]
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
  have hc : (0 : ℝ) ≤ 31 / 100 := by norm_num
  have S1' := mul_le_mul_of_nonneg_left S1 hc
  rcases le_or_gt (w / 3) y with hyw | hyw
  · have hw34 : w ≤ 3 / 4 := by linarith
    have hF := pbG1_nonneg hw0 hw34
    unfold pbG1 at hF
    have := Real.log_le_log (by linarith) (show 1 - y ≤ 1 - w / 3 by linarith)
    linarith
  -- `Γ` part at least the mean bound, which is `≥ 0` when `y < w/3`
  have hD : 2 * Real.log 2 ≤ Real.log (w + y) - Real.log y := by
    rw [← Real.log_div (by positivity) hy.ne']
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [← h4]
    exact Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hy]; linarith)
  have Q2 : (Real.log (w + y) - Real.log y) / 2 - Real.log 2
      ≤ 23 / 20 * (Gam u y / 2 + Gam v y / 2) := by linarith
  rcases le_or_gt w (3 / 4) with hw34 | hw34
  · have hm := pb_mono_y (w := w) (y' := w / 3) hy hyw.le (by linarith) (by linarith)
    have e : Real.log (w + w / 3) - Real.log (w / 3) = 2 * Real.log 2 := by
      rw [← Real.log_div (by positivity) (by positivity),
        show (w + w / 3) / (w / 3) = 2 ^ 2 by field_simp; norm_num, Real.log_pow]; norm_num
    have hF := pbG1_nonneg hw0 hw34
    unfold pbG1 at hF
    linarith
  · have hyw' : y ≤ 1 - w := by linarith
    have hm := pb_mono_y (y' := 1 - w) (w := w) hy hyw' (by linarith) (by linarith)
    rw [show w + (1 - w) = 1 by ring, Real.log_one, show 1 - (1 - w) = w by ring] at hm
    have h1w : 0 < 1 - w := by linarith
    have hD' : -Real.log (1 - w) ≤ Real.log (w + y) - Real.log y := by
      rw [← Real.log_div (by positivity) hy.ne', ← Real.log_inv]
      refine Real.log_le_log (inv_pos.2 h1w) ?_
      rw [inv_eq_one_div, div_le_div_iff₀ h1w hy]
      nlinarith [mul_nonneg hw0.le (show 0 ≤ 1 - w - y by linarith)]
    have hF := pbG2_nonneg hw34.le (by linarith)
    unfold pbG2 at hF
    linarith

end Outerplanar.Wecc
