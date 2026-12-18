/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Theorem CH₁ for small `k`: certified fixed-point logarithms

`LLo n` and `LUp n` are natural numbers with `LLo n ≤ 2⁶⁴ log n ≤ LUp n` for `n ≥ 1`
(`LLo_le`, `le_LUp`). They write `n = 2^j · (1 + u)/(1 − u)` with `0 ≤ u < 1/3` and sum six
terms of the series `log((1 + u)/(1 − u)) = 2 ∑ u^{2i+1}/(2i+1)`, rounding down (resp. up); the
upper bound adds the geometric bound `9 u^{13} / 52` of the tail. The kernel evaluates them in
the certificates of the role-weight duals.

## Provenance

A device of this formalization of Lemma D (`ai_research_notes/k24free/FABLE_CHAINS.md`, §2.2;
refereed CORRECT in `ai_research_notes/k24free/REFEREE_CHAINS.md`).

Formalized by Claude.
-/

namespace Outerplanar.Wecc

open Finset Real

/-- The fixed-point scale. -/
def FX : ℕ := 2 ^ 64

/-- Ceiling division. -/
def cdiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- `⌊2⁶⁴ · 0.6931471803⌋` and `⌈2⁶⁴ · 0.6931471808⌉`. -/
def L2lo : ℕ := FX * 6931471803 / 10 ^ 10
def L2up : ℕ := cdiv (FX * 6931471808) (10 ^ 10)

/-- Rounded-down partial sums of the series. -/
def serLo (U : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | t + 1, i, Up => 2 * Up / (2 * i + 1) + serLo U t (i + 1) (Up * U * U / (FX * FX))

/-- Rounded-up partial sums of the series, with the tail bound. -/
def serUp (V : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, i, Vp => cdiv (9 * Vp) (4 * (2 * i + 1))
  | t + 1, i, Vp => cdiv (2 * Vp) (2 * i + 1) + serUp V t (i + 1) (cdiv (Vp * V * V) (FX * FX))

/-- A lower bound of `2⁶⁴ log n`. -/
def LLo (n : ℕ) : ℕ :=
  Nat.log2 n * L2lo + serLo ((n - 2 ^ Nat.log2 n) * FX / (n + 2 ^ Nat.log2 n)) 6 0
    ((n - 2 ^ Nat.log2 n) * FX / (n + 2 ^ Nat.log2 n))

/-- An upper bound of `2⁶⁴ log n`. -/
def LUp (n : ℕ) : ℕ :=
  Nat.log2 n * L2up + serUp (cdiv ((n - 2 ^ Nat.log2 n) * FX) (n + 2 ^ Nat.log2 n)) 6 0
    (cdiv ((n - 2 ^ Nat.log2 n) * FX) (n + 2 ^ Nat.log2 n))

theorem le_cdiv_mul {a b : ℕ} (hb : 0 < b) : a ≤ cdiv a b * b := by
  unfold cdiv
  have h1 := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  rw [Nat.mul_comm] at h1
  omega

theorem div_le_cdiv {a b : ℕ} (hb : 0 < b) : (a : ℝ) / b ≤ cdiv a b := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast le_cdiv_mul hb

theorem FX_pos : (0 : ℝ) < FX := by unfold FX; positivity

theorem FXFX_pos : (0 : ℝ) < ((FX * FX : ℕ) : ℝ) := by push_cast; exact mul_pos FX_pos FX_pos

/-- The series terms. -/
noncomputable def lterm (u : ℝ) (m : ℕ) : ℝ := 2 * (1 / (2 * m + 1)) * u ^ (2 * m + 1)

theorem lterm_nonneg {u : ℝ} (hu : 0 ≤ u) (m : ℕ) : 0 ≤ lterm u m := by
  unfold lterm; positivity

theorem serLo_le {U : ℕ} {u : ℝ} (hu : 0 ≤ u) (hU : (U : ℝ) ≤ u * FX) :
    ∀ t i Up : ℕ, (Up : ℝ) ≤ u ^ (2 * i + 1) * FX →
      (serLo U t i Up : ℝ) ≤ FX * ∑ m ∈ range t, lterm u (i + m) := by
  intro t
  induction t with
  | zero => intro i Up _; simp [serLo]
  | succ t ih =>
    intro i Up hUp
    have hF := FX_pos
    have hnext : ((Up * U * U / (FX * FX) : ℕ) : ℝ) ≤ u ^ (2 * (i + 1) + 1) * FX := by
      refine (Nat.cast_div_le).trans ?_
      rw [div_le_iff₀ FXFX_pos]
      push_cast
      have h0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
      have h1 : (Up : ℝ) * U * U ≤ (u ^ (2 * i + 1) * FX) * (u * FX) * (u * FX) := by
        gcongr
      calc (Up : ℝ) * U * U ≤ (u ^ (2 * i + 1) * FX) * (u * FX) * (u * FX) := h1
        _ = u ^ (2 * (i + 1) + 1) * FX * (FX * FX) := by ring
    have h2 : ((2 * Up / (2 * i + 1) : ℕ) : ℝ) ≤ FX * lterm u i := by
      refine (Nat.cast_div_le).trans ?_
      unfold lterm
      push_cast
      rw [div_le_iff₀ (by positivity)]
      field_simp
      nlinarith
    rw [serLo, sum_range_succ', Nat.cast_add, add_zero, mul_add]
    have h3 := ih (i + 1) _ hnext
    have e : ∑ m ∈ range t, lterm u (i + 1 + m) = ∑ m ∈ range t, lterm u (i + (m + 1)) :=
      sum_congr rfl fun m _ => by rw [show i + 1 + m = i + (m + 1) by ring]
    rw [e] at h3
    linarith

theorem tail_le {u : ℝ} (hu : 0 ≤ u) (hu3 : u < 1 / 3) (i : ℕ) {s : ℝ}
    (hs : HasSum (fun m => lterm u (m + i)) s) :
    s ≤ 9 * u ^ (2 * i + 1) / (4 * (2 * i + 1)) := by
  have hu2 : u ^ 2 < 1 := by nlinarith
  have hg := (hasSum_geometric_of_lt_one (sq_nonneg u) hu2).mul_left
    (2 * (1 / (2 * (i : ℝ) + 1)) * u ^ (2 * i + 1))
  have hle := hasSum_le (fun m => ?_) hs hg
  · refine hle.trans ?_
    have h8 : 1 / (1 - u ^ 2) ≤ 9 / 8 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
    have hc : 0 ≤ 2 * (1 / (2 * (i : ℝ) + 1)) * u ^ (2 * i + 1) := by positivity
    calc 2 * (1 / (2 * (i : ℝ) + 1)) * u ^ (2 * i + 1) * (1 - u ^ 2)⁻¹
        = 2 * (1 / (2 * (i : ℝ) + 1)) * u ^ (2 * i + 1) * (1 / (1 - u ^ 2)) := by
          rw [one_div (1 - u ^ 2)]
      _ ≤ 2 * (1 / (2 * (i : ℝ) + 1)) * u ^ (2 * i + 1) * (9 / 8) :=
          mul_le_mul_of_nonneg_left h8 hc
      _ = 9 * u ^ (2 * i + 1) / (4 * (2 * i + 1)) := by field_simp; ring
  · unfold lterm
    have hp : u ^ (2 * (m + i) + 1) = u ^ (2 * i + 1) * (u ^ 2) ^ m := by
      rw [← pow_mul, ← pow_add]; ring_nf
    rw [hp]
    have h1 : 1 / (2 * ((m + i : ℕ) : ℝ) + 1) ≤ 1 / (2 * (i : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have h2 : 0 ≤ u ^ (2 * i + 1) * (u ^ 2) ^ m := by positivity
    nlinarith

theorem le_serUp {V : ℕ} {u : ℝ} (hu : 0 ≤ u) (hu3 : u < 1 / 3) (hV : u * FX ≤ V) :
    ∀ t i Vp : ℕ, u ^ (2 * i + 1) * FX ≤ Vp → ∀ s, HasSum (fun m => lterm u (m + i)) s →
      FX * s ≤ serUp V t i Vp := by
  intro t
  induction t with
  | zero =>
    intro i Vp hVp s hs
    have hF := FX_pos
    refine le_trans ?_ (div_le_cdiv (by positivity))
    have := tail_le hu hu3 i hs
    push_cast
    rw [le_div_iff₀ (by positivity)]
    calc FX * s * (4 * (2 * (i : ℝ) + 1)) ≤ FX * (9 * u ^ (2 * i + 1) / (4 * (2 * i + 1))) *
          (4 * (2 * i + 1)) := by gcongr
      _ = 9 * (u ^ (2 * i + 1) * FX) := by field_simp
      _ ≤ 9 * Vp := by gcongr
  | succ t ih =>
    intro i Vp hVp s hs
    have hF := FX_pos
    have hs' : HasSum (fun m => lterm u (m + (i + 1))) (s - lterm u i) := by
      have := (hasSum_nat_add_iff' (f := fun m => lterm u (m + i)) 1).2 hs
      simp only [range_one, sum_singleton, zero_add] at this
      convert this using 2 with m
      ring_nf
    have hnext : u ^ (2 * (i + 1) + 1) * FX ≤ (cdiv (Vp * V * V) (FX * FX) : ℕ) := by
      refine le_trans ?_ (div_le_cdiv (by unfold FX; positivity))
      rw [le_div_iff₀ FXFX_pos]
      push_cast
      have h1 : (u ^ (2 * i + 1) * FX) * (u * FX) * (u * FX) ≤ (Vp : ℝ) * V * V := by
        gcongr
      calc u ^ (2 * (i + 1) + 1) * FX * (FX * FX) =
          (u ^ (2 * i + 1) * FX) * (u * FX) * (u * FX) := by ring
        _ ≤ _ := h1
    have h2 : FX * lterm u i ≤ (cdiv (2 * Vp) (2 * i + 1) : ℕ) := by
      refine le_trans ?_ (div_le_cdiv (by omega))
      unfold lterm
      push_cast
      rw [le_div_iff₀ (by positivity)]
      field_simp
      nlinarith
    have := ih (i + 1) _ hnext _ hs'
    rw [serUp, Nat.cast_add]
    nlinarith

theorem log2_facts {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ Nat.log2 n ≤ n ∧ (n : ℝ) < 2 * 2 ^ Nat.log2 n ∧ 2 ^ Nat.log2 n ≤ n := by
  have h1 := Nat.log2_self_le (n := n) (by omega)
  have h2 := Nat.lt_log2_self (n := n)
  rw [pow_succ] at h2
  have h2' : (n : ℝ) < 2 ^ Nat.log2 n * 2 := by exact_mod_cast h2
  exact ⟨by exact_mod_cast h1, by linarith, h1⟩

/-- The decomposition `log n = j log 2 + log (1 + u) − log (1 − u)`. -/
theorem log_split {n : ℕ} (hn : 1 ≤ n) :
    let p : ℝ := 2 ^ Nat.log2 n
    let u : ℝ := (n - p) / (n + p)
    0 ≤ u ∧ u < 1 / 3 ∧
      Real.log n = Nat.log2 n * Real.log 2 + (Real.log (1 + u) - Real.log (1 - u)) := by
  intro p u
  obtain ⟨h1, h2, -⟩ := log2_facts hn
  have hp : 0 < p := by positivity
  have hnp : 0 < (n : ℝ) + p := by positivity
  refine ⟨div_nonneg (by linarith) hnp.le, ?_, ?_⟩
  · rw [div_lt_iff₀ hnp]; linarith
  · have e1 : 1 + u = 2 * n / (n + p) := by simp only [u]; field_simp; ring
    have e2 : 1 - u = 2 * p / (n + p) := by simp only [u]; field_simp; ring
    rw [e1, e2, Real.log_div (by positivity) hnp.ne', Real.log_div (by positivity) hnp.ne',
      Real.log_mul two_ne_zero (by positivity), Real.log_mul two_ne_zero hp.ne']
    simp only [p, Real.log_pow]
    ring

theorem LLo_le {n : ℕ} (hn : 1 ≤ n) : (LLo n : ℝ) ≤ FX * Real.log n := by
  obtain ⟨hu, hu3, hlog⟩ := log_split hn
  obtain ⟨-, -, h3⟩ := log2_facts hn
  set p : ℝ := 2 ^ Nat.log2 n with hp
  set u : ℝ := (n - p) / (n + p) with hu_def
  have hF := FX_pos
  have hU : (((n - 2 ^ Nat.log2 n) * FX / (n + 2 ^ Nat.log2 n) : ℕ) : ℝ) ≤ u * FX := by
    refine (Nat.cast_div_le).trans (le_of_eq ?_)
    rw [Nat.cast_mul, Nat.cast_sub h3]
    push_cast
    rw [hu_def, hp]
    ring
  have hser := serLo_le hu hU 6 0 _ (by simpa using hU)
  have hsum := hasSum_log_sub_log_of_abs_lt_one (x := u) (by rw [abs_lt]; constructor <;> linarith)
  have hpart : ∑ m ∈ range 6, lterm u (0 + m) ≤ Real.log (1 + u) - Real.log (1 - u) := by
    simp only [zero_add]
    exact sum_le_hasSum (range 6) (fun m _ => lterm_nonneg hu m) hsum
  have hl2 : (L2lo : ℝ) ≤ FX * Real.log 2 := by
    have := Real.log_two_gt_d9
    refine (Nat.cast_div_le).trans ?_
    push_cast
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  unfold LLo
  push_cast
  rw [hlog]
  have hj : (0 : ℝ) ≤ Nat.log2 n := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hl2 hj]

theorem le_LUp {n : ℕ} (hn : 1 ≤ n) : FX * Real.log n ≤ (LUp n : ℝ) := by
  obtain ⟨hu, hu3, hlog⟩ := log_split hn
  obtain ⟨-, -, h3⟩ := log2_facts hn
  set p : ℝ := 2 ^ Nat.log2 n with hp
  set u : ℝ := (n - p) / (n + p) with hu_def
  have hF := FX_pos
  have hV : u * FX ≤ ((cdiv ((n - 2 ^ Nat.log2 n) * FX) (n + 2 ^ Nat.log2 n) : ℕ) : ℝ) := by
    refine le_trans (le_of_eq ?_) (div_le_cdiv (by positivity))
    rw [Nat.cast_mul, Nat.cast_sub h3]
    push_cast
    rw [hu_def, hp]
    ring
  have hsum := hasSum_log_sub_log_of_abs_lt_one (x := u) (by rw [abs_lt]; constructor <;> linarith)
  have hser := le_serUp hu hu3 hV 6 0 _ (by simpa using hV) _
    (by simpa only [add_zero, lterm] using hsum)
  have hl2 : FX * Real.log 2 ≤ (L2up : ℝ) := by
    have := Real.log_two_lt_d9
    refine le_trans ?_ (div_le_cdiv (by positivity))
    push_cast
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  unfold LUp
  push_cast
  rw [hlog]
  have hj : (0 : ℝ) ≤ Nat.log2 n := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hl2 hj]

end Outerplanar.Wecc
