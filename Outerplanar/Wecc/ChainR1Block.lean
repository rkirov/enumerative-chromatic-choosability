/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.ChainFR
import Outerplanar.Wecc.PairRowRect

/-!
# The H3⁻ row plans of (R1) that change only the block `{0, 1, 2}²`

The constant plan `x_C` is changed only in rows and columns `0, 1, 2`, to
```
  a        0        2s - a
  0        b        t + 1 - b
  2t - a   s + 1 - b  a + b - s - t
```
This keeps all line sums, puts zeros at `(0,1)`, `(1,0)` and keeps the zeros `(i,i)`, `i ≥ 3`.
Its entropy exceeds that of `x_C` by `Σ ent(block) - 2 ent s - 2 ent t`, independent of `k`.

* `blkPlan`, `blkV` — the plan and its seven block entries;
* `r1H3_of_block` — the H3⁻ part of `R1Hyp` from nonnegative entries and
  `2 ent s + 2 ent t ≤ Σ ent(block)`;
* `blk_rect` — **rectangle certificate**: with `a, b` affine in `(s, t)`, the inequality on a
  whole rectangle follows from rational checks at its corners (concavity of the block entropy,
  tangent lines of `x log x`, `LBent` bounds; as in `PairRowRect.lean`).

## Provenance

`ai_research_notes/k24free/FABLE_CHAINS.md`, §3.3 (Proposition R1, the block plan for H3⁻ with
`a = b = 5 (s + t) / 8`), refereed CORRECT in `ai_research_notes/k24free/REFEREE_CHAINS.md`
(2026-12 AI research collaboration on this repository). The rectangle certificate with tangent
lines and rational logarithm bounds is the method of `PairRowRect.lean` (Claude, 2026-12-14).

Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc

open Finset Real

/-- The block entries (row by row, without the two zeros). -/
def blkV (s t a b : ℝ) : Fin 7 → ℝ :=
  ![a, 2 * s - a, b, t + 1 - b, 2 * t - a, s + 1 - b, a + b - s - t]

/-- The block. -/
def blk (s t a b : ℝ) (i j : ℕ) : ℝ :=
  if i = 0 then (if j = 0 then a else if j = 1 then 0 else 2 * s - a)
  else if i = 1 then (if j = 0 then 0 else if j = 1 then b else t + 1 - b)
  else (if j = 0 then 2 * t - a else if j = 1 then s + 1 - b else a + b - s - t)

/-- The H3⁻ block plan. -/
def blkPlan (s t a b : ℝ) (i j : ℕ) : ℝ :=
  if i < 3 ∧ j < 3 then blk s t a b i j else xC s t i j

theorem blkPlan_out {s t a b : ℝ} {i j : ℕ} (h : 3 ≤ i ∨ 3 ≤ j) :
    blkPlan s t a b i j = xC s t i j := by
  unfold blkPlan
  split_ifs with h'
  · omega
  · rfl

theorem sum_range_eq_add {k : ℕ} (hk : 3 ≤ k) (f g : ℕ → ℝ) (hfg : ∀ j, 3 ≤ j → f j = g j) :
    ∑ j ∈ range k, f j = ∑ j ∈ range k, g j + ∑ j ∈ range 3, (f j - g j) := by
  rw [← sub_eq_iff_eq_add', ← sum_sub_distrib]
  refine (sum_subset (range_subset_range.mpr hk) fun j _ hj3 => ?_).symm
  rw [mem_range, not_lt] at hj3
  rw [hfg j hj3, sub_self]

theorem blk_row (s t a b : ℝ) {i : ℕ} (hi : i < 3) :
    ∑ j ∈ range 3, (blkPlan s t a b i j - xC s t i j) = 0 := by
  rcases i with _ | _ | _ | i
  · simp [Finset.sum_range_succ, blkPlan, blk, xC, genPlan]; try ring
  · simp [Finset.sum_range_succ, blkPlan, blk, xC, genPlan]
  · simp [Finset.sum_range_succ, blkPlan, blk, xC, genPlan]; try ring
  · omega

theorem blk_col (s t a b : ℝ) {j : ℕ} (hj : j < 3) :
    ∑ i ∈ range 3, (blkPlan s t a b i j - xC s t i j) = 0 := by
  rcases j with _ | _ | _ | j
  · simp [Finset.sum_range_succ, blkPlan, blk, xC, genPlan]; try ring
  · simp [Finset.sum_range_succ, blkPlan, blk, xC, genPlan]
  · simp [Finset.sum_range_succ, blkPlan, blk, xC, genPlan]; try ring
  · omega

theorem blkPlan_ok {k : ℕ} (hk : 3 ≤ k) {s t a b : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hv : ∀ j, 0 ≤ blkV s t a b j) : PlanOK k s t (blkPlan s t a b) := by
  obtain ⟨hC0, hCr, hCc⟩ := xC_ok (k := k) (by omega) hs ht
  refine ⟨fun i j => ?_, fun i hi => ?_, fun j hj => ?_⟩
  · unfold blkPlan
    split_ifs with h
    · have := hv; unfold blkV at this
      unfold blk
      split_ifs
      · exact hv 0
      · exact le_rfl
      · exact hv 1
      · exact le_rfl
      · exact hv 2
      · exact hv 3
      · exact hv 4
      · exact hv 5
      · exact hv 6
    · exact hC0 i j
  · rw [sum_range_eq_add hk _ (xC s t i) (fun j hj => by
      rw [blkPlan_out (by omega)]), hCr i hi]
    rcases Nat.lt_or_ge i 3 with h | h
    · rw [blk_row s t a b h, add_zero]
    · rw [sum_eq_zero (fun j _ => by rw [blkPlan_out (by omega), sub_self]),
        add_zero]
  · rw [sum_range_eq_add hk _ (fun i => xC s t i j) (fun i hi => by
      rw [blkPlan_out (by omega)]), hCc j hj]
    rcases Nat.lt_or_ge j 3 with h | h
    · rw [blk_col s t a b h, add_zero]
    · rw [sum_eq_zero (fun i _ => by rw [blkPlan_out (by omega), sub_self]),
        add_zero]

theorem blkPlan_ent {k : ℕ} (hk : 3 ≤ k) (s t a b : ℝ) :
    planEnt k (blkPlan s t a b) = entC k s t
      + (∑ j, negMulLog (blkV s t a b j) - 2 * negMulLog s - 2 * negMulLog t) := by
  rw [← xC_ent (k := k) (by omega) s t]
  unfold planEnt
  rw [sum_range_eq_add hk _ (fun i => ∑ j ∈ range k, negMulLog (xC s t i j)) (fun i hi => by
    refine sum_congr rfl fun j _ => ?_
    rw [blkPlan_out (by omega)])]
  congr 1
  have h : ∀ i ∈ range 3, ∑ j ∈ range k, negMulLog (blkPlan s t a b i j)
      - ∑ j ∈ range k, negMulLog (xC s t i j)
      = ∑ j ∈ range 3, (negMulLog (blkPlan s t a b i j) - negMulLog (xC s t i j)) := by
    intro i _
    rw [sum_range_eq_add hk (fun j => negMulLog (blkPlan s t a b i j))
      (fun j => negMulLog (xC s t i j)) (fun j hj => by
        rw [blkPlan_out (by omega)])]
    ring
  rw [sum_congr rfl h]
  simp [Finset.sum_range_succ, Fin.sum_univ_succ, blkPlan, blk, xC, genPlan, blkV]
  ring

/-- **The H3⁻ part of (R1) from a block plan.** -/
theorem r1H3_of_block {k : ℕ} (hk : 3 ≤ k) {s t a b : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hv : ∀ j, 0 ≤ blkV s t a b j)
    (hent : 2 * negMulLog s + 2 * negMulLog t ≤ ∑ j, negMulLog (blkV s t a b j)) :
    ∃ x : ℕ → ℕ → ℝ, PlanOK k s t x ∧ x 0 1 = 0 ∧ x 1 0 = 0 ∧
      (∀ i, 3 ≤ i → i < k → x i i = 0) ∧ entC k s t ≤ planEnt k x := by
  refine ⟨blkPlan s t a b, blkPlan_ok hk hs ht hv, by simp [blkPlan, blk],
    by simp [blkPlan, blk], fun i hi _ => ?_, ?_⟩
  · rw [blkPlan_out (by omega)]; exact xC_diag s t i
  · rw [blkPlan_ent hk]; linarith

/-! ### Rectangle certificates -/

/-- The tangent-line upper bound for `2 ent s + 2 ent t`. -/
noncomputable def Ub (cs ct ℓs ℓt s t : ℝ) : ℝ := 2 * (-s * ℓs - s + cs) + 2 * (-t * ℓt - t + ct)

/-- The corner condition of a block certificate. -/
def BlkCorner (A B : ℝ × ℝ × ℝ) (cs ct ℓs ℓt s t : ℝ) : Prop :=
  (∀ j, 0 ≤ blkV s t (aff A s t) (aff B s t) j) ∧
    Ub cs ct ℓs ℓt s t ≤ ∑ j, negMulLog (blkV s t (aff A s t) (aff B s t) j)

theorem blkCorner_of {A B : ℝ × ℝ × ℝ} {s t : ℝ} (es et : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
    (E : Fin 7 → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
    (h1 : ∀ j, 0 ≤ blkV s t (aff A s t) (aff B s t) j)
    (hU : Ub (smoothZ es) (smoothZ et) (logLo es) (logLo et) s t
      ≤ ∑ j, LBent (blkV s t (aff A s t) (aff B s t) j) (E j)) :
    BlkCorner A B (smoothZ es) (smoothZ et) (logLo es) (logLo et) s t :=
  ⟨h1, hU.trans (sum_le_sum fun j _ => LBent_le (h1 j) (E j))⟩

theorem blkV_cc4 (A B : ℝ × ℝ × ℝ) {w : Fin 4 → ℝ} (hw : w 0 + w 1 + w 2 + w 3 = 1)
    (s0 s1 s2 s3 t0 t1 t2 t3 : ℝ) (j : Fin 7) :
    blkV (cc4 w s0 s1 s2 s3) (cc4 w t0 t1 t2 t3) (aff A (cc4 w s0 s1 s2 s3) (cc4 w t0 t1 t2 t3))
        (aff B (cc4 w s0 s1 s2 s3) (cc4 w t0 t1 t2 t3)) j
      = cc4 w (blkV s0 t0 (aff A s0 t0) (aff B s0 t0) j) (blkV s1 t1 (aff A s1 t1) (aff B s1 t1) j)
          (blkV s2 t2 (aff A s2 t2) (aff B s2 t2) j)
          (blkV s3 t3 (aff A s3 t3) (aff B s3 t3) j) := by
  have h3 : w 3 = 1 - w 0 - w 1 - w 2 := by linarith
  fin_cases j <;> simp [blkV, cc4, aff, h3] <;> ring

/-- **The block rectangle certificate.** -/
theorem blk_rect {s0 s1 t0 t1 : ℝ} (hs : s0 < s1) (ht : t0 < t1) (hs0 : 0 < s0) (ht0 : 0 < t0)
    (A B : ℝ × ℝ × ℝ) {cs ct ℓs ℓt : ℝ} (hcs : 0 < cs) (hct : 0 < ct) (hℓs : ℓs ≤ Real.log cs)
    (hℓt : ℓt ≤ Real.log ct)
    (h00 : BlkCorner A B cs ct ℓs ℓt s0 t0) (h10 : BlkCorner A B cs ct ℓs ℓt s1 t0)
    (h01 : BlkCorner A B cs ct ℓs ℓt s0 t1) (h11 : BlkCorner A B cs ct ℓs ℓt s1 t1) :
    ∀ s ∈ Set.Icc s0 s1, ∀ t ∈ Set.Icc t0 t1,
      (∀ j, 0 ≤ blkV s t (aff A s t) (aff B s t) j) ∧
      2 * negMulLog s + 2 * negMulLog t ≤ ∑ j, negMulLog (blkV s t (aff A s t) (aff B s t) j) := by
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
  have hv := blkV_cc4 A B hw s0 s1 s0 s1 t0 t0 t1 t1
  rw [← hsw, ← htw] at hv
  have nn : ∀ j, 0 ≤ blkV s t (aff A s t) (aff B s t) j := fun j => by
    rw [hv j]; unfold cc4
    have := h00.1 j; have := h10.1 j; have := h01.1 j; have := h11.1 j
    positivity
  refine ⟨nn, ?_⟩
  have hc : ∀ j, w 0 * negMulLog (blkV s0 t0 (aff A s0 t0) (aff B s0 t0) j)
      + w 1 * negMulLog (blkV s1 t0 (aff A s1 t0) (aff B s1 t0) j)
      + w 2 * negMulLog (blkV s0 t1 (aff A s0 t1) (aff B s0 t1) j)
      + w 3 * negMulLog (blkV s1 t1 (aff A s1 t1) (aff B s1 t1) j)
      ≤ negMulLog (blkV s t (aff A s t) (aff B s t) j) := fun j => by
    rw [hv j]; unfold cc4
    exact negMulLog_concave4 hw0 hw1 hw2 hw3 hw (h00.1 j) (h10.1 j) (h01.1 j) (h11.1 j)
  have hsum := sum_le_sum fun j (_ : j ∈ univ) => hc j
  simp only [sum_add_distrib, ← mul_sum] at hsum
  have hU : Ub cs ct ℓs ℓt s t = w 0 * Ub cs ct ℓs ℓt s0 t0 + w 1 * Ub cs ct ℓs ℓt s1 t0
      + w 2 * Ub cs ct ℓs ℓt s0 t1 + w 3 * Ub cs ct ℓs ℓt s1 t1 := by
    have h3 : w 3 = 1 - w 0 - w 1 - w 2 := by linarith
    rw [hsw, htw]; simp only [Ub, cc4, h3]; ring
  have e1 := negMulLog_le_tangent hs0' hcs hℓs
  have e2 := negMulLog_le_tangent ht0' hct hℓt
  have hUb : 2 * negMulLog s + 2 * negMulLog t ≤ Ub cs ct ℓs ℓt s t := by
    unfold Ub; linarith
  have c0 := mul_le_mul_of_nonneg_left h00.2 hw0
  have c1 := mul_le_mul_of_nonneg_left h10.2 hw1
  have c2 := mul_le_mul_of_nonneg_left h01.2 hw2
  have c3 := mul_le_mul_of_nonneg_left h11.2 hw3
  linarith

end Outerplanar.Wecc
