/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.ChainR1Cert

/-!
# Rectangle certificates for explicit matrix plans

For small `k` the symmetric plan families of `PairRowRect.lean` and `ChainR1Block.lean` are not
rich enough (the H3⁻ part of (R1) at `k = 5` needs a plan that is not `xC` off a `3 × 3` block).
Here a plan is an explicit `k × k` matrix whose entries are affine in `(s, t)`; the marginal
conditions are linear identities, and the entropy inequality is checked at the corners of a
rectangle (`matRect`), with rational logarithm bounds (`matCorner_of`).

## Provenance

The rectangle method of `PairRowRect.lean` (Claude); the statement is Proposition R1 of
`ai_research_notes/k24free/FABLE_CHAINS.md` §3.3, refereed CORRECT in
`ai_research_notes/k24free/REFEREE_CHAINS.md`.

Formalized by Claude.
-/

namespace Outerplanar.Wecc

open Finset Real

/-- The plan given by a `k × k` matrix, zero outside. -/
def matPlan (k : ℕ) (M : Fin k → Fin k → ℝ) (i j : ℕ) : ℝ :=
  if h : i < k ∧ j < k then M ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- The affine matrix at `(s, t)`. -/
def affM {k : ℕ} (A : Fin k → Fin k → ℝ × ℝ × ℝ) (s t : ℝ) : Fin k → Fin k → ℝ :=
  fun i j => aff (A i j) s t

theorem matPlan_row {k : ℕ} (M : Fin k → Fin k → ℝ) {i : ℕ} (hi : i < k) :
    ∑ j ∈ range k, matPlan k M i j = ∑ j : Fin k, M ⟨i, hi⟩ j := by
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [matPlan, hi, j.2]

theorem matPlan_col {k : ℕ} (M : Fin k → Fin k → ℝ) {j : ℕ} (hj : j < k) :
    ∑ i ∈ range k, matPlan k M i j = ∑ i : Fin k, M i ⟨j, hj⟩ := by
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [matPlan, hj, i.2]

theorem matPlan_ent {k : ℕ} (M : Fin k → Fin k → ℝ) :
    planEnt k (matPlan k M) = ∑ i : Fin k, ∑ j : Fin k, negMulLog (M i j) := by
  unfold planEnt
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [matPlan, i.2, j.2]

/-- The marginal identities of an affine matrix plan. -/
def MatMarg (k : ℕ) (A : Fin k → Fin k → ℝ × ℝ × ℝ) : Prop :=
  (∀ s t : ℝ, ∀ i : Fin k, ∑ j : Fin k, aff (A i j) s t
      = if (i : ℕ) = 0 then s * ((k : ℝ) - 1) else t + (k : ℝ) - 2) ∧
  (∀ s t : ℝ, ∀ j : Fin k, ∑ i : Fin k, aff (A i j) s t
      = if (j : ℕ) = 0 then t * ((k : ℝ) - 1) else s + (k : ℝ) - 2)

theorem matPlan_ok {k : ℕ} {A : Fin k → Fin k → ℝ × ℝ × ℝ} (hA : MatMarg k A) {s t : ℝ}
    (h0 : ∀ i j, 0 ≤ aff (A i j) s t) : PlanOK k s t (matPlan k (affM A s t)) := by
  refine ⟨fun i j => ?_, fun i hi => ?_, fun j hj => ?_⟩
  · unfold matPlan; split_ifs
    · exact h0 _ _
    · exact le_rfl
  · rw [matPlan_row _ hi]; exact hA.1 s t ⟨i, hi⟩
  · rw [matPlan_col _ hj]; exact hA.2 s t ⟨j, hj⟩

/-- The corner condition. -/
def MatCorner (k : ℕ) (A : Fin k → Fin k → ℝ × ℝ × ℝ) (cs ct ℓs ℓt s t : ℝ) : Prop :=
  (∀ i j, 0 ≤ aff (A i j) s t) ∧
    Ufun k cs ct ℓs ℓt s t / 2 ≤ ∑ i : Fin k, ∑ j : Fin k, negMulLog (aff (A i j) s t)

theorem matCorner_of {k : ℕ} {A : Fin k → Fin k → ℝ × ℝ × ℝ} {s t : ℝ}
    (es et : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (E : Fin k → Fin k → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
    (h0 : ∀ i j, 0 ≤ aff (A i j) s t)
    (hU : Ufun k (smoothZ es) (smoothZ et) (logLo es) (logLo et) s t / 2
      ≤ ∑ i : Fin k, ∑ j : Fin k, LBent (aff (A i j) s t) (E i j)) :
    MatCorner k A (smoothZ es) (smoothZ et) (logLo es) (logLo et) s t :=
  ⟨h0, hU.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    LBent_le (h0 i j) (E i j))⟩

/-- **The rectangle certificate for an affine matrix plan.** -/
theorem matRect {k : ℕ} (hk : 1 ≤ k) {A : Fin k → Fin k → ℝ × ℝ × ℝ} (hA : MatMarg k A)
    {s0 s1 t0 t1 : ℝ} (hs : s0 < s1) (ht : t0 < t1) (hs0 : 0 < s0) (ht0 : 0 < t0)
    {cs ct ℓs ℓt : ℝ} (hcs : 0 < cs) (hct : 0 < ct) (hℓs : ℓs ≤ Real.log cs)
    (hℓt : ℓt ≤ Real.log ct)
    (h00 : MatCorner k A cs ct ℓs ℓt s0 t0) (h10 : MatCorner k A cs ct ℓs ℓt s1 t0)
    (h01 : MatCorner k A cs ct ℓs ℓt s0 t1) (h11 : MatCorner k A cs ct ℓs ℓt s1 t1) :
    ∀ s ∈ Set.Icc s0 s1, ∀ t ∈ Set.Icc t0 t1,
      PlanOK k s t (matPlan k (affM A s t)) ∧ entC k s t ≤ planEnt k (matPlan k (affM A s t)) := by
  intro s hs' t ht'
  obtain ⟨a', ha0, ha1, has⟩ : ∃ a', 0 ≤ a' ∧ a' ≤ 1 ∧ s = s0 + a' * (s1 - s0) :=
    ⟨(s - s0) / (s1 - s0), div_nonneg (by linarith [hs'.1]) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith [hs'.2]), by field_simp; ring⟩
  obtain ⟨b, hb0, hb1, hbt⟩ : ∃ b, 0 ≤ b ∧ b ≤ 1 ∧ t = t0 + b * (t1 - t0) :=
    ⟨(t - t0) / (t1 - t0), div_nonneg (by linarith [ht'.1]) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith [ht'.2]), by field_simp; ring⟩
  let w : Fin 4 → ℝ := ![(1 - a') * (1 - b), a' * (1 - b), (1 - a') * b, a' * b]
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
  have e : ∀ i j, aff (A i j) (cc4 w s0 s1 s0 s1) (cc4 w t0 t0 t1 t1)
      = cc4 w (aff (A i j) s0 t0) (aff (A i j) s1 t0) (aff (A i j) s0 t1)
          (aff (A i j) s1 t1) := fun i j => aff_cc4 _ hw _ _ _ _ _ _ _ _
  have nn : ∀ i j, 0 ≤ aff (A i j) (cc4 w s0 s1 s0 s1) (cc4 w t0 t0 t1 t1) := fun i j => by
    rw [e]; unfold cc4
    have := h00.1 i j; have := h10.1 i j; have := h01.1 i j; have := h11.1 i j
    positivity
  refine ⟨matPlan_ok hA nn, ?_⟩
  rw [matPlan_ent]
  have hcon : w 0 * ∑ i : Fin k, ∑ j : Fin k, negMulLog (aff (A i j) s0 t0)
      + w 1 * ∑ i : Fin k, ∑ j : Fin k, negMulLog (aff (A i j) s1 t0)
      + w 2 * ∑ i : Fin k, ∑ j : Fin k, negMulLog (aff (A i j) s0 t1)
      + w 3 * ∑ i : Fin k, ∑ j : Fin k, negMulLog (aff (A i j) s1 t1)
      ≤ ∑ i : Fin k, ∑ j : Fin k,
          negMulLog (affM A (cc4 w s0 s1 s0 s1) (cc4 w t0 t0 t1 t1) i j) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    simp only [affM]
    rw [e]
    exact negMulLog_concave4 hw0 hw1 hw2 hw3 hw (h00.1 i j) (h10.1 i j) (h01.1 i j) (h11.1 i j)
  have hC := entC_le_Ufun (k := k) hk hs0' ht0' hcs hct hℓs hℓt
  have hU : Ufun k cs ct ℓs ℓt (cc4 w s0 s1 s0 s1) (cc4 w t0 t0 t1 t1)
      = w 0 * Ufun k cs ct ℓs ℓt s0 t0 + w 1 * Ufun k cs ct ℓs ℓt s1 t0
        + w 2 * Ufun k cs ct ℓs ℓt s0 t1 + w 3 * Ufun k cs ct ℓs ℓt s1 t1 := by
    have h3 : w 3 = 1 - w 0 - w 1 - w 2 := by linarith
    simp only [Ufun, cc4, h3]; ring
  have c0 := mul_le_mul_of_nonneg_left h00.2 hw0
  have c1 := mul_le_mul_of_nonneg_left h10.2 hw1
  have c2 := mul_le_mul_of_nonneg_left h01.2 hw2
  have c3 := mul_le_mul_of_nonneg_left h11.2 hw3
  rw [hU] at hC
  linarith

/-- The H3⁻ part of (R1) from an affine matrix plan on a rectangle. -/
theorem r1h3_mat {k : ℕ} (hk : 3 ≤ k) {A : Fin k → Fin k → ℝ × ℝ × ℝ} (hA : MatMarg k A)
    (h01 : A ⟨0, by omega⟩ ⟨1, by omega⟩ = 0) (h10 : A ⟨1, by omega⟩ ⟨0, by omega⟩ = 0)
    (hd : ∀ i : Fin k, 3 ≤ (i : ℕ) → A i i = 0)
    {s0 s1 t0 t1 : ℝ} (hs : s0 < s1) (ht : t0 < t1) (hs0 : 0 < s0) (ht0 : 0 < t0)
    {cs ct ℓs ℓt : ℝ} (hcs : 0 < cs) (hct : 0 < ct) (hℓs : ℓs ≤ Real.log cs)
    (hℓt : ℓt ≤ Real.log ct)
    (c00 : MatCorner k A cs ct ℓs ℓt s0 t0) (c10 : MatCorner k A cs ct ℓs ℓt s1 t0)
    (c01 : MatCorner k A cs ct ℓs ℓt s0 t1) (c11 : MatCorner k A cs ct ℓs ℓt s1 t1) :
    ∀ s ∈ Set.Icc s0 s1, ∀ t ∈ Set.Icc t0 t1, R1H3 k s t := fun s hs' t ht' => by
  obtain ⟨h1, h2⟩ := matRect (by omega) hA hs ht hs0 ht0 hcs hct hℓs hℓt c00 c10 c01 c11 s hs'
    t ht'
  refine ⟨_, h1, ?_, ?_, fun i hi hik => ?_, h2⟩
  · simp [matPlan, affM, show 1 < k by omega, show 0 < k by omega, h01, aff]
  · simp [matPlan, affM, show 1 < k by omega, show 0 < k by omega, h10, aff]
  · simp [matPlan, affM, hik, hd ⟨i, hik⟩ hi, aff]

end Outerplanar.Wecc
