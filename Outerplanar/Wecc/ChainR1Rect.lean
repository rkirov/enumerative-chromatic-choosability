/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.ChainR1Block
import Outerplanar.Wecc.ChainCH
import Outerplanar.Wecc.PairRowSmall

/-!
# Rectangle certificates for the rows H1 and H2 of (R1), one plan at a time

`PairRowRect.lean` certifies the *sum* of an H1 and an H2 plan. (R1) asks for each of them alone:
`rect9` is the same rectangle method for a single symmetric plan family (`plan1v` for H1, `plan2v`
for H2) with entries affine in `(s, t)`, and `r1h1_rect`, `r1h2_rect` turn it into the H1 and H2
parts of `R1Hyp`. `Corner9_of` checks a corner with rational logarithm bounds.

## Provenance

The method of `PairRowRect.lean` (Claude, 2026-12-14); the statement is Proposition R1 of
`ai_research_notes/k24free/FABLE_CHAINS.md` §3.3 / §6.2, refereed CORRECT in
`ai_research_notes/k24free/REFEREE_CHAINS.md`.

Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc

open Finset Real

/-- The corner condition for one plan family. -/
def Corner9 (k : ℕ) (pv : ℝ → ℝ → ℝ → ℝ → ℝ → Fin 9 → ℝ) (a e d : ℝ × ℝ × ℝ)
    (cs ct ℓs ℓt s t : ℝ) : Prop :=
  (∀ j, 0 ≤ pv s t (aff a s t) (aff e s t) (aff d s t) j) ∧
    Ufun k cs ct ℓs ℓt s t / 2 ≤ ent9 k (pv s t (aff a s t) (aff e s t) (aff d s t))

theorem corner9_of {k : ℕ} (hk : 3 ≤ k) {pv : ℝ → ℝ → ℝ → ℝ → ℝ → Fin 9 → ℝ}
    {a e d : ℝ × ℝ × ℝ} {s t : ℝ} (es et : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
    (E : Fin 9 → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
    (h : ∀ j, 0 ≤ pv s t (aff a s t) (aff e s t) (aff d s t) j)
    (hU : Ufun k (smoothZ es) (smoothZ et) (logLo es) (logLo et) s t / 2
      ≤ ent9LB k (pv s t (aff a s t) (aff e s t) (aff d s t)) E) :
    Corner9 k pv a e d (smoothZ es) (smoothZ et) (logLo es) (logLo et) s t :=
  ⟨h, hU.trans (ent9LB_le hk h E)⟩

/-- **The rectangle certificate for one plan family.** -/
theorem rect9 {k : ℕ} (hk : 4 ≤ k) (pv : ℝ → ℝ → ℝ → ℝ → ℝ → Fin 9 → ℝ)
    (hpv : ∀ w : Fin 4 → ℝ, w 0 + w 1 + w 2 + w 3 = 1 →
      ∀ s0 s1 s2 s3 t0 t1 t2 t3 A0 A1 A2 A3 E0 E1 E2 E3 D0 D1 D2 D3 : ℝ, ∀ j,
      pv (cc4 w s0 s1 s2 s3) (cc4 w t0 t1 t2 t3) (cc4 w A0 A1 A2 A3) (cc4 w E0 E1 E2 E3)
        (cc4 w D0 D1 D2 D3) j
      = cc4 w (pv s0 t0 A0 E0 D0 j) (pv s1 t1 A1 E1 D1 j) (pv s2 t2 A2 E2 D2 j)
          (pv s3 t3 A3 E3 D3 j))
    {s0 s1 t0 t1 : ℝ} (hs : s0 < s1) (ht : t0 < t1) (hs0 : 0 < s0) (ht0 : 0 < t0)
    (a e d : ℝ × ℝ × ℝ) {cs ct ℓs ℓt : ℝ}
    (hcs : 0 < cs) (hct : 0 < ct) (hℓs : ℓs ≤ Real.log cs) (hℓt : ℓt ≤ Real.log ct)
    (h00 : Corner9 k pv a e d cs ct ℓs ℓt s0 t0) (h10 : Corner9 k pv a e d cs ct ℓs ℓt s1 t0)
    (h01 : Corner9 k pv a e d cs ct ℓs ℓt s0 t1) (h11 : Corner9 k pv a e d cs ct ℓs ℓt s1 t1) :
    ∀ s ∈ Set.Icc s0 s1, ∀ t ∈ Set.Icc t0 t1,
      (∀ j, 0 ≤ pv s t (aff a s t) (aff e s t) (aff d s t) j) ∧
      entC k s t ≤ ent9 k (pv s t (aff a s t) (aff e s t) (aff d s t)) := by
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
  have i1 := hpv w hw s0 s1 s0 s1 t0 t0 t1 t1
    (aff a s0 t0) (aff a s1 t0) (aff a s0 t1) (aff a s1 t1)
    (aff e s0 t0) (aff e s1 t0) (aff e s0 t1) (aff e s1 t1)
    (aff d s0 t0) (aff d s1 t0) (aff d s0 t1) (aff d s1 t1)
  simp only [← aff_cc4 _ hw] at i1
  have nn1 := fun j => (i1 j).symm ▸ (show 0 ≤ cc4 w _ _ _ _ from by
    unfold cc4
    have := h00.1 j; have := h10.1 j; have := h01.1 j; have := h11.1 j
    positivity)
  refine ⟨nn1, ?_⟩
  have e1c := ent9_concave4 (k := k) (by omega) hw0 hw1 hw2 hw3 hw h00.1 h10.1 h01.1 h11.1 i1
  have hC := entC_le_Ufun (k := k) (by omega) hs0' ht0' hcs hct hℓs hℓt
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

/-- H1 from a nonnegative symmetric plan. -/
theorem r1h1_of_v {k : ℕ} (hk : 4 ≤ k) {s t A E D : ℝ} (h : ∀ j, 0 ≤ plan1v k s t A E D j)
    (he : entC k s t ≤ ent9 k (plan1v k s t A E D)) :
    ∃ x : ℕ → ℕ → ℝ, PlanOK k s t x ∧ x 0 1 = 0 ∧ (∀ i, 2 ≤ i → i < k → x i i = 0) ∧
      entC k s t ≤ planEnt k x :=
  ⟨_, plan1v_ok hk h, by simp [gp, genPlan, plan1v],
    fun i hi _ => by simp [gp, genPlan, show i ≠ 0 by omega, show i ≠ 1 by omega],
    by rw [planEnt_gp (by omega)]; exact he⟩

/-- H2 from a nonnegative symmetric plan. -/
theorem r1h2_of_v {k : ℕ} (hk : 4 ≤ k) {s t A B D : ℝ} (h : ∀ j, 0 ≤ plan2v k s t A B D j)
    (he : entC k s t ≤ ent9 k (plan2v k s t A B D)) :
    ∃ x : ℕ → ℕ → ℝ, PlanOK k s t x ∧ x 1 0 = 0 ∧ (∀ i, 2 ≤ i → i < k → x i i = 0) ∧
      entC k s t ≤ planEnt k x :=
  ⟨_, plan2v_ok hk h, by simp [gp, genPlan, plan2v],
    fun i hi _ => by simp [gp, genPlan, show i ≠ 0 by omega, show i ≠ 1 by omega],
    by rw [planEnt_gp (by omega)]; exact he⟩

/-- The H1 rectangle. -/
theorem r1h1_rect {k : ℕ} (hk : 4 ≤ k) {s0 s1 t0 t1 : ℝ} (hs : s0 < s1) (ht : t0 < t1)
    (hs0 : 0 < s0) (ht0 : 0 < t0) (a e d : ℝ × ℝ × ℝ) {cs ct ℓs ℓt : ℝ}
    (hcs : 0 < cs) (hct : 0 < ct) (hℓs : ℓs ≤ Real.log cs) (hℓt : ℓt ≤ Real.log ct)
    (h00 : Corner9 k (plan1v k) a e d cs ct ℓs ℓt s0 t0)
    (h10 : Corner9 k (plan1v k) a e d cs ct ℓs ℓt s1 t0)
    (h01 : Corner9 k (plan1v k) a e d cs ct ℓs ℓt s0 t1)
    (h11 : Corner9 k (plan1v k) a e d cs ct ℓs ℓt s1 t1) :
    ∀ s ∈ Set.Icc s0 s1, ∀ t ∈ Set.Icc t0 t1,
      ∃ x : ℕ → ℕ → ℝ, PlanOK k s t x ∧ x 0 1 = 0 ∧ (∀ i, 2 ≤ i → i < k → x i i = 0) ∧
        entC k s t ≤ planEnt k x := fun s hs' t ht' =>
  have h := rect9 hk (plan1v k) (fun _ hw => plan1v_cc4 hk hw) hs ht hs0 ht0 a e d hcs hct
    hℓs hℓt h00 h10 h01 h11 s hs' t ht'
  r1h1_of_v hk h.1 h.2

/-- The H2 rectangle. -/
theorem r1h2_rect {k : ℕ} (hk : 4 ≤ k) {s0 s1 t0 t1 : ℝ} (hs : s0 < s1) (ht : t0 < t1)
    (hs0 : 0 < s0) (ht0 : 0 < t0) (a e d : ℝ × ℝ × ℝ) {cs ct ℓs ℓt : ℝ}
    (hcs : 0 < cs) (hct : 0 < ct) (hℓs : ℓs ≤ Real.log cs) (hℓt : ℓt ≤ Real.log ct)
    (h00 : Corner9 k (plan2v k) a e d cs ct ℓs ℓt s0 t0)
    (h10 : Corner9 k (plan2v k) a e d cs ct ℓs ℓt s1 t0)
    (h01 : Corner9 k (plan2v k) a e d cs ct ℓs ℓt s0 t1)
    (h11 : Corner9 k (plan2v k) a e d cs ct ℓs ℓt s1 t1) :
    ∀ s ∈ Set.Icc s0 s1, ∀ t ∈ Set.Icc t0 t1,
      ∃ x : ℕ → ℕ → ℝ, PlanOK k s t x ∧ x 1 0 = 0 ∧ (∀ i, 2 ≤ i → i < k → x i i = 0) ∧
        entC k s t ≤ planEnt k x := fun s hs' t ht' =>
  have h := rect9 hk (plan2v k) (fun _ hw => plan2v_cc4 hk hw) hs ht hs0 ht0 a e d hcs hct
    hℓs hℓt h00 h10 h01 h11 s hs' t ht'
  r1h2_of_v hk h.1 h.2

/-- The H3⁻ rectangle (block plan). -/
theorem r1h3_rect {k : ℕ} (hk : 3 ≤ k) {s0 s1 t0 t1 : ℝ} (hs : s0 < s1) (ht : t0 < t1)
    (hs0 : 0 < s0) (ht0 : 0 < t0) (A B : ℝ × ℝ × ℝ) {cs ct ℓs ℓt : ℝ}
    (hcs : 0 < cs) (hct : 0 < ct) (hℓs : ℓs ≤ Real.log cs) (hℓt : ℓt ≤ Real.log ct)
    (h00 : BlkCorner A B cs ct ℓs ℓt s0 t0) (h10 : BlkCorner A B cs ct ℓs ℓt s1 t0)
    (h01 : BlkCorner A B cs ct ℓs ℓt s0 t1) (h11 : BlkCorner A B cs ct ℓs ℓt s1 t1) :
    ∀ s ∈ Set.Icc s0 s1, ∀ t ∈ Set.Icc t0 t1,
      ∃ x : ℕ → ℕ → ℝ, PlanOK k s t x ∧ x 0 1 = 0 ∧ x 1 0 = 0 ∧
        (∀ i, 3 ≤ i → i < k → x i i = 0) ∧ entC k s t ≤ planEnt k x := fun s hs' t ht' =>
  have h := blk_rect hs ht hs0 ht0 A B hcs hct hℓs hℓt h00 h10 h01 h11 s hs' t ht'
  r1H3_of_block hk (by linarith [hs'.1]) (by linarith [ht'.1]) h.1 h.2

end Outerplanar.Wecc
