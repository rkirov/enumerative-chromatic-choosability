/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.PathCoupling
import Outerplanar.Wecc.TwoRoot

/-!
# The strip inequality for paths

For a path strip `x – z₀ – … – z_m – y` with profile `pathW m L ω` and constants `pD k m`,
`pA k m` (`Outerplanar/Wecc/PathProfile.lean`), the strip inequality `SI_τ(R)` of
`Outerplanar/Wecc/TwoRoot.lean` holds for `R = s · pD k m / pA k m` with `s` in the interval
`I_k = [sLo k, ρ²]`, `sLo k = (k - 1) / (ρ² + k - 2)`, provided the pair-row inequality
`PRHyp k s t` holds on `I_k × [tLo k, ρ]`.

* `peel_jensen` — Step 5 of Lemma P: one Gibbs inequality per hub pair;
* `lemmaC_identity` — Lemma C: the entropy bookkeeping of the constant chain;
* `si_step` — **Lemma P**: from `SI_{τ'}(R')` for the shorter path (hub lists `S` and the list
  `L` of the peeled vertex, every `τ'` fixing `S ∩ L`, `R' = φ(s) t`) and `PRHyp k s t`, the strip
  inequality `SI_τ(R)` for the longer path;
* `si_path` — **the strip inequality for paths** (Main Theorem of the note), by induction on the
  length with the one-vertex strip (`si_one`) as base case.

## Provenance

`ai_research_notes/k24free/FABLE_SI_PATHS.md`, §2–§4 and §6 (Lemma E/Step 5, Lemma C, Lemma P,
the Main Theorem), refereed in `ai_research_notes/k24free/REFEREE_SI_PATHS.md` (§1–§4, §6; with
its Fix 1, the base case is Theorems 5a/5b, here `si_one`). The invariant interval `I_k` is the
smallest one used for theta graphs: it contains all products `t_i t_j` of two path ratios and is
mapped into itself by `φ(s) = (k - 1) / (s + k - 2)`.

Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc

open Finset Real

/-! ### The law `λ_τ^R` -/

/-- The law `λ_τ^R` on hub pairs: `R λ_A` on `(c, τ c)` and `λ_A` elsewhere. -/
noncomputable def lawT (k : ℕ) (R : ℝ) (τ : ℕ → ℕ) (c d : ℕ) : ℝ :=
  if d = τ c then R * lamA k R else lamA k R

theorem sum_lawT_mul {k : ℕ} {R : ℝ} {S T : Finset ℕ} {τ : ℕ → ℕ}
    (hτ : Set.MapsTo τ (S : Set ℕ) (T : Set ℕ)) (f : ℕ → ℕ → ℝ) :
    ∑ c ∈ S, ∑ d ∈ T, lawT k R τ c d * f c d =
      (R * lamA k R) * ∑ c ∈ S, f c (τ c) + lamA k R * ∑ c ∈ S, ∑ d ∈ T with d ≠ τ c, f c d := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  exact sum_ite_tau (hτ hc) _ _ (f c)

theorem lamA_pos {k : ℕ} (hk : 2 ≤ k) {R : ℝ} (hR : 0 ≤ R) : 0 < lamA k R := by
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  unfold lamA
  have : 0 < R + (k : ℝ) - 1 := by linarith
  have : 0 < (k : ℝ) := by linarith
  positivity

theorem lawT_pos {k : ℕ} (hk : 2 ≤ k) {R : ℝ} (hR : 0 < R) (τ : ℕ → ℕ) (c d : ℕ) :
    0 < lawT k R τ c d := by
  unfold lawT
  split_ifs
  · exact mul_pos hR (lamA_pos hk hR.le)
  · exact lamA_pos hk hR.le

theorem sum_lawT_col {k : ℕ} (hk : 2 ≤ k) {R : ℝ} (hR : 0 ≤ R) {S T : Finset ℕ} (hS : S.card = k)
    {τ : ℕ → ℕ} (hτ : Set.BijOn τ (S : Set ℕ) (T : Set ℕ)) {e : ℕ} (he : e ∈ T) :
    ∑ c ∈ S, lawT k R τ c e = 1 / k := by
  obtain ⟨c₀, hc₀, hτc₀⟩ := hτ.surjOn he
  rw [mem_coe] at hc₀
  have hfilt : S.filter (fun c => e = τ c) = {c₀} := by
    ext c
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hc, hdc⟩
      exact hτ.injOn hc hc₀ (hdc.symm.trans hτc₀.symm)
    · rintro rfl
      exact ⟨hc₀, hτc₀.symm⟩
  have hcard : ((S.filter fun c => ¬ e = τ c).card : ℝ) = (k : ℝ) - 1 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := S) (fun c => e = τ c)
    rw [hfilt, card_singleton, hS] at h1
    have : (S.filter fun c => ¬ e = τ c).card = k - 1 := by omega
    rw [this, Nat.cast_sub (by omega), Nat.cast_one]
  unfold lawT
  rw [Finset.sum_ite, hfilt, sum_singleton, Finset.sum_const, nsmul_eq_mul, hcard]
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  unfold lamA
  have h1 : R + (k : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (k : ℝ) ≠ 0 := by linarith
  field_simp
  ring

theorem sum_lawT_negMulLog {k : ℕ} (hk : 1 ≤ k) {R : ℝ} {S T : Finset ℕ} (hS : S.card = k)
    (hT : T.card = k) {τ : ℕ → ℕ} (hτ : Set.MapsTo τ (S : Set ℕ) (T : Set ℕ)) :
    ∑ c ∈ S, ∑ d ∈ T, negMulLog (lawT k R τ c d) =
      (k : ℝ) * negMulLog (R * lamA k R) + (k : ℝ) * ((k : ℝ) - 1) * negMulLog (lamA k R) := by
  have h : ∀ c ∈ S, ∑ d ∈ T, negMulLog (lawT k R τ c d)
      = negMulLog (R * lamA k R) + ((k : ℝ) - 1) * negMulLog (lamA k R) := by
    intro c hc
    have e : ∀ d ∈ T, negMulLog (lawT k R τ c d)
        = (if d = τ c then negMulLog (R * lamA k R) else negMulLog (lamA k R)) * 1 := by
      intro d _; unfold lawT; split_ifs <;> simp
    rw [sum_congr rfl e, sum_ite_tau (hτ hc), mul_one, sum_const, nsmul_eq_mul, mul_one,
      Finset.filter_ne', card_erase_of_mem (hτ hc), hT, Nat.cast_sub hk, Nat.cast_one]
    ring
  rw [sum_congr rfl h, sum_const, hS, nsmul_eq_mul]
  ring

/-! ### Step 5: the Jensen step -/

/-- **One Gibbs inequality per hub pair.** -/
theorem peel_jensen {S T L : Finset ℕ} {W' : ℕ → ℕ → ℝ} (hW' : ∀ c ∈ S, ∀ e ∈ L, 0 < W' c e)
    {ω : ℕ → ℝ} (hω : ∀ e ∈ L, 0 < ω e) {p3 : ℕ → ℕ → ℕ → ℝ}
    (hp30 : ∀ c ∈ S, ∀ d e, 0 ≤ p3 c d e) (hp3d : ∀ c ∈ S, ∀ d ∈ T, d ∈ L → p3 c d d = 0)
    {lam lam' : ℕ → ℕ → ℝ} (hlam : ∀ c ∈ S, ∀ d ∈ T, 0 < lam c d)
    (hrow : ∀ c ∈ S, ∀ d ∈ T, ∑ e ∈ L, p3 c d e = lam c d)
    (hcol : ∀ c ∈ S, ∀ e ∈ L, ∑ d ∈ T, p3 c d e = lam' c e) :
    ∑ c ∈ S, ∑ e ∈ L, lam' c e * (Real.log (W' c e) + Real.log (ω e))
        + ∑ c ∈ S, ∑ d ∈ T, ∑ e ∈ L, negMulLog (p3 c d e)
        - ∑ c ∈ S, ∑ d ∈ T, negMulLog (lam c d)
      ≤ ∑ c ∈ S, ∑ d ∈ T, lam c d * Real.log (∑ e ∈ L with e ≠ d, W' c e * ω e) := by
  have key : ∀ c ∈ S, ∀ d ∈ T,
      ∑ e ∈ L, p3 c d e * (Real.log (W' c e) + Real.log (ω e)) + ∑ e ∈ L, negMulLog (p3 c d e)
        - negMulLog (lam c d) ≤ lam c d * Real.log (∑ e ∈ L with e ≠ d, W' c e * ω e) := by
    intro c hc d hd
    have hl : 0 < lam c d := hlam c hc d hd
    set T' : ℕ → ℝ := fun e => if e = d then 0 else W' c e * ω e with hT'
    have hg := gibbs L (fun e => p3 c d e / lam c d) T'
      (fun e _ => div_nonneg (hp30 c hc d e) hl.le)
      (by rw [← Finset.sum_div, hrow c hc d hd, div_self hl.ne'])
      (fun e he hp => by
        have hp3p : 0 < p3 c d e := by
          by_contra h0
          have : p3 c d e = 0 := le_antisymm (not_lt.mp h0) (hp30 c hc d e)
          rw [this, zero_div] at hp
          exact lt_irrefl 0 hp
        have hed : e ≠ d := by
          rintro rfl
          rw [hp3d c hc e hd he] at hp3p
          exact lt_irrefl 0 hp3p
        simp only [hT', hed, ite_false]
        exact mul_pos (hW' c hc e he) (hω e he))
      (fun e he => by
        simp only [hT']
        split_ifs
        · exact le_rfl
        · exact (mul_pos (hW' c hc e he) (hω e he)).le)
    have hsumT : ∑ e ∈ L, T' e = ∑ e ∈ L with e ≠ d, W' c e * ω e := by
      rw [Finset.sum_filter]
      refine sum_congr rfl fun e _ => ?_
      simp only [hT']
      by_cases h : e = d <;> simp [h]
    rw [hsumT] at hg
    have hterm : ∀ e ∈ L, lam c d * (p3 c d e / lam c d * Real.log (T' e / (p3 c d e / lam c d)))
        = p3 c d e * (Real.log (W' c e) + Real.log (ω e)) + negMulLog (p3 c d e)
          + p3 c d e * Real.log (lam c d) := by
      intro e he
      rcases (hp30 c hc d e).eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · have hed : e ≠ d := by
          rintro rfl
          rw [hp3d c hc e hd he] at hpos
          exact lt_irrefl 0 hpos
        simp only [hT', hed, ite_false]
        have hW := hW' c hc e he
        have hw := hω e he
        rw [negMulLog, Real.log_div (mul_pos hW hw).ne' (div_pos hpos hl).ne',
          Real.log_mul hW.ne' hw.ne', Real.log_div hpos.ne' hl.ne']
        field_simp
        ring
    have h2 := mul_le_mul_of_nonneg_left hg hl.le
    rw [Finset.mul_sum, sum_congr rfl hterm, sum_add_distrib, sum_add_distrib, ← Finset.sum_mul,
      hrow c hc d hd] at h2
    have hnl : negMulLog (lam c d) = -(lam c d * Real.log (lam c d)) := by rw [negMulLog]; ring
    linarith
  have hsum := Finset.sum_le_sum fun c hc => Finset.sum_le_sum fun d hd => key c hc d hd
  have hswap : ∑ c ∈ S, ∑ d ∈ T, ∑ e ∈ L, p3 c d e * (Real.log (W' c e) + Real.log (ω e))
      = ∑ c ∈ S, ∑ e ∈ L, lam' c e * (Real.log (W' c e) + Real.log (ω e)) := by
    refine sum_congr rfl fun c hc => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun e he => ?_
    rw [← Finset.sum_mul, hcol c hc e he]
  simp only [sum_sub_distrib, sum_add_distrib] at hsum
  rw [hswap] at hsum
  linarith

/-! ### Lemma C -/

/-- `φ(s) = (k - 1) / (s + k - 2)`. -/
noncomputable def phiK (k : ℕ) (s : ℝ) : ℝ := ((k : ℝ) - 1) / (s + (k : ℝ) - 2)

/-- The unit `κ` of the constant chain. -/
noncomputable def kap (k : ℕ) (s t : ℝ) : ℝ := 1 / ((k : ℝ) * ((k : ℝ) - 1) * (s + t + (k : ℝ) - 2))

section LemmaC

variable {k : ℕ} {s t : ℝ}

theorem lamA_eq_of {R X : ℝ} (h : X * ((k : ℝ) * (R + (k : ℝ) - 1)) = 1) : lamA k R = X := by
  have hne : (k : ℝ) * (R + k - 1) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h; exact zero_ne_one h
  unfold lamA
  rw [eq_comm, eq_div_iff hne]
  exact h

theorem kap_mul {X : ℝ} (hk : 3 ≤ k) (hs : 0 < s) (ht : 0 < t)
    (hX : X = (k : ℝ) * ((k : ℝ) - 1) * (s + t + (k : ℝ) - 2)) : kap k s t * X = 1 := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hZ : (k : ℝ) * ((k : ℝ) - 1) * (s + t + (k : ℝ) - 2) ≠ 0 := by
    have : 0 < s + t + (k : ℝ) - 2 := by linarith
    have : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    positivity
  rw [kap, hX, one_div, inv_mul_cancel₀ hZ]

theorem lamA_R (hk : 3 ≤ k) (hs : 0 < s) (ht : 0 < t) :
    lamA k (s * (((k : ℝ) - 1) / (t + (k : ℝ) - 2))) = kap k s t * (t + (k : ℝ) - 2) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hu : t + (k : ℝ) - 2 ≠ 0 := by linarith
  have hq : (t + (k : ℝ) - 2) * (((k : ℝ) - 1) / (t + (k : ℝ) - 2)) = (k : ℝ) - 1 :=
    mul_div_cancel₀ _ hu
  apply lamA_eq_of
  have := kap_mul (X := (t + (k : ℝ) - 2) * ((k : ℝ) * (s * (((k : ℝ) - 1) / (t + (k : ℝ) - 2))
    + (k : ℝ) - 1))) hk hs ht (by linear_combination ((k : ℝ) * s) * hq)
  linear_combination this

theorem RlamA_R (hk : 3 ≤ k) (hs : 0 < s) (ht : 0 < t) :
    s * (((k : ℝ) - 1) / (t + (k : ℝ) - 2)) * lamA k (s * (((k : ℝ) - 1) / (t + (k : ℝ) - 2))) =
      kap k s t * (s * ((k : ℝ) - 1)) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hu : t + (k : ℝ) - 2 ≠ 0 := by linarith
  have hq : (t + (k : ℝ) - 2) * (((k : ℝ) - 1) / (t + (k : ℝ) - 2)) = (k : ℝ) - 1 :=
    mul_div_cancel₀ _ hu
  rw [lamA_R hk hs ht]
  linear_combination (kap k s t * s) * hq

theorem lamA_R' (hk : 3 ≤ k) (hs : 0 < s) (ht : 0 < t) :
    lamA k (phiK k s * t) = kap k s t * (s + (k : ℝ) - 2) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hu : s + (k : ℝ) - 2 ≠ 0 := by linarith
  have hq : (s + (k : ℝ) - 2) * phiK k s = (k : ℝ) - 1 := by
    rw [phiK]; exact mul_div_cancel₀ _ hu
  apply lamA_eq_of
  have := kap_mul (X := (s + (k : ℝ) - 2) * ((k : ℝ) * (phiK k s * t + (k : ℝ) - 1))) hk hs ht
    (by linear_combination ((k : ℝ) * t) * hq)
  linear_combination this

theorem RlamA_R' (hk : 3 ≤ k) (hs : 0 < s) (ht : 0 < t) :
    phiK k s * t * lamA k (phiK k s * t) = kap k s t * (t * ((k : ℝ) - 1)) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hu : s + (k : ℝ) - 2 ≠ 0 := by linarith
  have hq : (s + (k : ℝ) - 2) * phiK k s = (k : ℝ) - 1 := by
    rw [phiK]; exact mul_div_cancel₀ _ hu
  rw [lamA_R' hk hs ht]
  linear_combination (kap k s t * t) * hq

/-- **Lemma C**: the entropy bookkeeping of the constant chain. -/
theorem lemmaC_identity (hk : 3 ≤ k) (hs : 0 < s) (ht : 0 < t) {A' : ℝ} (hA : 0 < A') :
    (k : ℝ) * (kap k s t * (t * ((k : ℝ) - 1))) * Real.log (t * A')
        + (k : ℝ) * ((k : ℝ) - 1) * (kap k s t * (s + (k : ℝ) - 2)) * Real.log A'
        + kap k s t * ((k : ℝ) * entC k s t)
        + negMulLog (kap k s t) * (1 / kap k s t)
        - ((k : ℝ) * negMulLog (kap k s t * (s * ((k : ℝ) - 1)))
          + (k : ℝ) * ((k : ℝ) - 1) * negMulLog (kap k s t * (t + (k : ℝ) - 2)))
      = (k : ℝ) * (kap k s t * (s * ((k : ℝ) - 1))) * Real.log (((k : ℝ) - 1) * A')
        + (k : ℝ) * ((k : ℝ) - 1) * (kap k s t * (t + (k : ℝ) - 2))
          * Real.log (A' * (t + (k : ℝ) - 2)) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have htk : 0 < t + (k : ℝ) - 2 := by linarith
  set K := kap k s t with hK
  have hKpos : 0 < K := by
    rw [hK, kap]; have : 0 < s + t + (k : ℝ) - 2 := by linarith
    positivity
  have hKZ := kap_mul (X := (k : ℝ) * ((k : ℝ) - 1) * (s + t + (k : ℝ) - 2)) hk hs ht rfl
  rw [← hK] at hKZ
  rw [Real.log_mul ht.ne' hA.ne', Real.log_mul hk1.ne' hA.ne', Real.log_mul hA.ne' htk.ne', entC]
  simp only [negMulLog]
  rw [Real.log_mul hKpos.ne' (mul_pos hs hk1).ne', Real.log_mul hKpos.ne' htk.ne',
    Real.log_mul hs.ne' hk1.ne']
  have e1 : -K * Real.log K * (1 / K) = -Real.log K := by field_simp
  rw [e1]
  linear_combination (Real.log K) * hKZ

end LemmaC

/-! ### Lemma P -/

theorem ratio_step {k : ℕ} (hk : 3 ≤ k) {D' A' : ℝ} (hD : 0 < D') (hA : 0 < A') :
    ((k : ℝ) - 1) * A' / (D' + ((k : ℝ) - 2) * A') = ((k : ℝ) - 1) / (D' / A' + (k : ℝ) - 2) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 0 < D' + ((k : ℝ) - 2) * A' := by nlinarith
  have h2 : 0 < D' / A' + (k : ℝ) - 2 := by have := div_pos hD hA; linarith
  rw [div_eq_div_iff h1.ne' h2.ne']
  have : A' * (D' / A') = D' := mul_div_cancel₀ _ hA.ne'
  linear_combination ((k : ℝ) - 1) * this

/-- **Lemma P (peeling).** -/
theorem si_step {k : ℕ} (hk : 3 ≤ k) {s D' A' : ℝ} (hs : 0 < s) (hD : 0 < D') (hA : 0 < A')
    (hPR : PRHyp k s (D' / A')) {S T L : Finset ℕ} (hS : S.card = k) (hT : T.card = k)
    (hL : L.card = k) {τ : ℕ → ℕ} (hτ : Set.BijOn τ (S : Set ℕ) (T : Set ℕ))
    (hτI : ∀ c ∈ S, c ∈ T → τ c = c) {W' : ℕ → ℕ → ℝ} (hW' : ∀ c ∈ S, ∀ e ∈ L, 0 < W' c e)
    {γ' : ℝ} (hγ' : 0 < γ')
    (hIH : ∀ τ' : ℕ → ℕ, Set.BijOn τ' (S : Set ℕ) (L : Set ℕ) → (∀ c ∈ S, c ∈ L → τ' c = c) →
      SI k (phiK k s * (D' / A')) S L τ' W' D' A' γ')
    {ω : ℕ → ℝ} (hω : ∀ e ∈ L, 0 < ω e) :
    SI k (s * (((k : ℝ) - 1) * A' / (D' + ((k : ℝ) - 2) * A'))) S T τ
      (fun c d => ∑ e ∈ L with e ≠ d, W' c e * ω e) (((k : ℝ) - 1) * A')
      (D' + ((k : ℝ) - 2) * A') (γ' * gmean L ω) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  rw [ratio_step hk hD hA]
  set t := D' / A' with ht
  have htpos : 0 < t := div_pos hD hA
  have hDt : D' = t * A' := by rw [ht]; field_simp
  have hA2 : D' + ((k : ℝ) - 2) * A' = A' * (t + (k : ℝ) - 2) := by rw [hDt]; ring
  rw [hA2]
  set R := s * (((k : ℝ) - 1) / (t + (k : ℝ) - 2)) with hR
  set R' := phiK k s * t with hR'
  have hRpos : 0 < R := by
    rw [hR]; have : 0 < t + (k : ℝ) - 2 := by linarith
    have : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    positivity
  have hR'pos : 0 < R' := by
    rw [hR', phiK]; have : 0 < s + (k : ℝ) - 2 := by linarith
    have : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    positivity
  set K := kap k s t with hK
  have hKpos : 0 < K := by
    rw [hK, kap]; have : 0 < s + t + (k : ℝ) - 2 := by linarith
    have : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    positivity
  obtain ⟨τ', hτ', hτ'I, y, hy0, hyd, hyrow, hycol, hyent⟩ :=
    exists_coupling hk hs.le htpos.le hPR hS hT hL hτ hτI
  have hlA : lamA k R = K * (t + (k : ℝ) - 2) := lamA_R hk hs htpos
  have hRlA : R * lamA k R = K * (s * ((k : ℝ) - 1)) := RlamA_R hk hs htpos
  have hlA' : lamA k R' = K * (s + (k : ℝ) - 2) := lamA_R' hk hs htpos
  have hRlA' : R' * lamA k R' = K * (t * ((k : ℝ) - 1)) := RlamA_R' hk hs htpos
  -- the coupling and its marginals
  have hrow : ∀ c ∈ S, ∀ d ∈ T, ∑ e ∈ L, K * y c d e = lawT k R τ c d := by
    intro c hc d hd
    rw [← Finset.mul_sum, hyrow c hc d hd, lawT]
    split_ifs
    · rw [hRlA]
    · rw [hlA]
  have hcol : ∀ c ∈ S, ∀ e ∈ L, ∑ d ∈ T, K * y c d e = lawT k R' τ' c e := by
    intro c hc e he
    rw [← Finset.mul_sum, hycol c hc e he, lawT]
    split_ifs
    · rw [hRlA']
    · rw [hlA']
  have hJ := peel_jensen hW' hω (p3 := fun c d e => K * y c d e)
    (fun c hc d e => mul_nonneg hKpos.le (hy0 c hc d e))
    (fun c hc d hd hdL => by rw [hyd c hc d hd hdL, mul_zero])
    (fun c _ d _ => lawT_pos (by omega) hRpos τ c d) hrow hcol
  -- the left side of the Jensen step
  have hω_sum : ∑ c ∈ S, ∑ e ∈ L, lawT k R' τ' c e * (Real.log (W' c e) + Real.log (ω e))
      = ((R' * lamA k R') * ∑ c ∈ S, Real.log (W' c (τ' c))
          + lamA k R' * ∑ c ∈ S, ∑ d ∈ L with d ≠ τ' c, Real.log (W' c d))
        + Real.log (gmean L ω) := by
    simp only [mul_add, sum_add_distrib]
    rw [sum_lawT_mul hτ'.mapsTo, Finset.sum_comm (s := S) (t := L), log_gmean, hL]
    congr 1
    rw [Finset.mul_sum]
    refine sum_congr rfl fun e he => ?_
    rw [← Finset.sum_mul, sum_lawT_col (by omega) hR'pos.le hS hτ' he]
    ring
  have hIHτ := hIH τ' hτ' hτ'I
  unfold SI at hIHτ
  rw [hRlA', hlA', hDt] at hIHτ
  -- the entropy of the coupling
  have hysum : ∑ c ∈ S, ∑ d ∈ T, ∑ e ∈ L, y c d e = 1 / K := by
    have h1 : ∀ c ∈ S, ∑ d ∈ T, ∑ e ∈ L, y c d e
        = s * ((k : ℝ) - 1) + ((k : ℝ) - 1) * (t + (k : ℝ) - 2) := by
      intro c hc
      have e : ∀ d ∈ T, ∑ e ∈ L, y c d e
          = (if d = τ c then s * ((k : ℝ) - 1) else t + (k : ℝ) - 2) * 1 := by
        intro d hd; rw [hyrow c hc d hd, mul_one]
      have hτc : τ c ∈ T := hτ.mapsTo (mem_coe.mpr hc)
      rw [sum_congr rfl e, sum_ite_tau hτc, mul_one, sum_const, nsmul_eq_mul, mul_one,
        Finset.filter_ne', card_erase_of_mem hτc, hT, Nat.cast_sub (by omega : 1 ≤ k),
        Nat.cast_one]
      ring
    rw [sum_congr rfl h1, sum_const, hS, nsmul_eq_mul]
    have := kap_mul (X := (k : ℝ) * ((k : ℝ) - 1) * (s + t + (k : ℝ) - 2)) hk hs htpos rfl
    rw [← hK] at this
    rw [eq_div_iff hKpos.ne']
    linear_combination this
  have hent : ∑ c ∈ S, ∑ d ∈ T, ∑ e ∈ L, negMulLog (K * y c d e)
      = negMulLog K * (1 / K) + K * ∑ c ∈ S, ∑ d ∈ T, ∑ e ∈ L, negMulLog (y c d e) := by
    rw [← hysum]
    simp only [negMulLog_mul, sum_add_distrib, Finset.mul_sum]
    congr 1
    refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => sum_congr rfl fun e _ => by ring
  have hlawent := sum_lawT_negMulLog (R := R) (by omega : 1 ≤ k) hS hT hτ.mapsTo
  rw [hRlA, hlA] at hlawent
  have hC := lemmaC_identity hk hs htpos hA
  rw [← hK] at hC
  -- assemble
  unfold SI
  rw [← sum_lawT_mul hτ.mapsTo (fun c d => Real.log (∑ e ∈ L with e ≠ d, W' c e * ω e)),
    hRlA, hlA, Real.log_mul hγ'.ne' (gmean_pos _ _).ne']
  rw [hRlA', hlA'] at hω_sum
  rw [hω_sum, hent, hlawent] at hJ
  have hyK : K * ((k : ℝ) * entC k s t) ≤ K * ∑ c ∈ S, ∑ d ∈ T, ∑ e ∈ L, negMulLog (y c d e) :=
    mul_le_mul_of_nonneg_left hyent hKpos.le
  linarith

/-! ### The induction -/

/-- The lower end `φ(ρ²)` of the interval of `s`. -/
noncomputable def sLo (k : ℕ) : ℝ := phiK k (rho k ^ 2)

theorem rho_ge_one {k : ℕ} (hk : 3 ≤ k) : 1 ≤ rho k := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  rw [rho, le_div_iff₀ (by linarith)]; linarith

theorem rho_cube_le {k : ℕ} (hk : 4 ≤ k) : rho k ^ 3 ≤ 5 := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : rho k ≤ 3 / 2 := by
    rw [rho, div_le_iff₀ (by linarith)]; linarith
  have h0 : 0 ≤ rho k := by linarith [rho_ge_one (show 3 ≤ k by omega)]
  calc rho k ^ 3 ≤ (3 / 2) ^ 3 := pow_le_pow_left₀ h0 h1 3
    _ ≤ 5 := by norm_num

theorem phiK_mem {k : ℕ} (hk : 3 ≤ k) {s : ℝ} (hs : s ∈ Set.Icc (sLo k) (rho k ^ 2)) :
    phiK k s ∈ Set.Icc (sLo k) (rho k ^ 2) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hr := rho_ge_one hk
  have hslo : 0 < sLo k := by
    rw [sLo, phiK]; have : 0 < rho k ^ 2 + (k : ℝ) - 2 := by nlinarith
    exact div_pos (by linarith) this
  have hs0 : 0 < s := lt_of_lt_of_le hslo hs.1
  constructor
  · rw [sLo, phiK, phiK]
    exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith [hs.2])
  · rw [phiK]
    calc ((k : ℝ) - 1) / (s + (k : ℝ) - 2) ≤ ((k : ℝ) - 1) / ((k : ℝ) - 2) :=
          div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
      _ = rho k := rfl
      _ ≤ rho k ^ 2 := by nlinarith

/-- **The strip inequality for paths**, given the pair-row inequality on `I_k × [tLo k, ρ]`. -/
theorem si_path {k : ℕ} (hk : 4 ≤ k)
    (hPR : ∀ s ∈ Set.Icc (sLo k) (rho k ^ 2), ∀ t ∈ Set.Icc (tLo k) (rho k), PRHyp k s t) :
    ∀ (m : ℕ) (s : ℝ), s ∈ Set.Icc (sLo k) (rho k ^ 2) →
      ∀ {S T : Finset ℕ}, S.card = k → T.card = k → ∀ {τ : ℕ → ℕ},
      Set.BijOn τ (S : Set ℕ) (T : Set ℕ) → (∀ c ∈ S, c ∈ T → τ c = c) →
      ∀ (L : Fin (m + 1) → Finset ℕ) (ω : Fin (m + 1) → ℕ → ℝ), (∀ j, (L j).card = k) →
      (∀ j, ∀ e ∈ L j, 0 < ω j e) →
      SI k (s * (pD k m / pA k m)) S T τ (pathW m L ω) (pD k m) (pA k m)
        (∏ j, gmean (L j) (ω j))
  | 0, s, hs, S, T, hS, hT, τ, hτ, hτI, L, ω, hL, hω => by
    have hk3 : 3 ≤ k := by omega
    have hr := rho_ge_one hk3
    have hslo : 0 < sLo k := by
      have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
      rw [sLo, phiK]; have : 0 < rho k ^ 2 + (k : ℝ) - 2 := by nlinarith
      exact div_pos (by linarith) this
    have hs0 : 0 < s := lt_of_lt_of_le hslo hs.1
    have hR : s * (pD k 0 / pA k 0) = s * rho k := by rw [pD_zero, pA_zero, rho]
    rw [hR, Fin.prod_univ_one, pathW_zero, pD_zero, pA_zero]
    unfold SI lamA
    refine si_one (Or.inr ⟨hk, ?_⟩) (by positivity) hS hT (hL 0) τ hτ hτI (hω 0)
    calc s * rho k ≤ rho k ^ 2 * rho k := mul_le_mul_of_nonneg_right hs.2 (by linarith)
      _ = rho k ^ 3 := by ring
      _ ≤ 5 := rho_cube_le hk
  | m + 1, s, hs, S, T, hS, hT, τ, hτ, hτI, L, ω, hL, hω => by
    have hk3 : 3 ≤ k := by omega
    have hr := rho_ge_one hk3
    have hslo : 0 < sLo k := by
      have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
      rw [sLo, phiK]; have : 0 < rho k ^ 2 + (k : ℝ) - 2 := by nlinarith
      exact div_pos (by linarith) this
    have hs0 : 0 < s := lt_of_lt_of_le hslo hs.1
    have hstep := si_step hk3 hs0 (pD_pos hk3 m) (pA_pos hk3 m)
      (hPR s hs _ (pRatio_mem hk3 m)) hS hT (hL (Fin.last (m + 1))) hτ hτI
      (fun c _ e _ => pathW_pos hk3 m _ _ (fun j => hL _) (fun j => hω _) c e)
      (Finset.prod_pos fun j _ => gmean_pos _ _)
      (fun τ' hτ' hτ'I => si_path hk hPR m (phiK k s) (phiK_mem hk3 hs) hS (hL _) hτ' hτ'I
        (fun j => L j.castSucc) (fun j => ω j.castSucc) (fun j => hL _) (fun j => hω _))
      (hω (Fin.last (m + 1)))
    rw [pD_succ, pA_succ, Fin.prod_univ_castSucc]
    exact hstep

end Outerplanar.Wecc
