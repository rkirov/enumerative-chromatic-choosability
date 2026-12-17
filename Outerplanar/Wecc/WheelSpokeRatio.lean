/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.WheelSpoke

/-!
# Wheels with a replaced spoke: the ratios (Lemma R′)

For the wheel with `q = p + 2 ≥ 3` rim vertices, every rim edge and the spoke to the last rim
vertex replaced by paths (`wheelSpoke p m`), and `k ≥ 4`:

* `spoke_ratio_mem` — the spoke ratio `s_sp = R_sp / t_sp` lies in `𝔻_k`;
* `rim_ratio_mem` — every rim ratio `s_j = R_j / t_j` lies in `[(k - 1)/(k + 1), ρ (1 + ε₀)]`
  (the far strips even in `[ρ (1 - ε₀), ρ (1 + ε₀)]`, which is not needed).

## Provenance

`ai_research_notes/k24free/FABLE_WHEELS.md`, §5.1 (Lemma R′), used in
`ai_research_notes/k24free/FABLE_CHAINS.md`, §5 (Theorem W★ with a replaced spoke); refereed in
`ai_research_notes/k24free/REFEREE_WHEELS.md` and `ai_research_notes/k24free/REFEREE_CHAINS.md`
(2026-12 AI research collaboration on this repository).

Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc

open Finset

theorem coreW_spoke {p : ℕ} (D A : Option (Fin (p + 2)) → ℝ) (φ : Option (Fin (p + 2)) → ℕ) :
    coreW (spU p) (spV p) D A φ
      = cW (D none) (A none) (φ none) (φ (some (Fin.last (p + 1)))) *
        ∏ j, cW (D (some j)) (A (some j)) (φ (some j)) (φ (some (finRotate (p + 2) j))) := by
  unfold coreW
  rw [Fintype.prod_option]
  rfl

/-- The strip factors of the rim edges. -/
def rimF {p : ℕ} (n : ℝ) (D A : Option (Fin (p + 2)) → ℝ) (j : Fin (p + 2)) : JIp n :=
  stripJI n (D (some j)) (A (some j))

/-- The constant mass of the colourings with a condition on rim edge `j`. -/
theorem rim_filter_mass {p k : ℕ} (D A : Option (Fin (p + 2)) → ℝ) (j : Fin (p + 2))
    (x : JIp (((k - 1 : ℕ)) : ℝ)) (P : ℕ → ℕ → Prop) [DecidableRel P]
    (hx : ∀ c e, (if P c e then cW (D (some j)) (A (some j)) c e else 0) = x.val c e) :
    ∑ φ ∈ (cCols (starS p) k).filter
        (fun φ => P (φ (spU p (some j))) (φ (spV p (some j)))), coreW (spU p) (spV p) D A φ
      = ∑ φ ∈ cCols (starS p) k, (if φ none = φ (some (Fin.last (p + 1))) then D none else A none)
          * ∏ i, (Function.update (rimF _ D A) j x i).val (φ (some i))
            (φ (some (finRotate (p + 2) i))) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [coreW_spoke]
  change (if P (φ (some j)) (φ (some (finRotate (p + 2) j))) then _ else 0) = _
  rw [← Finset.mul_prod_erase univ _ (mem_univ j), ← Finset.mul_prod_erase univ _ (mem_univ j),
    Function.update_self, ← hx]
  have hrest : ∏ i ∈ univ.erase j, cW (D (some i)) (A (some i)) (φ (some i))
        (φ (some (finRotate (p + 2) i)))
      = ∏ i ∈ univ.erase j, (Function.update (rimF _ D A) j x i).val (φ (some i))
          (φ (some (finRotate (p + 2) i))) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hi), rimF, cW_eq_val]
  rw [hrest]
  unfold cW
  by_cases hP : P (φ (some j)) (φ (some (finRotate (p + 2) j)))
  · simp only [hP, ite_true]
  · simp only [hP, ite_false, zero_mul, mul_zero]

/-- The constant mass of the colourings with a condition on the spoke. -/
theorem spoke_filter_mass {p k : ℕ} (D A : Option (Fin (p + 2)) → ℝ) (D' A' : ℝ)
    (P : ℕ → ℕ → Prop) [DecidableRel P]
    (hx : ∀ c e, (if P c e then cW (D none) (A none) c e else 0) = if c = e then D' else A') :
    ∑ φ ∈ (cCols (starS p) k).filter
        (fun φ => P (φ (spU p none)) (φ (spV p none))), coreW (spU p) (spV p) D A φ
      = ∑ φ ∈ cCols (starS p) k, (if φ none = φ (some (Fin.last (p + 1))) then D' else A')
          * ∏ i, (rimF (((k - 1 : ℕ)) : ℝ) D A i).val (φ (some i))
            (φ (some (finRotate (p + 2) i))) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [coreW_spoke, ← hx]
  change (if P (φ none) (φ (some (Fin.last (p + 1)))) then _ else 0) = _
  have hrest : ∏ i, cW (D (some i)) (A (some i)) (φ (some i)) (φ (some (finRotate (p + 2) i)))
      = ∏ i, (rimF (((k - 1 : ℕ)) : ℝ) D A i).val (φ (some i))
          (φ (some (finRotate (p + 2) i))) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [rimF, cW_eq_val]
  rw [hrest]
  by_cases hP : P (φ none) (φ (some (Fin.last (p + 1)))) <;>
    simp only [hP, ite_true, ite_false, zero_mul]

/-! ### The ratio bounds, as real inequalities -/

theorem eps0_mul_ge {k : ℕ} (hk : 4 ≤ k) {aR : ℝ}
    (haR : ((k : ℝ) - 2) * ((k : ℝ) ^ 2 - 3 * k + 4) ≤ aR) : 1 ≤ eps0 k * aR := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hP : 0 < (k : ℝ) * ((k : ℝ) - 2) * ((k : ℝ) - 3) := by
    have : (0 : ℝ) < (k : ℝ) - 3 := by linarith
    have : (0 : ℝ) < (k : ℝ) - 2 := by linarith
    positivity
  have h1 : (k : ℝ) * ((k : ℝ) - 2) * ((k : ℝ) - 3) ≤ aR := le_trans (by nlinarith) haR
  rw [eps0, one_div, ← div_eq_inv_mul, le_div_iff₀ hP]
  linarith

/-- **The ratio of a rim strip** from its constant masses `k E` and `k N`: in
`[(k - 1)/(k + 1), ρ (1 + ε₀)]`. -/
theorem rim_ratio_bounds {k : ℕ} (hk : 4 ≤ k) {Asp Dsp Aj Dj aR dR BE BN : ℝ} (hAsp : 0 < Asp)
    (hDsp : 0 < Dsp) (hAj : 0 < Aj) (hDj : 0 < Dj) (hdR : dR = 1 ∨ dR = -1)
    (haR : ((k : ℝ) - 2) * ((k : ℝ) ^ 2 - 3 * k + 4) ≤ aR) (hBN : 0 ≤ BN)
    (hup : ((k : ℝ) - 2) * Aj * BE ≤ Dj * BN)
    (hlo : Dsp * (Dj * BN - ((k : ℝ) + 1) * Aj * BE)
      ≤ Aj * Asp * ((k : ℝ) - 1) * Dj * (3 * aR - ((k : ℝ) + 1))) :
    0 < Asp * ((k : ℝ) - 1) * (Aj * ((k : ℝ) - 2) * aR) + Dsp * BN ∧
    dLo k ≤ ((k : ℝ) - 1) * (Asp * ((k : ℝ) - 1) * (Dj * (aR + dR)) + Dsp * BE)
      / (Asp * ((k : ℝ) - 1) * (Aj * ((k : ℝ) - 2) * aR) + Dsp * BN) / (Dj / Aj) ∧
    ((k : ℝ) - 1) * (Asp * ((k : ℝ) - 1) * (Dj * (aR + dR)) + Dsp * BE)
      / (Asp * ((k : ℝ) - 1) * (Aj * ((k : ℝ) - 2) * aR) + Dsp * BN) / (Dj / Aj)
      ≤ rho k * (1 + eps0 k) := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hk2 : (0 : ℝ) < (k : ℝ) - 2 := by linarith
  have hq4 : (0 : ℝ) < (k : ℝ) ^ 2 - 3 * k + 4 := by nlinarith
  have haR0 : 0 < aR := lt_of_lt_of_le (mul_pos hk2 hq4) haR
  have he := eps0_mul_ge hk haR
  have hdR1 : dR ≤ 1 ∧ -1 ≤ dR := by rcases hdR with h | h <;> rw [h] <;> norm_num
  set Ee := Asp * ((k : ℝ) - 1) * (Dj * (aR + dR)) + Dsp * BE with hEedef
  set Nn := Asp * ((k : ℝ) - 1) * (Aj * ((k : ℝ) - 2) * aR) + Dsp * BN with hNndef
  have hNn : 0 < Nn := by
    have : 0 < Asp * ((k : ℝ) - 1) * (Aj * ((k : ℝ) - 2) * aR) := by positivity
    have : 0 ≤ Dsp * BN := by positivity
    linarith
  have hs : ((k : ℝ) - 1) * Ee / Nn / (Dj / Aj) = ((k : ℝ) - 1) * Ee * Aj / (Nn * Dj) := by
    field_simp
  refine ⟨hNn, ?_, ?_⟩
  · rw [hs, dLo, div_le_div_iff₀ (by linarith) (by positivity)]
    have key : Nn * Dj ≤ ((k : ℝ) + 1) * (Ee * Aj) := by
      have h3 : Aj * Asp * ((k : ℝ) - 1) * Dj * (3 * aR - ((k : ℝ) + 1))
          ≤ Aj * Asp * ((k : ℝ) - 1) * Dj * (3 * aR + ((k : ℝ) + 1) * dR) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
      rw [hEedef, hNndef]
      nlinarith
    nlinarith
  · rw [hs, div_le_iff₀ (by positivity)]
    have key : ((k : ℝ) - 2) * (Ee * Aj) ≤ (1 + eps0 k) * (Nn * Dj) := by
      have he0 : 0 ≤ eps0 k := by
        unfold eps0
        have : (0 : ℝ) < (k : ℝ) - 3 := by linarith
        positivity
      have h1 : dR ≤ eps0 k * aR := le_trans hdR1.1 he
      have h2 : Asp * ((k : ℝ) - 1) * Dj * Aj * ((k : ℝ) - 2) * dR
          ≤ Asp * ((k : ℝ) - 1) * Dj * Aj * ((k : ℝ) - 2) * (eps0 k * aR) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : 0 ≤ eps0 k * (Dsp * BN * Dj) := by positivity
      have h4 : Dsp * (((k : ℝ) - 2) * Aj * BE) ≤ Dsp * (Dj * BN) :=
        mul_le_mul_of_nonneg_left hup hDsp.le
      rw [hEedef, hNndef]
      nlinarith
    have hr : rho k * (1 + eps0 k) * (Nn * Dj)
        = ((k : ℝ) - 1) / ((k : ℝ) - 2) * ((1 + eps0 k) * (Nn * Dj)) := by
      rw [rho]; ring
    rw [hr, div_mul_eq_mul_div, le_div_iff₀ hk2]
    nlinarith

/-- The inequality behind the lower bound at the two strips next to the replaced spoke. -/
theorem near_ineq {k : ℕ} (hk : 4 ≤ k) {Asp Dsp aL e aQ dQ : ℝ} (hAsp : 0 < Asp)
    (hDsp : Dsp ≤ rho k * Asp) (haL : (k : ℝ) - 2 ≤ aL) (he : e = 1 ∨ e = -1)
    (heL : e = -1 → (k : ℝ) ^ 2 - 3 * k + 3 ≤ aL) (haQ : (k : ℝ) - 2 ≤ aQ)
    (hdQ : dQ = 1 ∨ dQ = -1) :
    Dsp * (aL * (((k : ℝ) - 1) * aQ + dQ))
      ≤ Asp * (3 * (aL * (((k : ℝ) - 1) * aQ + dQ) + e * aQ) - ((k : ℝ) + 1)) := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hrho : rho k ≤ 3 / 2 := by
    rw [rho, div_le_iff₀ (by linarith)]; linarith
  have hrs : ((k : ℝ) - 1) * aQ - 1 ≤ ((k : ℝ) - 1) * aQ + dQ := by
    rcases hdQ with h | h <;> rw [h] <;> linarith
  have hX0 : 0 ≤ aL * (((k : ℝ) - 1) * aQ + dQ) := by
    apply mul_nonneg (by linarith); nlinarith
  have hX : aL * (((k : ℝ) - 1) * aQ - 1) ≤ aL * (((k : ℝ) - 1) * aQ + dQ) :=
    mul_le_mul_of_nonneg_left hrs (by linarith)
  set X := aL * (((k : ℝ) - 1) * aQ + dQ) with hXdef
  have h1 : Dsp * X ≤ 3 / 2 * Asp * X := by
    have := mul_le_mul_of_nonneg_right (hDsp.trans (mul_le_mul_of_nonneg_right hrho hAsp.le)) hX0
    linarith
  suffices h : (k : ℝ) + 1 ≤ 3 / 2 * X + 3 * e * aQ by nlinarith
  have hq1 : 0 ≤ ((k : ℝ) - 2) * (((k : ℝ) - 1) * aQ - 1 - 2) := by
    apply mul_nonneg (by linarith); nlinarith
  rcases he with h | h
  · rw [h]
    have : ((k : ℝ) - 2) * (((k : ℝ) - 1) * aQ - 1) ≤ X :=
      le_trans (mul_le_mul_of_nonneg_right haL (by nlinarith)) hX
    nlinarith
  · have haL' := heL h
    rw [h]
    have : ((k : ℝ) ^ 2 - 3 * k + 3) * (((k : ℝ) - 1) * aQ - 1) ≤ X :=
      le_trans (mul_le_mul_of_nonneg_right haL' (by nlinarith)) hX
    nlinarith

/-- **The spoke ratio** `(k - 1) a a' y / (a_P + d_P)` lies in `𝔻_k`, where
`(k - 1)(a_P + d_P) = y (N a + e)(N a' + e') + (N - 1) e e' d`. -/
theorem spoke_ratio_bounds {k : ℕ} (hk : 4 ≤ k) {a a' e e' y d T : ℝ}
    (ha : (k : ℝ) - 2 ≤ a) (ha' : (k : ℝ) - 2 ≤ a') (he : e = 1 ∨ e = -1)
    (he' : e' = 1 ∨ e' = -1) (hd : d = 1 ∨ d = -1) (hy : 1 ≤ y)
    (hT : ((k : ℝ) - 1) * T = y * (((k : ℝ) - 1) * a + e) * (((k : ℝ) - 1) * a' + e')
      + ((k : ℝ) - 2) * (e * e' * d)) :
    0 < T ∧ ((k : ℝ) - 1) * a * a' * y / T ∈ DK k := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hk3 : (0 : ℝ) < (k : ℝ) - 3 := by linarith
  have hee : e * e' * d ≤ 1 ∧ -1 ≤ e * e' * d := by
    rcases he with h | h <;> rcases he' with h' | h' <;> rcases hd with h'' | h'' <;>
      rw [h, h', h''] <;> norm_num
  have hea : -1 ≤ e ∧ e ≤ 1 := by rcases he with h | h <;> rw [h] <;> norm_num
  have hea' : -1 ≤ e' ∧ e' ≤ 1 := by rcases he' with h | h <;> rw [h] <;> norm_num
  have hab : a + a' ≤ a * a' := by nlinarith
  have hpa : 0 ≤ a * a' - a - a' := by linarith
  -- the main products
  have hU1 : ((k : ℝ) - 1) * a + e ≤ ((k : ℝ) - 1) * a + 1 := by linarith
  have hU2 : ((k : ℝ) - 1) * a' + e' ≤ ((k : ℝ) - 1) * a' + 1 := by linarith
  have hL1 : ((k : ℝ) - 1) * a - 1 ≤ ((k : ℝ) - 1) * a + e := by linarith
  have hL2 : ((k : ℝ) - 1) * a' - 1 ≤ ((k : ℝ) - 1) * a' + e' := by linarith
  have hp1 : 0 ≤ ((k : ℝ) - 1) * a - 1 := by nlinarith
  have hp2 : 0 ≤ ((k : ℝ) - 1) * a' - 1 := by nlinarith
  have hprodU := mul_le_mul hU1 hU2 (by linarith) (by nlinarith)
  have hprodL := mul_le_mul hL1 hL2 hp2 (by linarith)
  have hy0 : 0 ≤ y := by linarith
  have hU := mul_le_mul_of_nonneg_left hprodU hy0
  have hL := mul_le_mul_of_nonneg_left hprodL hy0
  -- lower and upper bounds on (k - 1) T
  have hTlo : ((k : ℝ) - 1) * ((k : ℝ) - 3) * a * a' * y ≤ ((k : ℝ) - 1) * T := by
    rw [hT]
    have h1 : ((k : ℝ) - 1) * ((k : ℝ) - 3) * a * a' * y + ((k : ℝ) - 2)
        ≤ y * ((((k : ℝ) - 1) * a - 1) * (((k : ℝ) - 1) * a' - 1)) := by
      have : 0 ≤ y * (((k : ℝ) - 1) * (a * a' - a - a') + a * a') := by
        apply mul_nonneg hy0; have := mul_nonneg hk1.le hpa; nlinarith
      nlinarith
    nlinarith
  have hThi : ((k : ℝ) - 1) * T ≤ ((k : ℝ) - 1) * ((k : ℝ) + 1) * a * a' * y := by
    rw [hT]
    have h1 : y * ((((k : ℝ) - 1) * a + 1) * (((k : ℝ) - 1) * a' + 1)) + ((k : ℝ) - 2)
        ≤ ((k : ℝ) - 1) * ((k : ℝ) + 1) * a * a' * y := by
      have : 0 ≤ y * (((k : ℝ) - 1) * (a * a' - a - a') + a * a' - 1) := by
        apply mul_nonneg hy0; nlinarith
      nlinarith
    nlinarith
  have hpos : 0 < ((k : ℝ) - 1) * ((k : ℝ) - 3) * a * a' * y := by
    have : 0 < a := by linarith
    have : 0 < a' := by linarith
    positivity
  have hT0 : 0 < T := by
    have := lt_of_lt_of_le hpos hTlo
    exact pos_of_mul_pos_right this hk1.le
  refine ⟨hT0, ?_, ?_⟩
  · rw [dLo, div_le_div_iff₀ (by linarith) hT0]
    nlinarith
  · rw [sStar, div_le_div_iff₀ hT0 hk3]
    nlinarith

end Outerplanar.Wecc
