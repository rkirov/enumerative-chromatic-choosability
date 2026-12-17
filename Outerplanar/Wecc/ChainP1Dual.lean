/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.ChainP1

/-!
# Theorem CH₁ for small `k`: the dual bound (Lemma D)

* `gibbs_one` — Gibbs' inequality: `Σ p log t + H(p) ≤ log Σ t` for a probability vector `p`;
* `core_of_dual` — the normalised one-vertex strip inequality `CoreIneq` from a *dual
  certificate*: probability vectors `p(c, d, ·)` on `L ∖ {c, d}`, one for each cell `(c, d)` of
  `S × T`, whose weighted column sums are `R + k - 1` and whose weighted entropy is at least
  `R k log (k-1) + k (k-1) log (k-2)`;
* `si_of_core`, `chainSI_of_core` — from `CoreIneq` for normalised weights to `ChainSI k 0 R`.

## Provenance

`ai_research_notes/k24free/FABLE_CHAINS.md`, §2.1 (Lemma D; here with one vector per cell
instead of one per forbidden set, which is the same bound when the cells of a forbidden set share
their vector), refereed CORRECT in `ai_research_notes/k24free/REFEREE_CHAINS.md`.

Formalized by Claude.
-/

namespace Outerplanar.Wecc

open Finset

/-- **Gibbs' inequality.** -/
theorem gibbs_one {Z : Finset ℕ} {t p : ℕ → ℝ} (ht : ∀ z ∈ Z, 0 < t z) (hp : ∀ z ∈ Z, 0 ≤ p z)
    (hp1 : ∑ z ∈ Z, p z = 1) :
    ∑ z ∈ Z, p z * Real.log (t z) + ∑ z ∈ Z, Real.negMulLog (p z)
      ≤ Real.log (∑ z ∈ Z, t z) := by
  have hne : Z.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h] at hp1; simp at hp1
  set W := ∑ z ∈ Z, t z with hW
  have hW0 : 0 < W := Finset.sum_pos ht hne
  have hone : ∀ z ∈ Z, p z * Real.log (t z) + Real.negMulLog (p z)
      ≤ p z * Real.log W + (t z / W - p z) := by
    intro z hz
    rcases (hp z hz).eq_or_lt with h | h
    · rw [← h]; simp; exact div_nonneg (ht z hz).le hW0.le
    · have h1 := Real.log_le_sub_one_of_pos (show 0 < t z / (p z * W) by
        have := ht z hz; positivity)
      rw [Real.log_div (ht z hz).ne' (by positivity), Real.log_mul h.ne' hW0.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 h.le
      have e : p z * (t z / (p z * W) - 1) = t z / W - p z := by field_simp
      rw [Real.negMulLog]
      nlinarith
  have hs := Finset.sum_le_sum hone
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div,
    hp1] at hs
  rw [← hW, div_self hW0.ne'] at hs
  linarith

/-- The normalised strip inequality of a one-vertex strip (the form of `ch1_core`). -/
def CoreIneq (k : ℕ) (R : ℝ) (S T L : Finset ℕ) (σ : ℕ → ℕ) (t : ℕ → ℝ) : Prop :=
  R * k * Real.log ((k : ℝ) - 1) + k * ((k : ℝ) - 1) * Real.log ((k : ℝ) - 2)
      + (R + k - 1) * ∑ e ∈ L, Real.log (t e)
    ≤ R * ∑ c ∈ S, Real.log (oneW L t c (σ c))
      + ∑ c ∈ S, ∑ d ∈ T with d ≠ σ c, Real.log (oneW L t c d)

/-- **Lemma D**: the normalised one-vertex strip inequality from a dual certificate. -/
theorem core_of_dual {k : ℕ} {R : ℝ} (hR : 0 ≤ R) {S T L : Finset ℕ} (σ : ℕ → ℕ)
    {t : ℕ → ℝ} (htpos : ∀ e ∈ L, 0 < t e) (p : ℕ → ℕ → ℕ → ℝ)
    (hp0 : ∀ c d z, 0 ≤ p c d z)
    (hsupp : ∀ c d z, z ∈ L → (z = c ∨ z = d) → p c d z = 0)
    (hp1 : ∀ c ∈ S, ∀ d ∈ T, ∑ z ∈ L, p c d z = 1) (hσ : ∀ c ∈ S, σ c ∈ T)
    (hcol : ∀ z ∈ L, ∑ c ∈ S, (R * p c (σ c) z + ∑ d ∈ T with d ≠ σ c, p c d z)
      = R + k - 1)
    (hent : R * k * Real.log ((k : ℝ) - 1) + k * ((k : ℝ) - 1) * Real.log ((k : ℝ) - 2)
      ≤ ∑ c ∈ S, (R * ∑ z ∈ L, Real.negMulLog (p c (σ c) z)
        + ∑ d ∈ T with d ≠ σ c, ∑ z ∈ L, Real.negMulLog (p c d z))) :
    CoreIneq k R S T L σ t := by
  -- one cell
  have hcell : ∀ c ∈ S, ∀ d ∈ T, ∑ z ∈ L, p c d z * Real.log (t z)
      + ∑ z ∈ L, Real.negMulLog (p c d z) ≤ Real.log (oneW L t c d) := by
    intro c hc d hd
    have hZ : ∀ f : ℕ → ℝ, (∀ z ∈ L, (z = c ∨ z = d) → f z = 0) →
        ∑ z ∈ L, f z = ∑ z ∈ L with z ≠ c ∧ z ≠ d, f z := by
      intro f hf
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z hz => ?_
      split_ifs with h
      · rfl
      · exact hf z hz (by tauto)
    rw [hZ _ (fun z hz h => by rw [hsupp c d z hz h, zero_mul]),
      hZ _ (fun z hz h => by rw [hsupp c d z hz h, Real.negMulLog_zero])]
    unfold oneW
    refine gibbs_one (fun z hz => htpos z (mem_filter.1 hz).1) (fun z _ => hp0 c d z) ?_
    rw [← hZ _ (fun z hz h => hsupp c d z hz h)]
    exact hp1 c hc d hd
  -- adding up
  have hsum : ∑ c ∈ S, (R * ∑ z ∈ L, p c (σ c) z * Real.log (t z)
      + ∑ d ∈ T with d ≠ σ c, ∑ z ∈ L, p c d z * Real.log (t z))
      = (R + k - 1) * ∑ e ∈ L, Real.log (t e) := by
    have : ∀ c ∈ S, R * ∑ z ∈ L, p c (σ c) z * Real.log (t z)
        + ∑ d ∈ T with d ≠ σ c, ∑ z ∈ L, p c d z * Real.log (t z)
        = ∑ z ∈ L, (R * p c (σ c) z + ∑ d ∈ T with d ≠ σ c, p c d z) * Real.log (t z) := by
      intro c _
      rw [Finset.mul_sum, Finset.sum_comm (s := T.filter (fun d => d ≠ σ c))]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [add_mul, Finset.sum_mul]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [← Finset.sum_mul, hcol z hz]
  have hb : ∀ c ∈ S, R * (∑ z ∈ L, p c (σ c) z * Real.log (t z)
      + ∑ z ∈ L, Real.negMulLog (p c (σ c) z))
      + ∑ d ∈ T with d ≠ σ c, (∑ z ∈ L, p c d z * Real.log (t z)
        + ∑ z ∈ L, Real.negMulLog (p c d z))
      ≤ R * Real.log (oneW L t c (σ c)) + ∑ d ∈ T with d ≠ σ c, Real.log (oneW L t c d) := by
    intro c hc
    have h1 := mul_le_mul_of_nonneg_left (hcell c hc (σ c) (hσ c hc)) hR
    have h2 := Finset.sum_le_sum (s := T.filter (fun d => d ≠ σ c))
      fun d hd => hcell c hc d (mem_filter.1 hd).1
    linarith
  have hb' := Finset.sum_le_sum hb
  simp only [mul_add, Finset.sum_add_distrib] at hb' hsum hent
  unfold CoreIneq
  rw [Finset.mul_sum (s := S)]
  linarith

/-- From normalised weights to all positive weights (the proof of `ch1_extended`). -/
theorem si_of_core {k : ℕ} (hk : 4 ≤ k) {R : ℝ} (hR0 : 0 ≤ R)
    {S T L : Finset ℕ} (hS : S.card = k) (hT : T.card = k) (hL : L.card = k)
    (σ : ℕ → ℕ) (hσ : Set.BijOn σ (S : Set ℕ) (T : Set ℕ))
    (hcore : ∀ t : ℕ → ℝ, (∀ e, e ∉ L → t e = 0) → (∀ e ∈ L, 0 < t e) → ∑ e ∈ L, t e = 1 →
      CoreIneq k R S T L σ t)
    {ω : ℕ → ℝ} (hω : ∀ e ∈ L, 0 < ω e) :
    (k : ℝ) * (R * (1 / (k * (R + k - 1)))) * Real.log ((k : ℝ) - 1)
        + (k : ℝ) * ((k : ℝ) - 1) * (1 / (k * (R + k - 1))) * Real.log ((k : ℝ) - 2)
        + Real.log (gmean L ω)
      ≤ (R * (1 / (k * (R + k - 1)))) * ∑ c ∈ S, Real.log (oneW L ω c (σ c))
        + (1 / (k * (R + k - 1))) * ∑ c ∈ S, ∑ d ∈ T with d ≠ σ c, Real.log (oneW L ω c d) := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  set s := ∑ e ∈ L, ω e with hs
  have hne : L.Nonempty := by rw [← Finset.card_pos, hL]; omega
  have hspos : 0 < s := Finset.sum_pos hω hne
  set t : ℕ → ℝ := fun e => if e ∈ L then ω e / s else 0 with htdef
  have ht0 : ∀ e, e ∉ L → t e = 0 := fun e he => by simp [htdef, he]
  have htL : ∀ e ∈ L, t e = ω e / s := fun e he => by simp [htdef, he]
  have htpos : ∀ e ∈ L, 0 < t e := fun e he => by
    rw [htL e he]; exact div_pos (hω e he) hspos
  have hsum : ∑ e ∈ L, t e = 1 := by
    rw [Finset.sum_congr rfl htL, ← Finset.sum_div, div_self hspos.ne']
  have hW : ∀ c d, oneW L ω c d = s * oneW L t c d := by
    intro c d
    unfold oneW
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [htL e (mem_filter.1 he).1]
    field_simp
  have hWpos := oneW_pos (by omega) htpos
  have hlogW : ∀ c d, Real.log (oneW L ω c d) = Real.log s + Real.log (oneW L t c d) :=
    fun c d => by rw [hW, Real.log_mul hspos.ne' (hWpos c d).ne']
  have hG : Real.log (gmean L ω) = Real.log s + (k : ℝ)⁻¹ * ∑ e ∈ L, Real.log (t e) := by
    rw [log_gmean, hL]
    have h : ∀ e ∈ L, Real.log (ω e) = Real.log s + Real.log (t e) := fun e he => by
      rw [htL e he, Real.log_div (hω e he).ne' hspos.ne']; ring
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_const, hL, nsmul_eq_mul]
    field_simp
  have hX : ∑ c ∈ S, Real.log (oneW L ω c (σ c))
      = k * Real.log s + ∑ c ∈ S, Real.log (oneW L t c (σ c)) := by
    rw [Finset.sum_congr rfl (fun c _ => hlogW c (σ c)), Finset.sum_add_distrib,
      Finset.sum_const, hS, nsmul_eq_mul]
  have hrow : ∀ c ∈ S, ∑ d ∈ T with d ≠ σ c, Real.log (oneW L ω c d)
      = ((k : ℝ) - 1) * Real.log s + ∑ d ∈ T with d ≠ σ c, Real.log (oneW L t c d) := by
    intro c hc
    have hcard : (T.filter (fun d => d ≠ σ c)).card = k - 1 := by
      rw [Finset.filter_ne', card_erase_of_mem (hσ.mapsTo hc), hT]
    rw [Finset.sum_congr rfl (fun d _ => hlogW c d), Finset.sum_add_distrib, Finset.sum_const,
      hcard, nsmul_eq_mul, Nat.cast_sub (by omega)]
    simp
  have hY : ∑ c ∈ S, ∑ d ∈ T with d ≠ σ c, Real.log (oneW L ω c d)
      = k * (((k : ℝ) - 1) * Real.log s)
        + ∑ c ∈ S, ∑ d ∈ T with d ≠ σ c, Real.log (oneW L t c d) := by
    rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, Finset.sum_const, hS, nsmul_eq_mul]
  have hcore := hcore t ht0 htpos hsum
  rw [hX, hY, hG]
  set lam := 1 / ((k : ℝ) * (R + k - 1)) with hlam
  have hRk : 0 < R + k - 1 := by linarith
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  have e1 : lam * ((k : ℝ) * (R + k - 1)) = 1 := by rw [hlam]; field_simp
  have e2 : lam * (R + k - 1) = (k : ℝ)⁻¹ := by
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    rw [hlam]
    field_simp
  have h := mul_le_mul_of_nonneg_left hcore hlam0
  have e3 : lam * ((k : ℝ) * (R + k - 1)) * Real.log s = Real.log s := by rw [e1, one_mul]
  have e4 : lam * (R + k - 1) * ∑ e ∈ L, Real.log (t e)
      = (k : ℝ)⁻¹ * ∑ e ∈ L, Real.log (t e) := by rw [e2]
  linarith

/-- `ChainSI k 0 R` from the normalised inequality for every chain-type configuration. -/
theorem chainSI_of_core {k : ℕ} (hk : 4 ≤ k) {R : ℝ} (hR0 : 0 < R)
    (hcore : ∀ S T : Finset ℕ, S.card = k → T.card = k → ∀ σ : ℕ → ℕ,
      Set.BijOn σ (S : Set ℕ) (T : Set ℕ) → ChainType S T σ → ∀ L : Finset ℕ, L.card = k →
      ∀ t : ℕ → ℝ, (∀ e, e ∉ L → t e = 0) → (∀ e ∈ L, 0 < t e) → ∑ e ∈ L, t e = 1 →
        CoreIneq k R S T L σ t) :
    ChainSI k 0 R := by
  intro S T hS hT σ hσ hch L ω hL hω
  unfold SI
  rw [pD_zero, pA_zero, pathW_zero, Fin.prod_univ_one, lamA]
  exact si_of_core hk hR0.le hS hT (hL 0) σ hσ (hcore S T hS hT σ hσ hch (L 0) (hL 0)) (hω 0)

end Outerplanar.Wecc
