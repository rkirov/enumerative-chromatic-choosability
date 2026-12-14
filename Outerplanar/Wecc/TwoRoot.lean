/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Defs

/-!
# The two-root gluing criterion

Let `n` pieces be glued at two non-adjacent hubs `x` and `y`, with hub lists `S` and `T`. Piece
`i` contributes a profile `W i c d` on the hub colours (the weighted number of its colourings
with `x ↦ c`, `y ↦ d`), and constants `D i` (on the diagonal) and `A i` (off it), so that the
constant-list count of the glued graph is `k ∏ D + k (k - 1) ∏ A`. Put `R = ∏ D / ∏ A`.

**Criterion** (`criterion`). If for one bijection `τ : S → T` every piece satisfies the strip
inequality `SI_τ(R)` (see `Outerplanar/Wecc/StripOne.lean`) with an interior factor `γ i`, then

  `Σ_{c ∈ S, d ∈ T} ωx c ωy d ∏_i W i c d ≥ (k ∏ D + k (k - 1) ∏ A) gmean ωx gmean ωy ∏ γ`.

The proof is one weighted AM–GM (Gibbs' inequality) with the law `λ` that is `λ_D` on the pairs
`(c, τ c)` and `λ_A` elsewhere, whose row and column sums are all `1 / k`; its entropy plus the
constants is exactly `log (k ∏ D + k (k - 1) ∏ A)`.

## Provenance

`ai_research_notes/k24free/FABLE_TWO_ROOT_IDEAS.md`, §3 (Theorem 3), refereed in
`ai_research_notes/k24free/REFEREE_TWO_ROOT.md` (2026-11 AI research collaboration on this
repository).

Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc

open Finset

/-- The weight `λ_A` of an off pair. -/
noncomputable def lamA (k : ℕ) (R : ℝ) : ℝ := 1 / (k * (R + k - 1))

/-- The strip inequality `SI_τ(R)` for a piece with profile `W`, constants `D`, `A` and interior
factor `γ`. -/
def SI (k : ℕ) (R : ℝ) (S T : Finset ℕ) (τ : ℕ → ℕ) (W : ℕ → ℕ → ℝ) (D A γ : ℝ) : Prop :=
  (k : ℝ) * (R * lamA k R) * Real.log D + (k : ℝ) * ((k : ℝ) - 1) * lamA k R * Real.log A
      + Real.log γ
    ≤ (R * lamA k R) * ∑ c ∈ S, Real.log (W c (τ c))
      + lamA k R * ∑ c ∈ S, ∑ d ∈ T with d ≠ τ c, Real.log (W c d)

theorem sum_ite_tau {T : Finset ℕ} {e : ℕ} (he : e ∈ T) (a b : ℝ) (f : ℕ → ℝ) :
    ∑ d ∈ T, (if d = e then a else b) * f d = a * f e + b * ∑ d ∈ T with d ≠ e, f d := by
  rw [← Finset.add_sum_erase T _ he, ite_eq_left rfl, Finset.filter_ne', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [ite_eq_right (Finset.ne_of_mem_erase hd)]

/-- **The two-root criterion.** -/
theorem criterion {k n : ℕ} (hk : 1 ≤ k) {S T : Finset ℕ} (hS : S.card = k) (hT : T.card = k)
    (τ : ℕ → ℕ) (hτ : Set.BijOn τ S T)
    (W : Fin n → ℕ → ℕ → ℝ) (hW : ∀ i, ∀ c ∈ S, ∀ d ∈ T, 0 < W i c d)
    (D A γ : Fin n → ℝ) (hD : ∀ i, 0 < D i) (hA : ∀ i, 0 < A i) (hγ : ∀ i, 0 < γ i)
    (hSI : ∀ i, SI k ((∏ j, D j) / ∏ j, A j) S T τ (W i) (D i) (A i) (γ i))
    (ωx ωy : ℕ → ℝ) (hωx : ∀ c ∈ S, 0 < ωx c) (hωy : ∀ d ∈ T, 0 < ωy d) :
    ((k : ℝ) * ∏ i, D i + (k : ℝ) * ((k : ℝ) - 1) * ∏ i, A i) * gmean S ωx * gmean T ωy
        * ∏ i, γ i
      ≤ ∑ c ∈ S, ∑ d ∈ T, ωx c * ωy d * ∏ i, W i c d := by
  set DD := ∏ i, D i with hDD
  set AA := ∏ i, A i with hAA
  set R := DD / AA with hR
  set P := (k : ℝ) * DD + (k : ℝ) * ((k : ℝ) - 1) * AA with hP
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hDDpos : 0 < DD := Finset.prod_pos fun i _ => hD i
  have hAApos : 0 < AA := Finset.prod_pos fun i _ => hA i
  have hPpos : 0 < P := by
    rw [hP]; have := mul_nonneg (mul_nonneg hkpos.le hk1) hAApos.le; nlinarith
  set lA := lamA k R with hlA
  set lD := R * lA with hlD
  have hRk : 0 < R + k - 1 := by
    have : 0 < R := div_pos hDDpos hAApos
    linarith
  have hden : (k : ℝ) * (R + k - 1) = P / AA := by
    rw [hR, hP]
    field_simp
    ring
  have hlA' : lA = AA / P := by
    rw [hlA, lamA, hden, one_div_div]
  have hlD' : lD = DD / P := by
    rw [hlD, hlA', hR]
    field_simp
  have hlApos : 0 < lA := by rw [hlA']; positivity
  have hlDpos : 0 < lD := by rw [hlD']; positivity
  have hsum1 : (k : ℝ) * lD + (k : ℝ) * ((k : ℝ) - 1) * lA = 1 := by
    rw [hlA', hlD']
    have : (k : ℝ) * (DD / P) + k * (k - 1) * (AA / P) = P / P := by rw [hP]; ring
    rw [this, div_self hPpos.ne']
  -- the law on pairs
  set p : ℕ × ℕ → ℝ := fun q => if q.2 = τ q.1 then lD else lA with hp
  have hτT : ∀ c ∈ S, τ c ∈ T := fun c hc => hτ.mapsTo hc
  have hcardne : ∀ c ∈ S, ((T.filter fun d => d ≠ τ c).card : ℝ) = (k : ℝ) - 1 := by
    intro c hc
    rw [Finset.filter_ne', Finset.card_erase_of_mem (hτT c hc), hT]
    rw [Nat.cast_sub hk, Nat.cast_one]
  have hrow : ∀ c ∈ S, ∑ d ∈ T, p (c, d) = 1 / k := by
    intro c hc
    have := sum_ite_tau (hτT c hc) lD lA (fun _ => 1)
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at this
    simp only [hp]
    rw [this, hcardne c hc]
    field_simp
    linarith [hsum1]
  have hcol : ∀ d ∈ T, ∑ c ∈ S, p (c, d) = 1 / k := by
    intro d hd
    obtain ⟨c₀, hc₀, hτc₀⟩ := hτ.surjOn hd
    have hfilt : S.filter (fun c => d = τ c) = {c₀} := by
      ext c
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hc, hdc⟩
        exact hτ.injOn hc hc₀ (hdc.symm.trans hτc₀.symm)
      · rintro rfl
        exact ⟨hc₀, hτc₀.symm⟩
    have hcard : ((S.filter fun c => ¬ d = τ c).card : ℝ) = (k : ℝ) - 1 := by
      have h1 := Finset.card_filter_add_card_filter_not (s := S) (fun c => d = τ c)
      rw [hfilt, card_singleton, hS] at h1
      have : (S.filter fun c => ¬ d = τ c).card = k - 1 := by omega
      rw [this, Nat.cast_sub hk, Nat.cast_one]
    simp only [hp]
    rw [Finset.sum_ite, hfilt, sum_singleton, Finset.sum_const, nsmul_eq_mul, hcard]
    field_simp
    linarith [hsum1]
  have hp0 : ∀ q ∈ S ×ˢ T, 0 ≤ p q := fun q _ => by
    simp only [hp]; split_ifs <;> positivity
  have hpsum : ∑ q ∈ S ×ˢ T, p q = 1 := by
    rw [Finset.sum_product, Finset.sum_congr rfl hrow, Finset.sum_const, hS, nsmul_eq_mul]
    field_simp
  -- the terms
  set t : ℕ × ℕ → ℝ := fun q => ωx q.1 * ωy q.2 * ∏ i, W i q.1 q.2 with ht
  have htpos : ∀ q ∈ S ×ˢ T, 0 < t q := by
    intro q hq
    obtain ⟨h1, h2⟩ := mem_product.mp hq
    exact mul_pos (mul_pos (hωx _ h1) (hωy _ h2)) (Finset.prod_pos fun i _ => hW i _ h1 _ h2)
  have hg := gibbs (S ×ˢ T) p t hp0 hpsum (fun q hq _ => htpos q hq) (fun q hq => (htpos q hq).le)
  rw [← Finset.sum_product' (f := fun c d => ωx c * ωy d * ∏ i, W i c d)] at *
  -- expand the left side of Gibbs
  have hpos_p : ∀ q ∈ S ×ˢ T, 0 < p q := fun q _ => by
    simp only [hp]; split_ifs <;> assumption
  have hlogt : ∀ q ∈ S ×ˢ T, Real.log (t q / p q) = Real.log (ωx q.1) + Real.log (ωy q.2)
      + ∑ i, Real.log (W i q.1 q.2) - Real.log (p q) := by
    intro q hq
    obtain ⟨h1, h2⟩ := mem_product.mp hq
    rw [Real.log_div (htpos q hq).ne' (hpos_p q hq).ne', ht]
    simp only
    rw [Real.log_mul (mul_pos (hωx _ h1) (hωy _ h2)).ne'
      (Finset.prod_pos fun i _ => hW i _ h1 _ h2).ne', Real.log_mul (hωx _ h1).ne' (hωy _ h2).ne',
      Real.log_prod (fun i _ => (hW i _ h1 _ h2).ne')]
  rw [Finset.sum_congr rfl fun q hq => by rw [hlogt q hq]] at hg
  -- four pieces
  have e1 : ∑ q ∈ S ×ˢ T, p q * Real.log (ωx q.1) = Real.log (gmean S ωx) := by
    rw [Finset.sum_product, log_gmean, hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    simp only
    rw [← Finset.sum_mul, hrow c hc]
    ring
  have e2 : ∑ q ∈ S ×ˢ T, p q * Real.log (ωy q.2) = Real.log (gmean T ωy) := by
    rw [Finset.sum_product_right, log_gmean, hT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only
    rw [← Finset.sum_mul, hcol d hd]
    ring
  have e3 : ∀ i, ∑ q ∈ S ×ˢ T, p q * Real.log (W i q.1 q.2) =
      lD * ∑ c ∈ S, Real.log (W i c (τ c))
        + lA * ∑ c ∈ S, ∑ d ∈ T with d ≠ τ c, Real.log (W i c d) := by
    intro i
    rw [Finset.sum_product, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c hc => ?_
    exact sum_ite_tau (hτT c hc) lD lA (fun d => Real.log (W i c d))
  have e4 : ∑ q ∈ S ×ˢ T, p q * Real.log (p q) =
      (k : ℝ) * lD * Real.log lD + (k : ℝ) * ((k : ℝ) - 1) * lA * Real.log lA := by
    rw [Finset.sum_product]
    have : ∀ c ∈ S, ∑ d ∈ T, p (c, d) * Real.log (p (c, d))
        = lD * Real.log lD + ((k : ℝ) - 1) * (lA * Real.log lA) := by
      intro c hc
      have h' : ∑ d ∈ T, p (c, d) * Real.log (p (c, d))
          = ∑ d ∈ T, (if d = τ c then lD * Real.log lD else lA * Real.log lA) * 1 := by
        refine Finset.sum_congr rfl fun d _ => ?_
        simp only [hp]
        split_ifs <;> ring
      rw [h', sum_ite_tau (hτT c hc), mul_one, Finset.sum_const, nsmul_eq_mul, hcardne c hc]
      ring
    rw [Finset.sum_congr rfl this, Finset.sum_const, hS, nsmul_eq_mul]
    ring
  have hsplit : ∑ q ∈ S ×ˢ T, p q * (Real.log (ωx q.1) + Real.log (ωy q.2)
      + ∑ i, Real.log (W i q.1 q.2) - Real.log (p q))
      = Real.log (gmean S ωx) + Real.log (gmean T ωy)
        + ∑ i, (lD * ∑ c ∈ S, Real.log (W i c (τ c))
          + lA * ∑ c ∈ S, ∑ d ∈ T with d ≠ τ c, Real.log (W i c d))
        - ((k : ℝ) * lD * Real.log lD + (k : ℝ) * ((k : ℝ) - 1) * lA * Real.log lA) := by
    rw [← e1, ← e2, ← e4, ← Finset.sum_congr rfl fun i _ => e3 i, Finset.sum_comm]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [mul_add, mul_sub, Finset.mul_sum]
  rw [hsplit] at hg
  -- the strip inequalities
  have hSIsum : (k : ℝ) * lD * Real.log DD + (k : ℝ) * ((k : ℝ) - 1) * lA * Real.log AA
      + ∑ i, Real.log (γ i) ≤ ∑ i, (lD * ∑ c ∈ S, Real.log (W i c (τ c))
          + lA * ∑ c ∈ S, ∑ d ∈ T with d ≠ τ c, Real.log (W i c d)) := by
    have h := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin n))) => hSI i
    have eL : ∑ i, ((k : ℝ) * lD * Real.log (D i) + (k : ℝ) * ((k : ℝ) - 1) * lA * Real.log (A i)
        + Real.log (γ i)) = (k : ℝ) * lD * Real.log DD
          + (k : ℝ) * ((k : ℝ) - 1) * lA * Real.log AA + ∑ i, Real.log (γ i) := by
      rw [hDD, hAA, Real.log_prod (fun i _ => (hD i).ne'), Real.log_prod (fun i _ => (hA i).ne'),
        Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    linarith
  -- the entropy identity
  have hent : Real.log P = (k : ℝ) * lD * Real.log DD + (k : ℝ) * ((k : ℝ) - 1) * lA * Real.log AA
      - ((k : ℝ) * lD * Real.log lD + (k : ℝ) * ((k : ℝ) - 1) * lA * Real.log lA) := by
    have h1 : Real.log DD - Real.log lD = Real.log P := by
      rw [← Real.log_div hDDpos.ne' hlDpos.ne', hlD']
      congr 1
      field_simp
    have h2 : Real.log AA - Real.log lA = Real.log P := by
      rw [← Real.log_div hAApos.ne' hlApos.ne', hlA']
      congr 1
      field_simp
    have : (k : ℝ) * lD * Real.log DD + (k : ℝ) * ((k : ℝ) - 1) * lA * Real.log AA
        - ((k : ℝ) * lD * Real.log lD + (k : ℝ) * ((k : ℝ) - 1) * lA * Real.log lA)
        = ((k : ℝ) * lD + (k : ℝ) * ((k : ℝ) - 1) * lA) * Real.log P := by
      have e : (k : ℝ) * lD * Real.log DD + (k : ℝ) * ((k : ℝ) - 1) * lA * Real.log AA
          - ((k : ℝ) * lD * Real.log lD + (k : ℝ) * ((k : ℝ) - 1) * lA * Real.log lA)
          = (k : ℝ) * lD * (Real.log DD - Real.log lD)
            + (k : ℝ) * ((k : ℝ) - 1) * lA * (Real.log AA - Real.log lA) := by ring
      rw [e, h1, h2]; ring
    rw [this, hsum1, one_mul]
  -- conclude
  have hZpos : 0 < ∑ q ∈ S ×ˢ T, t q := Finset.sum_pos htpos
    (Finset.Nonempty.product (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega)))
  have hLpos : 0 < P * gmean S ωx * gmean T ωy * ∏ i, γ i :=
    mul_pos (mul_pos (mul_pos hPpos (gmean_pos _ _)) (gmean_pos _ _))
      (Finset.prod_pos fun i _ => hγ i)
  rw [← Real.log_le_log_iff hLpos hZpos, Real.log_mul (mul_pos (mul_pos hPpos (gmean_pos _ _))
    (gmean_pos _ _)).ne' (Finset.prod_pos fun i _ => hγ i).ne',
    Real.log_mul (mul_pos hPpos (gmean_pos _ _)).ne' (gmean_pos _ _).ne',
    Real.log_mul hPpos.ne' (gmean_pos _ _).ne', Real.log_prod (fun i _ => (hγ i).ne'), hent]
  linarith

end Outerplanar.Wecc
