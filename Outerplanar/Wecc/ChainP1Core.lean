/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.ChainP1Pen
import Outerplanar.Wecc.ChainP1Dual

/-!
# Theorem CH₁ for small `k`: Lemma D from role weights

`core_of_flow`: for a chain-type configuration, positive role weights `ω`, a root `ρ₀`, via
classes and defect bounds `B` satisfying the explicit inequalities of the statement, the per-cell
table `p(c, d, z) = P(cls(c, d), role z)` (the Gibbs table of `ω` with its columns repaired by the
two-hop flow) is a dual certificate, so `CoreIneq` holds. The entropy is bounded below by the
dual value `∑_κ M_κ log W_κ − (R + k − 1) ∑_ρ N_ρ log ω_ρ` minus the flow penalty.

## Provenance

`ai_research_notes/k24free/FABLE_CHAINS.md`, §2.2 (Lemma D and its role-symmetric dual
certificates), refereed CORRECT in `ai_research_notes/k24free/REFEREE_CHAINS.md`.

Formalized by Claude.
-/

namespace Outerplanar.Wecc

open Finset Classical

theorem negMulLog_ge {x W w : ℝ} (hx : 0 ≤ x) (hW : 0 < W) (hw : 0 < w) :
    x * (Real.log W - Real.log w) + x - x ^ 2 * W / w ≤ Real.negMulLog x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  have hy : 0 < x * W / w := by positivity
  have h := Real.log_le_sub_one_of_pos hy
  rw [Real.log_div (by positivity) hw.ne', Real.log_mul hx.ne' hW.ne'] at h
  rw [Real.negMulLog]
  have : x * (Real.log x + Real.log W - Real.log w) ≤ x * (x * W / w - 1) :=
    mul_le_mul_of_nonneg_left h hx.le
  have e : x * (x * W / w - 1) = x ^ 2 * W / w - x := by ring
  nlinarith

theorem sum_mu_split {T : Finset ℕ} {σ : ℕ → ℕ} {R : ℝ} {c : ℕ} (hc : σ c ∈ T)
    (f : ℕ → ℝ) :
    ∑ d ∈ T, mu σ R c d * f d = R * f (σ c) + ∑ d ∈ T with d ≠ σ c, f d := by
  rw [← add_sum_erase _ _ hc, filter_ne']
  unfold mu
  simp only [↓reduceIte]
  congr 1
  refine sum_congr rfl fun d hd => ?_
  rw [ite_eq_right (Ne.symm (mem_erase.1 hd).1), one_mul]

section
variable {S T L : Finset ℕ} {σ : ℕ → ℕ}

local notation "rl" => role S T L σ

/-- The per-cell table. -/
noncomputable def pTab (S T L : Finset ℕ) (σ : ℕ → ℕ) (P : Cls → Role → ℝ) (c d z : ℕ) : ℝ :=
  if c ∈ S ∧ d ∈ T ∧ z ∈ L ∧ z ≠ c ∧ z ≠ d then P (cls S T L σ c d) (role S T L σ z) else 0

theorem sum_pTab (P : Cls → Role → ℝ) (g : ℝ → ℝ) (hg : g 0 = 0) {c d : ℕ} (hc : c ∈ S)
    (hd : d ∈ T) : ∑ z ∈ L, g (pTab S T L σ P c d z) =
      ∑ ρ ∈ RLc S T L σ, nn S T L σ (cls S T L σ c d) ρ * g (P (cls S T L σ c d) ρ) := by
  unfold nn
  rw [← row_role (S := S) (T := T) (L := L) (σ := σ) (g := fun ρ => g (P (cls S T L σ c d) ρ))
    c d, sum_filter]
  refine sum_congr rfl fun z hz => ?_
  unfold pTab
  by_cases h : z ≠ c ∧ z ≠ d
  · rw [ite_eq_left ⟨hc, hd, hz, h⟩, ite_eq_left h]
  · rw [ite_eq_right (fun h' => h h'.2.2.2), ite_eq_right h, hg]

theorem nn_cls_nonneg {c d : ℕ} {ρ : Role} (hρ : ρ ∈ RLc S T L σ) :
    0 ≤ nn S T L σ (cls S T L σ c d) ρ := by
  unfold nn; rw [← count_excl hρ c d]; positivity

end

section
variable (S T L : Finset ℕ) (σ : ℕ → ℕ)

/-- The penalty bound. -/
noncomputable def penB (ω : Role → ℝ) (R : ℝ) (ρ₀ : Role) (via : Role → Cls) (B : Role → ℝ) :
    ℝ :=
  ∑ ρ' ∈ (RLc S T L σ).erase ρ₀, (B ρ' ^ 2 * Wt S T L σ ω (via ρ') /
      (massF S T L σ R (via ρ') * nn S T L σ (via ρ') ρ' * ω ρ') +
    B ρ' * (∑ ρ'' ∈ (RLc S T L σ).erase ρ₀, if via ρ'' = via ρ' then B ρ'' else 0) *
      Wt S T L σ ω (via ρ') /
      (massF S T L σ R (via ρ') * nn S T L σ (via ρ') ρ₀ * ω ρ₀))

/-- The dual value of the role weights. -/
noncomputable def dualV (ω : Role → ℝ) (k : ℕ) (R : ℝ) : ℝ :=
  classSum S T L σ (fun κ => massF S T L σ R κ * Real.log (Wt S T L σ ω κ)) -
    (R + k - 1) * ∑ ρ ∈ RLc S T L σ, (nRole S T L σ ρ : ℝ) * Real.log (ω ρ)

end

section
variable {S T L : Finset ℕ} {σ : ℕ → ℕ}

local notation "rl" => role S T L σ

/-- The entropy lower bound of one class, as the dual value of the class. -/
theorem mass_lbf {ω : Role → ℝ} {k : ℕ} {R : ℝ} {ρ₀ : Role} {via : Role → Cls}
    (hω : ∀ ρ ∈ RLc S T L σ, 0 < ω ρ) (hρ₀ : ρ₀ ∈ RLc S T L σ) (hvia : ViaOK S T L σ R ρ₀ via)
    {κ : Cls} (hMW : massF S T L σ R κ ≠ 0 → Wt S T L σ ω κ ≠ 0) :
    massF S T L σ R κ * ∑ ρ ∈ RLc S T L σ, nn S T L σ κ ρ *
      (Ptab S T L σ ω k R ρ₀ via κ ρ * (Real.log (Wt S T L σ ω κ) - Real.log (ω ρ)) +
        Ptab S T L σ ω k R ρ₀ via κ ρ -
        Ptab S T L σ ω k R ρ₀ via κ ρ ^ 2 * Wt S T L σ ω κ / ω ρ) =
    massF S T L σ R κ * Real.log (Wt S T L σ ω κ) -
      ∑ ρ ∈ RLc S T L σ, Real.log (ω ρ) *
        (massF S T L σ R κ * (nn S T L σ κ ρ * Ptab S T L σ ω k R ρ₀ via κ ρ)) -
      massF S T L σ R κ * ∑ ρ ∈ RLc S T L σ, nn S T L σ κ ρ *
        flowT S T L σ ω k R ρ₀ via κ ρ ^ 2 * Wt S T L σ ω κ / ω ρ := by
  by_cases hM : massF S T L σ R κ = 0
  · simp [hM]
  have hW := hMW hM
  have hrow : ∑ ρ ∈ RLc S T L σ, nn S T L σ κ ρ * Ptab S T L σ ω k R ρ₀ via κ ρ = 1 := by
    unfold Ptab
    simp only [mul_add, sum_add_distrib]
    rw [rows_Pst ω hW, rows_flow hρ₀ hvia]; ring
  have hfl := rows_flow (ω := ω) (k := k) hρ₀ hvia κ
  have hterm : ∀ ρ ∈ RLc S T L σ, nn S T L σ κ ρ *
      (Ptab S T L σ ω k R ρ₀ via κ ρ * (Real.log (Wt S T L σ ω κ) - Real.log (ω ρ)) +
        Ptab S T L σ ω k R ρ₀ via κ ρ -
        Ptab S T L σ ω k R ρ₀ via κ ρ ^ 2 * Wt S T L σ ω κ / ω ρ) =
      Real.log (Wt S T L σ ω κ) * (nn S T L σ κ ρ * Ptab S T L σ ω k R ρ₀ via κ ρ) -
      Real.log (ω ρ) * (nn S T L σ κ ρ * Ptab S T L σ ω k R ρ₀ via κ ρ) -
      nn S T L σ κ ρ * flowT S T L σ ω k R ρ₀ via κ ρ -
      nn S T L σ κ ρ * flowT S T L σ ω k R ρ₀ via κ ρ ^ 2 * Wt S T L σ ω κ / ω ρ := by
    intro ρ hρ
    have hwρ := (hω ρ hρ).ne'
    unfold Ptab Pst
    field_simp
    ring
  rw [sum_congr rfl hterm, sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, hrow,
    hfl, mul_sub, mul_sub, mul_sub, mul_sum (a := massF S T L σ R κ)
      (f := fun ρ => Real.log (ω ρ) * (nn S T L σ κ ρ * Ptab S T L σ ω k R ρ₀ via κ ρ))]
  simp only [mul_zero, sub_zero, mul_one]
  congr 1
  congr 1
  refine sum_congr rfl fun ρ _ => ?_
  ring

/-- **Lemma D from role weights and a column repair.** -/
theorem core_of_flow {k : ℕ} (hk : 3 ≤ k) (hS : S.card = k) (hT : T.card = k) (hL : L.card = k)
    (hσ : Set.BijOn σ (S : Set ℕ) (T : Set ℕ)) (hch : ChainType S T σ) {R : ℝ} (hR : 0 ≤ R)
    (ω : Role → ℝ) (ρ₀ : Role) (via : Role → Cls) (B : Role → ℝ)
    (hω : ∀ ρ ∈ RLc S T L σ, 0 < ω ρ) (hρ₀ : ρ₀ ∈ RLc S T L σ)
    (hvia : ViaOK S T L σ R ρ₀ via)
    (hB : ∀ ρ ∈ (RLc S T L σ).erase ρ₀, |Dv S T L σ ω k R ρ| ≤ B ρ)
    (hpos1 : ∀ ρ' ∈ (RLc S T L σ).erase ρ₀, B ρ' ≤
      Pst S T L σ ω (via ρ') ρ' * (massF S T L σ R (via ρ') * nn S T L σ (via ρ') ρ'))
    (hpos0 : ∀ ρ' ∈ (RLc S T L σ).erase ρ₀,
      (∑ ρ'' ∈ (RLc S T L σ).erase ρ₀, if via ρ'' = via ρ' then B ρ'' else 0) ≤
      Pst S T L σ ω (via ρ') ρ₀ * (massF S T L σ R (via ρ') * nn S T L σ (via ρ') ρ₀))
    (hent : R * k * Real.log ((k : ℝ) - 1) + k * ((k : ℝ) - 1) * Real.log ((k : ℝ) - 2) ≤
      dualV S T L σ ω k R - penB S T L σ ω R ρ₀ via B)
    (t : ℕ → ℝ) (ht : ∀ e ∈ L, 0 < t e) : CoreIneq k R S T L σ t := by
  set P := Ptab S T L σ ω k R ρ₀ via with hPdef
  have hWcell : ∀ c d, 0 < Wt S T L σ ω (cls S T L σ c d) := Wt_cls_pos hω hL hk
  have hMW : ∀ κ, InFam S T L σ κ → massF S T L σ R κ ≠ 0 → Wt S T L σ ω κ ≠ 0 := by
    intro κ hκ hM
    obtain ⟨c, -, d, -, rfl⟩ := exists_cell_of_mass hσ hch hκ hM
    exact (hWcell c d).ne'
  have hPnn : ∀ c d, ∀ ρ ∈ RLc S T L σ, 0 ≤ P (cls S T L σ c d) ρ := fun c d ρ hρ =>
    Ptab_nonneg hvia hB hpos1 hpos0 (div_nonneg (hω ρ hρ).le (hWcell c d).le)
  have hrow : ∀ κ, Wt S T L σ ω κ ≠ 0 → ∑ ρ ∈ RLc S T L σ, nn S T L σ κ ρ * P κ ρ = 1 := by
    intro κ hW
    simp only [hPdef, Ptab, mul_add, sum_add_distrib]
    rw [rows_Pst ω hW, rows_flow hρ₀ hvia]; ring
  have hmu : ∀ c ∈ S, ∀ f : ℕ → ℝ, R * f (σ c) + ∑ d ∈ T with d ≠ σ c, f d =
      ∑ d ∈ T, mu σ R c d * f d := fun c hc f => (sum_mu_split (hσ.mapsTo hc) f).symm
  refine core_of_dual hR σ ht (pTab S T L σ P) ?_ ?_ ?_ (fun c hc => hσ.mapsTo hc) ?_ ?_
  · intro c d z
    unfold pTab
    split_ifs with h
    · exact hPnn c d _ (mem_RLc h.2.2.1)
    · exact le_rfl
  · intro c d z _ hcd
    unfold pTab
    rw [ite_eq_right]
    rintro ⟨-, -, -, h1, h2⟩
    rcases hcd with rfl | rfl
    · exact h1 rfl
    · exact h2 rfl
  · intro c hc d hd
    have := sum_pTab (L := L) (σ := σ) P id rfl hc hd
    simp only [id] at this
    rw [this]
    exact hrow _ (hWcell c d).ne'
  · intro z hz
    have hρ := mem_RLc (S := S) (T := T) (σ := σ) hz
    have hN : (0 : ℝ) < nRole S T L σ (rl z) := by
      unfold nRole
      exact_mod_cast card_pos.2 ⟨z, mem_filter.2 ⟨hz, (rfl : rl z = rl z)⟩⟩
    rw [sum_congr rfl (fun c hc => hmu c hc (fun d => pTab S T L σ P c d z))]
    have e : ∀ c ∈ S, ∑ d ∈ T, mu σ R c d * pTab S T L σ P c d z =
        ∑ d ∈ T, (if z ≠ c ∧ z ≠ d then mu σ R c d * P (cls S T L σ c d) (rl z) else 0) := by
      intro c hc
      refine sum_congr rfl fun d hd => ?_
      unfold pTab
      by_cases h : z ≠ c ∧ z ≠ d
      · rw [ite_eq_left ⟨hc, hd, hz, h⟩, ite_eq_left h]
      · rw [ite_eq_right (fun h' => h h'.2.2.2), ite_eq_right h, mul_zero]
    rw [sum_congr rfl e]
    have h1 := cells_sum_excl hσ hch R (fun κ => P κ (rl z)) hz
    have h2 := cols_P hσ hch hS hT hL ω R hMW hρ₀ hvia hρ
    have h3 : classSum S T L σ (fun κ => massF S T L σ R κ * (nn S T L σ κ (rl z) *
        Ptab S T L σ ω k R ρ₀ via κ (rl z))) =
        massF S T L σ R .oo * (((nRole S T L σ (rl z) : ℝ) - Cls.oo.mult (rl z)) * P .oo (rl z)) +
        ∑ r ∈ RLc S T L σ, (massF S T L σ R (.sing r) *
          (((nRole S T L σ (rl z) : ℝ) - (Cls.sing r).mult (rl z)) * P (.sing r) (rl z)) +
        ∑ r₂ ∈ RLc S T L σ, massF S T L σ R (.pair r r₂) *
          (((nRole S T L σ (rl z) : ℝ) - (Cls.pair r r₂).mult (rl z)) * P (.pair r r₂) (rl z)))
        := rfl
    rw [← h3, h2] at h1
    exact mul_left_cancel₀ hN.ne' (h1.trans (by ring))
  · -- the entropy
    refine hent.trans ?_
    rw [sum_congr rfl (fun c hc => hmu c hc (fun d => ∑ z ∈ L,
      Real.negMulLog (pTab S T L σ P c d z)))]
    have hH : ∀ c ∈ S, ∀ d ∈ T, ∑ z ∈ L, Real.negMulLog (pTab S T L σ P c d z) =
        ∑ ρ ∈ RLc S T L σ, nn S T L σ (cls S T L σ c d) ρ *
          Real.negMulLog (P (cls S T L σ c d) ρ) :=
      fun c hc d hd => sum_pTab P Real.negMulLog (by simp) hc hd
    set LBf : Cls → ℝ := fun κ => ∑ ρ ∈ RLc S T L σ, nn S T L σ κ ρ *
      (P κ ρ * (Real.log (Wt S T L σ ω κ) - Real.log (ω ρ)) + P κ ρ -
        P κ ρ ^ 2 * Wt S T L σ ω κ / ω ρ) with hLBf
    have hcell : ∀ c ∈ S, ∀ d ∈ T, LBf (cls S T L σ c d) ≤
        ∑ z ∈ L, Real.negMulLog (pTab S T L σ P c d z) := by
      intro c hc d hd
      rw [hH c hc d hd]
      refine sum_le_sum fun ρ hρ => mul_le_mul_of_nonneg_left ?_ (nn_cls_nonneg hρ)
      exact negMulLog_ge (hPnn c d ρ hρ) (hWcell c d) (hω ρ hρ)
    have hmu0 : ∀ c d, 0 ≤ mu σ R c d := fun c d => by unfold mu; split_ifs <;> linarith
    have hlow : ∑ c ∈ S, ∑ d ∈ T, mu σ R c d * LBf (cls S T L σ c d) ≤
        ∑ c ∈ S, ∑ d ∈ T, mu σ R c d * ∑ z ∈ L, Real.negMulLog (pTab S T L σ P c d z) :=
      sum_le_sum fun c hc => sum_le_sum fun d hd =>
        mul_le_mul_of_nonneg_left (hcell c hc d hd) (hmu0 c d)
    refine le_trans ?_ hlow
    rw [cells_sum hσ hch R LBf]
    have h4 : massF S T L σ R .oo * LBf .oo + ∑ r ∈ RLc S T L σ, (massF S T L σ R (.sing r) *
        LBf (.sing r) + ∑ r₂ ∈ RLc S T L σ, massF S T L σ R (.pair r r₂) * LBf (.pair r r₂)) =
        classSum S T L σ (fun κ => massF S T L σ R κ * LBf κ) := rfl
    rw [h4, classSum_congr (fun κ hκ => mass_lbf hω hρ₀ hvia (hMW κ hκ)), classSum_sub,
      classSum_sub, classSum_sum]
    have h5 : ∑ ρ ∈ RLc S T L σ, classSum S T L σ (fun κ => Real.log (ω ρ) *
        (massF S T L σ R κ * (nn S T L σ κ ρ * Ptab S T L σ ω k R ρ₀ via κ ρ))) =
        (R + k - 1) * ∑ ρ ∈ RLc S T L σ, (nRole S T L σ ρ : ℝ) * Real.log (ω ρ) := by
      rw [mul_sum]
      refine sum_congr rfl fun ρ hρ => ?_
      rw [classSum_mul, cols_P hσ hch hS hT hL ω R hMW hρ₀ hvia hρ]; ring
    rw [h5]
    have h6 := penalty_le hρ₀ hvia hB hω (fun ρ' hρ' => by
      obtain ⟨hF, hM, -, -⟩ := hvia ρ' hρ'
      obtain ⟨c, -, d, -, hcd⟩ := exists_cell_of_mass hσ hch hF hM.ne'
      rw [← hcd]; exact (hWcell c d).le)
    unfold dualV penB
    linarith

end

end Outerplanar.Wecc
