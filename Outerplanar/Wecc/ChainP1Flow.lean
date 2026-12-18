/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.ChainP1Column

/-!
# Theorem CH₁ for small `k`: the role-symmetric table and its column repair

Given positive role weights `ω`, the *Gibbs table* `P*(κ, ρ) = ω_ρ / W_κ`
(`W_κ = ∑_ρ (N_ρ − mult_κ ρ) ω_ρ`) has exact rows. Its column defects `D_ρ` sum to zero and are
repaired by a *two-hop flow*: the defect of `ρ ≠ ρ₀` is moved to the root `ρ₀` inside one class
`via ρ` (`flowT`). The repaired table `P = P* + Δ` has exact rows and columns
(`rows_P`, `cols_P`).

## Provenance

`ai_research_notes/k24free/FABLE_CHAINS.md`, §2.2 (Lemma D, the role-symmetric dual
certificates), refereed CORRECT in `ai_research_notes/k24free/REFEREE_CHAINS.md`. The flow
repair of the columns is a device of this formalization.

Formalized by Claude.
-/

namespace Outerplanar.Wecc

open Finset Classical

section
variable (S T L : Finset ℕ) (σ : ℕ → ℕ)

/-- The sum over the classes. -/
noncomputable def classSum (f : Cls → ℝ) : ℝ :=
  f .oo + ∑ r ∈ RLc S T L σ, (f (.sing r) + ∑ r₂ ∈ RLc S T L σ, f (.pair r r₂))

/-- The classes of the family. -/
def InFam (v : Cls) : Prop :=
  v = .oo ∨ (∃ r ∈ RLc S T L σ, v = .sing r) ∨
    (∃ r₁ ∈ RLc S T L σ, ∃ r₂ ∈ RLc S T L σ, v = .pair r₁ r₂)

/-- Free colours of a role in a class. -/
noncomputable def nn (κ : Cls) (ρ : Role) : ℝ := (nRole S T L σ ρ : ℝ) - κ.mult ρ

variable (ω : Role → ℝ)

/-- The class weight. -/
noncomputable def Wt (κ : Cls) : ℝ := ∑ ρ ∈ RLc S T L σ, nn S T L σ κ ρ * ω ρ

/-- The Gibbs table. -/
noncomputable def Pst (κ : Cls) (ρ : Role) : ℝ := ω ρ / Wt S T L σ ω κ

variable (k : ℕ) (R : ℝ)

/-- The scaled column defect `N_ρ (R + k − 1) − ∑_κ M_κ n_κ(ρ) P*(κ, ρ)`. -/
noncomputable def Dv (ρ : Role) : ℝ :=
  (nRole S T L σ ρ : ℝ) * (R + k - 1) -
    classSum S T L σ (fun κ => massF S T L σ R κ * (nn S T L σ κ ρ * Pst S T L σ ω κ ρ))

variable (ρ₀ : Role) (via : Role → Cls)

/-- The two-hop flow. -/
noncomputable def flowT (κ : Cls) (ρ : Role) : ℝ :=
  ∑ ρ' ∈ (RLc S T L σ).erase ρ₀, (if via ρ' = κ then
    (if ρ = ρ' then Dv S T L σ ω k R ρ' / (massF S T L σ R κ * nn S T L σ κ ρ') else 0) -
    (if ρ = ρ₀ then Dv S T L σ ω k R ρ' / (massF S T L σ R κ * nn S T L σ κ ρ₀) else 0)
    else 0)

/-- The repaired table. -/
noncomputable def Ptab (κ : Cls) (ρ : Role) : ℝ :=
  Pst S T L σ ω κ ρ + flowT S T L σ ω k R ρ₀ via κ ρ

end

section
variable {S T L : Finset ℕ} {σ : ℕ → ℕ}

theorem classSum_add (f g : Cls → ℝ) :
    classSum S T L σ (fun κ => f κ + g κ) = classSum S T L σ f + classSum S T L σ g := by
  simp only [classSum, sum_add_distrib]; ring

theorem classSum_mul (a : ℝ) (f : Cls → ℝ) :
    classSum S T L σ (fun κ => a * f κ) = a * classSum S T L σ f := by
  simp only [classSum, mul_add, mul_sum]

theorem classSum_sub (f g : Cls → ℝ) :
    classSum S T L σ (fun κ => f κ - g κ) = classSum S T L σ f - classSum S T L σ g := by
  have h := classSum_add (S := S) (T := T) (L := L) (σ := σ) f (fun κ => (-1) * g κ)
  rw [classSum_mul] at h
  simp only [← sub_eq_add_neg, neg_one_mul] at h
  rw [h]

theorem classSum_zero : classSum S T L σ (fun _ => 0) = 0 := by simp [classSum]

theorem classSum_sum {ι : Type*} (s : Finset ι) (f : ι → Cls → ℝ) :
    classSum S T L σ (fun κ => ∑ i ∈ s, f i κ) = ∑ i ∈ s, classSum S T L σ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact classSum_zero
  | insert a s ha ih =>
    simp only [sum_insert ha]
    rw [classSum_add, ih]

theorem classSum_congr {f g : Cls → ℝ} (h : ∀ κ, InFam S T L σ κ → f κ = g κ) :
    classSum S T L σ f = classSum S T L σ g := by
  unfold classSum
  rw [h .oo (Or.inl rfl)]
  congr 1
  refine sum_congr rfl fun r hr => ?_
  rw [h (.sing r) (Or.inr (Or.inl ⟨r, hr, rfl⟩))]
  congr 1
  exact sum_congr rfl fun r₂ hr₂ => h _ (Or.inr (Or.inr ⟨r, hr, r₂, hr₂, rfl⟩))

theorem classSum_le {f g : Cls → ℝ} (h : ∀ κ, InFam S T L σ κ → f κ ≤ g κ) :
    classSum S T L σ f ≤ classSum S T L σ g := by
  unfold classSum
  refine add_le_add (h .oo (Or.inl rfl)) (sum_le_sum fun r hr => ?_)
  refine add_le_add (h (.sing r) (Or.inr (Or.inl ⟨r, hr, rfl⟩))) (sum_le_sum fun r₂ hr₂ => ?_)
  exact h _ (Or.inr (Or.inr ⟨r, hr, r₂, hr₂, rfl⟩))

/-- Picking one class of the family. -/
theorem classSum_ite {v : Cls} (hv : InFam S T L σ v) (f : Cls → ℝ) :
    classSum S T L σ (fun κ => if v = κ then f κ else 0) = f v := by
  unfold classSum
  rcases hv with rfl | ⟨r₀, hr₀, rfl⟩ | ⟨r₁, hr₁, r₂, hr₂, rfl⟩
  · simp
  · simp only [reduceCtorEq, ↓reduceIte, Cls.sing.injEq, sum_const_zero, add_zero, zero_add]
    rw [sum_ite_eq, ite_eq_left hr₀]
  · simp only [reduceCtorEq, ↓reduceIte, Cls.pair.injEq, zero_add]
    rw [sum_eq_single r₁]
    · simp only [true_and]; rw [sum_ite_eq, ite_eq_left hr₂]
    · intro r _ hr; simp [Ne.symm hr]
    · intro h; exact absurd hr₁ h

theorem sum_RLc_nRole {k : ℕ} (hL : L.card = k) : ∑ ρ ∈ RLc S T L σ, (nRole S T L σ ρ : ℝ) = k := by
  have := sum_L_role (S := S) (T := T) (L := L) (σ := σ) (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one, hL] at this
  rw [← this]

/-! ### Masses, weights and rows -/

/-- The total mass. -/
theorem classSum_mass (hσ : Set.BijOn σ (S : Set ℕ) (T : Set ℕ)) (hch : ChainType S T σ)
    {k : ℕ} (hT : T.card = k) (hS : S.card = k) (R : ℝ) :
    classSum S T L σ (fun κ => massF S T L σ R κ) = k * (R + k - 1) := by
  have h := cells_sum (L := L) hσ hch R (fun _ => 1)
  simp only [mul_one] at h
  unfold classSum; rw [← h]
  rw [sum_congr rfl (fun c hc => by
    have := row_mu (L := L) hσ R (fun _ => 1) hc
    simp only [mul_one, sum_const, nsmul_eq_mul, hT] at this
    exact this), sum_const, hS, nsmul_eq_mul]
  ring

/-- A class of positive mass has a cell. -/
theorem exists_cell_of_mass (hσ : Set.BijOn σ (S : Set ℕ) (T : Set ℕ)) (hch : ChainType S T σ)
    {R : ℝ} {κ : Cls} (hκ : InFam S T L σ κ) (hM : massF S T L σ R κ ≠ 0) :
    ∃ c ∈ S, ∃ d ∈ T, cls S T L σ c d = κ := by
  by_contra hno
  push Not at hno
  have h := cells_sum (L := L) hσ hch R (fun κ' => if κ = κ' then 1 else 0)
  have h0 : ∑ c ∈ S, ∑ d ∈ T, (if κ = cls S T L σ c d then mu σ R c d else 0) = 0 :=
    sum_eq_zero fun c hc => sum_eq_zero fun d hd => by rw [ite_eq_right (Ne.symm (hno c hc d hd))]
  have h1 := classSum_ite (S := S) (T := T) (L := L) (σ := σ) hκ (fun κ' => massF S T L σ R κ')
  simp only [mul_ite, mul_one, mul_zero] at h
  unfold classSum at h1
  beta_reduce at h1
  rw [h0, h1] at h
  exact hM h.symm

/-- The weight of the class of a cell is the weight of its free colours. -/
theorem Wt_cls (ω : Role → ℝ) (c d : ℕ) :
    Wt S T L σ ω (cls S T L σ c d) =
      ∑ z ∈ L.filter (fun z => z ≠ c ∧ z ≠ d), ω (role S T L σ z) := by
  rw [row_role]; rfl

theorem Wt_cls_pos {ω : Role → ℝ} (hω : ∀ ρ ∈ RLc S T L σ, 0 < ω ρ) {k : ℕ} (hL : L.card = k)
    (hk : 3 ≤ k) (c d : ℕ) : 0 < Wt S T L σ ω (cls S T L σ c d) := by
  rw [Wt_cls]
  refine sum_pos (fun z hz => hω _ (mem_RLc (mem_filter.1 hz).1)) ?_
  have : (L.erase c).erase d ⊆ L.filter (fun z => z ≠ c ∧ z ≠ d) := by
    intro z hz; simp only [mem_erase] at hz; simp [hz.1, hz.2.1, hz.2.2]
  refine Nonempty.mono this ?_
  rw [← card_pos]
  have h1 := pred_card_le_card_erase (s := L) (a := c)
  have h2 := pred_card_le_card_erase (s := L.erase c) (a := d)
  omega

/-- Rows of the Gibbs table. -/
theorem rows_Pst (ω : Role → ℝ) {κ : Cls} (hW : Wt S T L σ ω κ ≠ 0) :
    ∑ ρ ∈ RLc S T L σ, nn S T L σ κ ρ * Pst S T L σ ω κ ρ = 1 := by
  unfold Pst
  simp only [mul_div_assoc', ← sum_div]
  exact div_self hW

end

section
variable (S T L : Finset ℕ) (σ : ℕ → ℕ)

/-- The via classes are admissible. -/
def ViaOK (R : ℝ) (ρ₀ : Role) (via : Role → Cls) : Prop :=
  ∀ ρ' ∈ (RLc S T L σ).erase ρ₀, InFam S T L σ (via ρ') ∧ 0 < massF S T L σ R (via ρ') ∧
    0 < nn S T L σ (via ρ') ρ' ∧ 0 < nn S T L σ (via ρ') ρ₀

end

section
variable {S T L : Finset ℕ} {σ : ℕ → ℕ}

/-- The flow does not change the rows. -/
theorem rows_flow {ω : Role → ℝ} {k : ℕ} {R : ℝ} {ρ₀ : Role} {via : Role → Cls}
    (hρ₀ : ρ₀ ∈ RLc S T L σ) (hvia : ViaOK S T L σ R ρ₀ via) (κ : Cls) :
    ∑ ρ ∈ RLc S T L σ, nn S T L σ κ ρ * flowT S T L σ ω k R ρ₀ via κ ρ = 0 := by
  unfold flowT
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun ρ' hρ' => ?_
  by_cases hv : via ρ' = κ
  · obtain ⟨-, hM, h1, h2⟩ := hvia ρ' hρ'
    rw [hv] at hM h1 h2
    simp only [hv, ↓reduceIte, mul_sub, sum_sub_distrib, mul_ite, mul_zero]
    rw [sum_ite_eq', sum_ite_eq', ite_eq_left (mem_of_mem_erase hρ'), ite_eq_left hρ₀]
    field_simp
    ring
  · simp [hv]

/-- The column defects sum to zero. -/
theorem sum_Dv (hσ : Set.BijOn σ (S : Set ℕ) (T : Set ℕ)) (hch : ChainType S T σ) {k : ℕ}
    (hS : S.card = k) (hT : T.card = k) (hL : L.card = k) (ω : Role → ℝ) (R : ℝ)
    (hMW : ∀ κ, InFam S T L σ κ → massF S T L σ R κ ≠ 0 → Wt S T L σ ω κ ≠ 0) :
    ∑ ρ ∈ RLc S T L σ, Dv S T L σ ω k R ρ = 0 := by
  unfold Dv
  rw [sum_sub_distrib, ← sum_mul, sum_RLc_nRole hL, ← classSum_sum]
  have : classSum S T L σ (fun κ => ∑ ρ ∈ RLc S T L σ,
      massF S T L σ R κ * (nn S T L σ κ ρ * Pst S T L σ ω κ ρ)) =
      classSum S T L σ (fun κ => massF S T L σ R κ) := by
    refine classSum_congr fun κ hκ => ?_
    rw [← mul_sum]
    by_cases hM : massF S T L σ R κ = 0
    · rw [hM, zero_mul]
    · rw [rows_Pst ω (hMW κ hκ hM), mul_one]
  rw [this, classSum_mass hσ hch hT hS]
  ring

/-- **Columns of the repaired table.** -/
theorem cols_P (hσ : Set.BijOn σ (S : Set ℕ) (T : Set ℕ)) (hch : ChainType S T σ) {k : ℕ}
    (hS : S.card = k) (hT : T.card = k) (hL : L.card = k) (ω : Role → ℝ) (R : ℝ)
    (hMW : ∀ κ, InFam S T L σ κ → massF S T L σ R κ ≠ 0 → Wt S T L σ ω κ ≠ 0)
    {ρ₀ : Role} {via : Role → Cls} (hρ₀ : ρ₀ ∈ RLc S T L σ) (hvia : ViaOK S T L σ R ρ₀ via)
    {ρ : Role} (hρ : ρ ∈ RLc S T L σ) :
    classSum S T L σ (fun κ => massF S T L σ R κ *
      (nn S T L σ κ ρ * Ptab S T L σ ω k R ρ₀ via κ ρ)) = (nRole S T L σ ρ : ℝ) * (R + k - 1) := by
  unfold Ptab
  simp only [mul_add, classSum_add]
  have hfl : classSum S T L σ (fun κ => massF S T L σ R κ * (nn S T L σ κ ρ *
      flowT S T L σ ω k R ρ₀ via κ ρ)) = ∑ ρ' ∈ (RLc S T L σ).erase ρ₀,
      ((if ρ = ρ' then Dv S T L σ ω k R ρ' else 0) - (if ρ = ρ₀ then Dv S T L σ ω k R ρ' else 0))
      := by
    unfold flowT
    simp only [mul_sum]
    rw [classSum_sum]
    refine sum_congr rfl fun ρ' hρ' => ?_
    obtain ⟨hF, hM, h1, h2⟩ := hvia ρ' hρ'
    have : ∀ κ, massF S T L σ R κ * (nn S T L σ κ ρ * (if via ρ' = κ then
        (if ρ = ρ' then Dv S T L σ ω k R ρ' / (massF S T L σ R κ * nn S T L σ κ ρ') else 0) -
        (if ρ = ρ₀ then Dv S T L σ ω k R ρ' / (massF S T L σ R κ * nn S T L σ κ ρ₀) else 0)
        else 0)) = if via ρ' = κ then ((if ρ = ρ' then Dv S T L σ ω k R ρ' else 0) -
          (if ρ = ρ₀ then Dv S T L σ ω k R ρ' else 0)) else 0 := by
      intro κ
      by_cases hv : via ρ' = κ
      · subst hv
        simp only [↓reduceIte]
        by_cases e1 : ρ = ρ' <;> by_cases e2 : ρ = ρ₀
        · subst e1; subst e2; simp
        · subst e1; simp only [↓reduceIte, e2, sub_zero]; field_simp
        · subst e2; simp only [↓reduceIte, e1, zero_sub]; field_simp
        · simp [e1, e2]
      · simp [hv]
    rw [classSum_congr (fun κ _ => this κ), classSum_ite hF
      (fun _ => (if ρ = ρ' then Dv S T L σ ω k R ρ' else 0) -
        (if ρ = ρ₀ then Dv S T L σ ω k R ρ' else 0))]
  rw [hfl, sum_sub_distrib, sum_ite_eq]
  have hD := sum_Dv hσ hch hS hT hL ω R hMW
  have hDρ : Dv S T L σ ω k R ρ = (nRole S T L σ ρ : ℝ) * (R + k - 1) -
      classSum S T L σ (fun κ => massF S T L σ R κ * (nn S T L σ κ ρ * Pst S T L σ ω κ ρ)) :=
    rfl
  by_cases e : ρ = ρ₀
  · subst e
    rw [ite_eq_right (fun h => (mem_erase.1 h).1 rfl)]
    simp only [↓reduceIte, zero_sub]
    rw [← add_sum_erase _ _ hρ] at hD
    linarith
  · rw [ite_eq_left (mem_erase.2 ⟨e, hρ⟩)]
    simp only [e, ↓reduceIte, sum_const_zero, sub_zero]
    linarith

end

end Outerplanar.Wecc
