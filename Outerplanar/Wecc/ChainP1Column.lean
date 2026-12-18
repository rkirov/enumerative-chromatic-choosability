/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.ChainP1Count

/-!
# Theorem CH₁ for small `k`: the column sums of a role-symmetric table

For `z ∈ L` the `μ`-weighted sum of a class function over the cells through `z` depends only on
the role of `z` (`rowcol_eq`). By double counting over the colours of that role, the sum over
the cells *avoiding* `z` is therefore `∑_κ M_κ (N_ρ − mult_κ ρ) Φ(κ) / N_ρ`
(`cells_sum_excl`), `ρ` the role of `z`.

## Provenance

`ai_research_notes/k24free/FABLE_CHAINS.md`, §2.2 (the role-symmetric dual of Lemma D),
refereed CORRECT in `ai_research_notes/k24free/REFEREE_CHAINS.md`.

Formalized by Claude.
-/

namespace Outerplanar.Wecc

open Finset Classical

section
variable {S T L : Finset ℕ} {σ : ℕ → ℕ}

local notation "rl" => role S T L σ

/-- The inner sum over `c ∈ S` for `z ∈ L`. -/
theorem inner_col (Φ : Cls → ℝ) {z : ℕ} (hz : z ∈ L) :
    ∑ c ∈ S, Φ (cls S T L σ c z) = (So S L : ℝ) * Φ (.sing (rl z)) +
      ∑ r ∈ RLc S T L σ, (nRole S T L σ r : ℝ) * (ind (rInS r) * Φ (.pair r (rl z))) +
      ind (rInS (rl z)) * (Φ (.sing (rl z)) - Φ (.pair (rl z) (rl z))) := by
  rw [sum_split_L (L := L), filter_S_mem_L (T := T) (σ := σ), add_assoc]
  congr 1
  · rw [sum_congr rfl (g := fun _ => Φ (.sing (rl z))) (fun c hc => by
      simp [cls, hz, (mem_sdiff.1 hc).2]), sum_const, nsmul_eq_mul]
    rfl
  · rw [← sum_L_filter_role (p := rInS) (g := fun r => Φ (.pair r (rl z)))]
    have : ∀ c ∈ L.filter (fun e => rInS (rl e) = true), Φ (cls S T L σ c z) =
        Φ (.pair (rl c) (rl z)) + (if c = z then Φ (.sing (rl z)) - Φ (.pair (rl z) (rl z))
          else 0) := by
      intro c hc
      by_cases h : c = z
      · subst h; simp [cls, hz]
      · simp [cls, hz, (mem_filter.1 hc).1, h]
    rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq']
    congr 1
    by_cases h : rInS (rl z) = true
    · simp [ind, h, mem_filter, hz]
    · simp [ind, h, mem_filter]

/-- The class of `(c, z)` for the preimage `c` of `z ∈ T ∩ L`. -/
theorem cls_pre (hσ : Set.BijOn σ (S : Set ℕ) (T : Set ℕ)) (hch : ChainType S T σ) {c z : ℕ}
    (hc : c ∈ S) (hz : z ∈ L) (hcz : σ c = z) :
    cls S T L σ c z =
      if rHasPrev (rl z) then .pair (rPrev (rl z)) (rl z) else .sing (rl z) := by
  by_cases hl : c = z
  · subst hl
    have h1 : rHasPrev (rl c) = false := by rw [role_loop ⟨hc, hcz⟩]; rfl
    simp [cls, hz, h1]
  by_cases hL : c ∈ L
  · have hi : Inn S L σ c z := ⟨hc, hL, hz, hcz, hl⟩
    have h1 : rHasPrev (rl z) = true := (hasPrev_iff_role hσ.injOn).2 ⟨_, hi⟩
    have h2 := role_inn hσ.injOn hσ.mapsTo hch hi
    rw [ite_eq_left h1]
    simp [cls, hz, hL, hl, h2, rPrev, rNext]
  · have h1 : rHasPrev (rl z) = false := by
      rw [← Bool.not_eq_true, hasPrev_iff_role hσ.injOn]
      rintro ⟨c', hc'⟩
      exact hL (hσ.injOn hc'.1 hc (hc'.2.2.2.1.trans hcz.symm) ▸ hc'.2.1)
    simp [cls, hz, hL, h1]

/-- The `μ`-weighted column of `z ∈ T ∩ L`. -/
theorem col_mu (hσ : Set.BijOn σ (S : Set ℕ) (T : Set ℕ)) (hch : ChainType S T σ) (R : ℝ)
    (Φ : Cls → ℝ) {z : ℕ} (hz : z ∈ L) (hzT : z ∈ T) :
    ∑ c ∈ S, mu σ R c z * Φ (cls S T L σ c z) = ∑ c ∈ S, Φ (cls S T L σ c z) +
      (R - 1) * Φ (if rHasPrev (rl z) then .pair (rPrev (rl z)) (rl z) else .sing (rl z)) := by
  obtain ⟨c0, hc0, hc0z⟩ := hσ.surjOn hzT
  have : ∀ c ∈ S, mu σ R c z * Φ (cls S T L σ c z) =
      Φ (cls S T L σ c z) + (if σ c = z then (R - 1) * Φ (cls S T L σ c z) else 0) := by
    intro c _; unfold mu; split_ifs <;> ring
  rw [sum_congr rfl this, sum_add_distrib]
  congr 1
  rw [sum_eq_single c0]
  · rw [ite_eq_left hc0z, cls_pre hσ hch hc0 hz hc0z]
  · intro c hc hne
    exact ite_eq_right (fun (h : σ c = z) => hne (hσ.injOn hc hc0 (h.trans hc0z.symm)))
  · intro h; exact absurd hc0 h

/-- The cells through one colour. -/
theorem sum_through (F : ℕ → ℕ → ℝ) (z : ℕ) :
    ∑ c ∈ S, ∑ d ∈ T, (if z = c ∨ z = d then F c d else 0) =
      (if z ∈ S then ∑ d ∈ T, F z d else 0) + (if z ∈ T then ∑ c ∈ S, F c z else 0)
        - (if z ∈ S ∧ z ∈ T then F z z else 0) := by
  have : ∀ c d, (if z = c ∨ z = d then F c d else 0) = (if z = c then F c d else 0) +
      (if z = d then F c d else 0) - (if z = c ∧ z = d then F c d else 0) := by
    intro c d; by_cases h1 : z = c <;> by_cases h2 : z = d <;> simp [h1, h2]
  simp only [this, sum_add_distrib, sum_sub_distrib]
  have e1 : ∑ c ∈ S, ∑ d ∈ T, (if z = c then F c d else 0) =
      if z ∈ S then ∑ d ∈ T, F z d else 0 := by
    rw [← sum_ite_eq S z (fun c => ∑ d ∈ T, F c d)]
    refine sum_congr rfl fun c _ => ?_
    by_cases h : z = c <;> simp [h]
  have e2 : ∑ c ∈ S, ∑ d ∈ T, (if z = d then F c d else 0) =
      if z ∈ T then ∑ c ∈ S, F c z else 0 := by
    rw [sum_comm, ← sum_ite_eq T z (fun d => ∑ c ∈ S, F c d)]
    refine sum_congr rfl fun d _ => ?_
    by_cases h : z = d
    · subst h; simp
    · simp [h]
  have e3 : ∑ c ∈ S, ∑ d ∈ T, (if z = c ∧ z = d then F c d else 0) =
      if z ∈ S ∧ z ∈ T then F z z else 0 := by
    have : ∀ c d, (if z = c ∧ z = d then F c d else 0) =
        if z = c then (if z = d then F z z else 0) else 0 := by
      intro c d
      by_cases h1 : z = c
      · subst h1; by_cases h2 : z = d
        · subst h2; simp
        · simp [h2]
      · simp [h1]
    simp only [this]
    have h4 : ∀ c, ∑ d ∈ T, (if z = c then (if z = d then F z z else 0) else 0) =
        if z = c then (if z ∈ T then F z z else 0) else 0 := by
      intro c; by_cases h : z = c <;> simp [h, sum_ite_eq]
    rw [sum_congr rfl (fun c _ => h4 c), sum_ite_eq]
    by_cases hS : z ∈ S <;> by_cases hT : z ∈ T <;> simp [hS, hT]
  rw [e1, e2, e3]

end

section
variable (S T L : Finset ℕ) (σ : ℕ → ℕ)

/-- The cells through a colour of role `ρ`. -/
noncomputable def throughF (R : ℝ) (Φ : Cls → ℝ) (ρ : Role) : ℝ :=
  ind (rInS ρ) * ((To T L : ℝ) * Φ (.sing ρ) +
      ∑ r ∈ RLc S T L σ, (nRole S T L σ r : ℝ) * (ind (rInT r) * Φ (.pair ρ r)) +
      ind (rInT ρ) * (Φ (.sing ρ) - Φ (.pair ρ ρ)) +
      (R - 1) * Φ (if rHasNext ρ then .pair ρ (rNext ρ) else .sing ρ))
  + ind (rInT ρ) * ((So S L : ℝ) * Φ (.sing ρ) +
      ∑ r ∈ RLc S T L σ, (nRole S T L σ r : ℝ) * (ind (rInS r) * Φ (.pair r ρ)) +
      ind (rInS ρ) * (Φ (.sing ρ) - Φ (.pair ρ ρ)) +
      (R - 1) * Φ (if rHasPrev ρ then .pair (rPrev ρ) ρ else .sing ρ))
  - ind (rInS ρ && rInT ρ) * (if ρ.1 = 0 then R else 1) * Φ (.sing ρ)

end

section
variable {S T L : Finset ℕ} {σ : ℕ → ℕ}

local notation "rl" => role S T L σ

theorem ind_of_true {b : Bool} (h : b = true) : ind b = 1 := by simp [ind, h]

theorem ind_of_false {b : Bool} (h : ¬ b = true) : ind b = 0 := by simp [ind, h]

/-- **The cells through `z` depend only on the role of `z`.** -/
theorem rowcol_eq (hσ : Set.BijOn σ (S : Set ℕ) (T : Set ℕ)) (hch : ChainType S T σ) (R : ℝ)
    (Φ : Cls → ℝ) {z : ℕ} (hz : z ∈ L) :
    ∑ c ∈ S, ∑ d ∈ T, (if z = c ∨ z = d then mu σ R c d * Φ (cls S T L σ c d) else 0) =
      throughF S T L σ R Φ (rl z) := by
  rw [sum_through]
  have hS := mem_S_iff_role (S := S) (T := T) (σ := σ) hz
  have hT := mem_T_iff_role (S := S) (σ := σ) hσ.mapsTo hz
  unfold throughF
  congr 1
  · congr 1
    · by_cases h : z ∈ S
      · rw [ite_eq_left h, row_mu hσ R Φ h, inner_in hσ.mapsTo Φ hz, cls_sigma_in hσ hch h hz,
          ind_of_true (hS.1 h), one_mul]
      · rw [ite_eq_right h, ind_of_false (fun h' => h (hS.2 h')), zero_mul]
    · by_cases h : z ∈ T
      · rw [ite_eq_left h, col_mu hσ hch R Φ hz h, inner_col Φ hz, ind_of_true (hT.1 h), one_mul]
      · rw [ite_eq_right h, ind_of_false (fun h' => h (hT.2 h')), zero_mul]
  · by_cases h : z ∈ S ∧ z ∈ T
    · rw [ite_eq_left h, ind_and, ind_of_true (hS.1 h.1), ind_of_true (hT.1 h.2)]
      have hc : cls S T L σ z z = .sing (rl z) := by simp [cls, hz]
      rw [hc, mu]
      have := role_fst_eq_zero (S := S) (T := T) (L := L) (σ := σ) (e := z)
      by_cases h0 : (rl z).1 = 0
      · rw [ite_eq_left (this.1 h0).2, ite_eq_left h0]; ring
      · rw [ite_eq_right (fun h' => h0 (this.2 ⟨h.1, h'⟩)), ite_eq_right h0]; ring
    · rw [ite_eq_right h, ind_and]
      by_cases h1 : z ∈ S
      · have h2 : z ∉ T := fun h2 => h ⟨h1, h2⟩
        rw [ind_of_false (b := rInT (rl z)) (fun h' => h2 (hT.2 h'))]; ring
      · rw [ind_of_false (b := rInS (rl z)) (fun h' => h1 (hS.2 h'))]; ring

/-- **Column sums by double counting.** -/
theorem cells_sum_excl (hσ : Set.BijOn σ (S : Set ℕ) (T : Set ℕ)) (hch : ChainType S T σ)
    (R : ℝ) (Φ : Cls → ℝ) {z : ℕ} (hz : z ∈ L) :
    (nRole S T L σ (rl z) : ℝ) *
      ∑ c ∈ S, ∑ d ∈ T, (if z ≠ c ∧ z ≠ d then mu σ R c d * Φ (cls S T L σ c d) else 0) =
    massF S T L σ R .oo * (((nRole S T L σ (rl z) : ℝ) - Cls.oo.mult (rl z)) * Φ .oo) +
      ∑ r ∈ RLc S T L σ, (massF S T L σ R (.sing r) *
        (((nRole S T L σ (rl z) : ℝ) - (Cls.sing r).mult (rl z)) * Φ (.sing r)) +
      ∑ r₂ ∈ RLc S T L σ, massF S T L σ R (.pair r r₂) *
        (((nRole S T L σ (rl z) : ℝ) - (Cls.pair r r₂).mult (rl z)) * Φ (.pair r r₂))) := by
  set F : ℕ → ℕ → ℝ := fun c d => mu σ R c d * Φ (cls S T L σ c d) with hF
  have hex : ∀ z' ∈ L, ∑ c ∈ S, ∑ d ∈ T, (if z' ≠ c ∧ z' ≠ d then F c d else 0) =
      ∑ c ∈ S, ∑ d ∈ T, F c d - throughF S T L σ R Φ (rl z') := by
    intro z' hz'
    rw [← rowcol_eq hσ hch R Φ hz', ← sum_sub_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    by_cases h : z' = c ∨ z' = d
    · rw [ite_eq_left h, ite_eq_right (by tauto)]; simp [hF]
    · rw [ite_eq_right h, ite_eq_left (by tauto)]; simp [hF]
  set A := L.filter (fun z' => rl z' = rl z) with hA
  have h1 : ∑ z' ∈ A, ∑ c ∈ S, ∑ d ∈ T, (if z' ≠ c ∧ z' ≠ d then F c d else 0) =
      (nRole S T L σ (rl z) : ℝ) *
        ∑ c ∈ S, ∑ d ∈ T, (if z ≠ c ∧ z ≠ d then F c d else 0) := by
    rw [sum_congr rfl (fun z' hz' => by
      rw [hex z' (mem_filter.1 hz').1, (mem_filter.1 hz').2, ← hex z hz]), sum_const,
      nsmul_eq_mul]
    rfl
  rw [← h1, sum_comm]
  rw [sum_congr rfl (fun c _ => sum_comm)]
  have h2 : ∀ c ∈ S, ∀ d ∈ T, ∑ z' ∈ A, (if z' ≠ c ∧ z' ≠ d then F c d else 0) =
      F c d * (((nRole S T L σ (rl z) : ℝ) - (cls S T L σ c d).mult (rl z))) := by
    intro c _ d _
    rw [← count_excl (mem_RLc hz) c d, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    congr 3
    ext z'; simp only [hA, mem_filter]; tauto
  rw [sum_congr rfl (fun c hc => sum_congr rfl (fun d hd => h2 c hc d hd))]
  rw [← cells_sum (L := L) hσ hch R
    (fun κ => ((nRole S T L σ (rl z) : ℝ) - κ.mult (rl z)) * Φ κ)]
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  simp only [hF]; ring

end

end Outerplanar.Wecc
