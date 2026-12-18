/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.ChainP1Check
import Outerplanar.Wecc.ChainP1Core

/-!
# Theorem CH₁ for small `k`: soundness of the certificate checker

`core_of_cert`: if the role table of a chain-type configuration is `(E, N)` and
`CertOK E N k Rn Rd ω ρ₀ via` holds, then `CoreIneq` holds with `R = Rn / Rd`. The checker's
integers are the real quantities of `core_of_flow` scaled by `Rd 2⁶⁴` and rounded in the safe
direction.

## Provenance

A device of this formalization of Lemma D (`ai_research_notes/k24free/FABLE_CHAINS.md`, §2.2;
refereed CORRECT in `ai_research_notes/k24free/REFEREE_CHAINS.md`).

Formalized by Claude.
-/

namespace Outerplanar.Wecc

open Finset Classical

theorem b2n_cast (b : Bool) : (b2n b : ℝ) = ind b := by cases b <;> simp [b2n, ind]

theorem cSum_cast (E : Finset Role) (g : Cls → ℕ) :
    ((cSum E g : ℕ) : ℝ) = cSum E (fun κ => (g κ : ℝ)) := by
  unfold cSum; push_cast; rfl

theorem cSum_castZ (E : Finset Role) (g : Cls → ℤ) :
    ((cSum E g : ℤ) : ℝ) = cSum E (fun κ => (g κ : ℝ)) := by
  unfold cSum; push_cast; rfl

section
variable {S T L : Finset ℕ} {σ : ℕ → ℕ} {E : Finset Role} {N : Role → ℕ}

local notation "rl" => role S T L σ

theorem classSum_eq (hE : RLc S T L σ = E) (f : Cls → ℝ) : classSum S T L σ f = cSum E f := by
  unfold classSum cSum; rw [hE]

theorem inFam_iff (hE : RLc S T L σ = E) {κ : Cls} : InFam S T L σ κ ↔ inFamE E κ = true := by
  unfold InFam
  rw [hE]
  cases κ with
  | oo => simp [inFamE]
  | sing r => simp [inFamE]
  | pair r₁ r₂ => simp [inFamE]

theorem cAll_of (hE : RLc S T L σ = E) {p : Cls → Prop} (h : cAll E p) {κ : Cls}
    (hκ : InFam S T L σ κ) : p κ := by
  unfold InFam at hκ
  rw [hE] at hκ
  rcases hκ with rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, r₂, hr₂, rfl⟩
  · exact h.1
  · exact (h.2 r hr).1
  · exact (h.2 r hr).2 r₂ hr₂

theorem card_filter_role (hE : RLc S T L σ = E) (hN : ∀ ρ, nRole S T L σ ρ = N ρ)
    (p : Role → Bool) : (L.filter (fun e => p (rl e) = true)).card =
      ∑ ρ ∈ E, N ρ * b2n (p ρ) := by
  have h := sum_L_filter_role (S := S) (T := T) (L := L) (σ := σ) p (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  rw [hE] at h
  have h' : ((L.filter (fun e => p (rl e) = true)).card : ℝ) =
      ((∑ ρ ∈ E, N ρ * b2n (p ρ) : ℕ) : ℝ) := by
    rw [h]; push_cast; simp only [hN, b2n_cast]
  exact_mod_cast h'

theorem So_add (hE : RLc S T L σ = E) (hN : ∀ ρ, nRole S T L σ ρ = N ρ) {k : ℕ}
    (hS : S.card = k) : So S L + nS E N = k := by
  unfold So nS
  rw [← card_filter_role hE hN, ← filter_S_mem_L, filter_mem_eq_inter,
    card_sdiff_add_card_inter, hS]

theorem To_add (hσ : Set.BijOn σ (S : Set ℕ) (T : Set ℕ)) (hE : RLc S T L σ = E)
    (hN : ∀ ρ, nRole S T L σ ρ = N ρ) {k : ℕ} (hT : T.card = k) : To T L + nT E N = k := by
  unfold To nT
  rw [← card_filter_role hE hN, ← filter_T_mem_L hσ.mapsTo, filter_mem_eq_inter,
    card_sdiff_add_card_inter, hT]

theorem nIn_eq (hσ : Set.BijOn σ (S : Set ℕ) (T : Set ℕ)) (hE : RLc S T L σ = E)
    (hN : ∀ ρ, nRole S T L σ ρ = N ρ) : nIn S L σ = nF E N := by
  unfold nIn nF
  have h := sum_firstIn (L := L) hσ (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  rw [← card_filter_role hE hN]
  exact_mod_cast h

theorem nIn_le : nIn S L σ ≤ So S L := card_le_card (filter_subset _ _)

theorem nRole_pos {ρ : Role} (h : ρ ∈ RLc S T L σ) : 0 < nRole S T L σ ρ := by
  obtain ⟨e, he, rfl⟩ := mem_image.1 h
  exact card_pos.2 ⟨e, mem_filter.2 ⟨he, rfl⟩⟩

/-- **The masses.** -/
theorem massN_eq (hσ : Set.BijOn σ (S : Set ℕ) (T : Set ℕ)) (hE : RLc S T L σ = E)
    (hN : ∀ ρ, nRole S T L σ ρ = N ρ) {k : ℕ} (hS : S.card = k) (hT : T.card = k)
    {Rn Rd : ℕ} (hRd : 0 < Rd) (hR1 : Rd ≤ Rn) (κ : Cls) :
    (massN E N k Rn Rd κ : ℝ) = Rd * massF S T L σ ((Rn : ℝ) / Rd) κ := by
  have h1 := So_add hE hN hS
  have h2 := To_add hσ hE hN hT
  have h3 := nIn_eq hσ hE hN
  have h4 := nIn_le (S := S) (L := L) (σ := σ)
  have hS' : k - nS E N = So S L := by omega
  have hT' : k - nT E N = To T L := by omega
  have hRd' : (Rd : ℝ) ≠ 0 := by exact_mod_cast hRd.ne'
  have hR : (Rd : ℝ) * ((Rn : ℝ) / Rd - 1) = ((Rn - Rd : ℕ) : ℝ) := by
    rw [Nat.cast_sub hR1]; field_simp
  cases κ with
  | oo =>
    simp only [massN, massF, hS', hT', ← h3]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h4, ← hR]
    ring
  | sing r =>
    simp only [massN, massF, hS', hT', hN]
    push_cast
    rw [← hR]
    simp only [b2n_cast]
    ring
  | pair r₁ r₂ =>
    simp only [massN, massF, hN]
    have hle : N r₁ ≤ N r₁ * N r₁ := Nat.le_mul_self _
    by_cases h : r₁ = r₂
    · subst h
      simp only [↓reduceIte]
      push_cast
      rw [Nat.cast_sub hle, ← hR]
      push_cast
      simp only [b2n_cast]
      split_ifs <;> ring
    · simp only [h, ↓reduceIte]
      push_cast
      rw [← hR]
      simp only [b2n_cast]
      split_ifs <;> ring

theorem Wt_eq (hE : RLc S T L σ = E) (hN : ∀ ρ, nRole S T L σ ρ = N ρ) (ω : Role → ℕ)
    (κ : Cls) : Wt S T L σ (fun ρ => (ω ρ : ℝ)) κ = (WZ E N ω κ : ℝ) := by
  unfold Wt WZ nn
  rw [hE]
  push_cast
  simp only [hN]

theorem nn_eq (hN : ∀ ρ, nRole S T L σ ρ = N ρ) (κ : Cls) (ρ : Role) :
    nn S T L σ κ ρ = (N ρ : ℝ) - κ.mult ρ := by
  unfold nn; rw [hN]

end

theorem cdiv_zero (b : ℕ) : cdiv 0 b = 0 := by
  unfold cdiv
  rcases b with _ | b
  · simp
  · simp only [zero_add, Nat.add_sub_cancel]
    exact Nat.div_eq_of_lt (Nat.lt_succ_self b)

theorem natAbs_cast (z : ℤ) : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
  rw [Nat.cast_natAbs, Int.cast_abs]

theorem abs_le_max_of {a b c : ℝ} (h1 : a ≤ b) (h2 : b ≤ c) : |b| ≤ max |a| |c| :=
  abs_le.2 ⟨by linarith [neg_abs_le a, le_max_left |a| |c|],
    by linarith [le_abs_self c, le_max_right |a| |c|]⟩

theorem ite_zero_mul (m q : ℕ) : (if m = 0 then 0 else m * q) = m * q := by
  split_ifs with h <;> simp [h]

section
variable {S T L : Finset ℕ} {σ : ℕ → ℕ} {E : Finset Role} {N : Role → ℕ} {k Rn Rd : ℕ}
  {ω : Role → ℕ}

theorem WN_cast {κ : Cls} (h : 0 < WZ E N ω κ) : (WN E N ω κ : ℝ) = (WZ E N ω κ : ℝ) := by
  unfold WN
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h.le]

theorem WN_pos {κ : Cls} (h : 0 < WZ E N ω κ) : 0 < WN E N ω κ := by
  unfold WN; omega

/-- The quotients `Rd 2⁶⁴ M / W`, rounded. -/
theorem q_bounds (hσ : Set.BijOn σ (S : Set ℕ) (T : Set ℕ)) (hE : RLc S T L σ = E)
    (hN : ∀ ρ, nRole S T L σ ρ = N ρ) (hS : S.card = k) (hT : T.card = k)
    (hRd : 0 < Rd) (hR1 : Rd ≤ Rn)
    (h3 : cAll E (fun κ => 0 < massN E N k Rn Rd κ → 0 < WZ E N ω κ))
    {κ : Cls} (hκ : InFam S T L σ κ) :
    (qL E N k Rn Rd ω κ : ℝ) ≤ Rd * FX * (massF S T L σ ((Rn : ℝ) / Rd) κ /
      Wt S T L σ (fun ρ => (ω ρ : ℝ)) κ) ∧
    Rd * FX * (massF S T L σ ((Rn : ℝ) / Rd) κ / Wt S T L σ (fun ρ => (ω ρ : ℝ)) κ) ≤
      (qU E N k Rn Rd ω κ : ℝ) := by
  have hM := massN_eq hσ hE hN hS hT hRd hR1 κ
  rw [Wt_eq hE hN]
  unfold qL qU
  by_cases hm : massN E N k Rn Rd κ = 0
  · have : massF S T L σ ((Rn : ℝ) / Rd) κ = 0 := by
      rw [hm, Nat.cast_zero] at hM
      rcases mul_eq_zero.1 hM.symm with h | h
      · exact absurd h (by exact_mod_cast hRd.ne')
      · exact h
    rw [hm, this]
    simp [cdiv_zero]
  · have hW := cAll_of hE h3 hκ (Nat.pos_of_ne_zero hm)
    have hWN := WN_cast hW
    have hWp := WN_pos hW
    have e : (Rd : ℝ) * FX * (massF S T L σ ((Rn : ℝ) / Rd) κ / (WZ E N ω κ : ℝ)) =
        ((massN E N k Rn Rd κ * FX : ℕ) : ℝ) / (WN E N ω κ : ℝ) := by
      rw [hWN, Nat.cast_mul, hM]; ring
    rw [e]
    exact ⟨Nat.cast_div_le, div_le_cdiv hWp⟩

end

section
variable {S T L : Finset ℕ} {σ : ℕ → ℕ} {E : Finset Role} {N : Role → ℕ} {k Rn Rd : ℕ}
  {ω : Role → ℕ}

/-- **The column defects.** -/
theorem Dv_abs_le (hσ : Set.BijOn σ (S : Set ℕ) (T : Set ℕ)) (hE : RLc S T L σ = E)
    (hN : ∀ ρ, nRole S T L σ ρ = N ρ) (hS : S.card = k) (hT : T.card = k) (hk : 1 ≤ k)
    (hRd : 0 < Rd) (hR1 : Rd ≤ Rn)
    (h3 : cAll E (fun κ => 0 < massN E N k Rn Rd κ → 0 < WZ E N ω κ)) (ρ : Role) :
    |Dv S T L σ (fun ρ => (ω ρ : ℝ)) k ((Rn : ℝ) / Rd) ρ| ≤
      (XB E N k Rn Rd ω ρ : ℝ) / (Rd * FX) := by
  set R : ℝ := (Rn : ℝ) / Rd
  set ωR : Role → ℝ := fun ρ => (ω ρ : ℝ)
  set qR : Cls → ℝ := fun κ => massF S T L σ R κ / Wt S T L σ ωR κ with hqR
  set c : ℝ := Rd * FX with hc_def
  have hc : 0 < c := mul_pos (by exact_mod_cast hRd) FX_pos
  have hq := fun κ (hκ : InFam S T L σ κ) => q_bounds (ω := ω) hσ hE hN hS hT hRd hR1 h3 hκ
  -- the defect through `G` and `H`
  have hD : Dv S T L σ ωR k R ρ = (N ρ : ℝ) * (R + k - 1) - ω ρ * ((N ρ : ℝ) *
      classSum S T L σ qR - classSum S T L σ (fun κ => (κ.mult ρ : ℝ) * qR κ)) := by
    unfold Dv
    rw [hN]
    congr 1
    rw [← classSum_mul, ← classSum_sub, ← classSum_mul]
    refine classSum_congr fun κ _ => ?_
    simp only [Pst, nn_eq hN, hqR, ωR]
    ring
  have hG1 : (GLo E N k Rn Rd ω : ℝ) ≤ c * classSum S T L σ qR := by
    unfold GLo
    rw [cSum_cast, ← classSum_eq hE, ← classSum_mul]
    exact classSum_le fun κ hκ => (hq κ hκ).1
  have hG2 : c * classSum S T L σ qR ≤ (GUp E N k Rn Rd ω : ℝ) := by
    unfold GUp
    rw [cSum_cast, ← classSum_eq hE, ← classSum_mul]
    exact classSum_le fun κ hκ => (hq κ hκ).2
  have hH1 : (HLo E N k Rn Rd ω ρ : ℝ) ≤
      c * classSum S T L σ (fun κ => (κ.mult ρ : ℝ) * qR κ) := by
    unfold HLo
    simp only [ite_zero_mul]
    rw [cSum_cast, ← classSum_eq hE, ← classSum_mul]
    refine classSum_le fun κ hκ => ?_
    push_cast
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hq κ hκ).1 (Nat.cast_nonneg _)
  have hH2 : c * classSum S T L σ (fun κ => (κ.mult ρ : ℝ) * qR κ) ≤
      (HUp E N k Rn Rd ω ρ : ℝ) := by
    unfold HUp
    simp only [ite_zero_mul]
    rw [cSum_cast, ← classSum_eq hE, ← classSum_mul]
    refine classSum_le fun κ hκ => ?_
    push_cast
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hq κ hκ).2 (Nat.cast_nonneg _)
  have hT' : c * (R + k - 1) = (Tn k Rn Rd : ℝ) * FX := by
    unfold Tn
    rw [hc_def]
    push_cast
    rw [Nat.cast_sub hk]
    have : (Rd : ℝ) ≠ 0 := by exact_mod_cast hRd.ne'
    simp only [R]
    field_simp
    push_cast
    ring
  have hN0 : (0 : ℝ) ≤ N ρ := Nat.cast_nonneg _
  have hω0 : (0 : ℝ) ≤ ω ρ := Nat.cast_nonneg _
  have hlo : ((N ρ * Tn k Rn Rd * FX : ℕ) : ℝ) - ω ρ * ((N ρ : ℝ) * GUp E N k Rn Rd ω -
      HLo E N k Rn Rd ω ρ) ≤ c * Dv S T L σ ωR k R ρ := by
    rw [hD]
    push_cast
    have : (N ρ : ℝ) * (c * classSum S T L σ qR) - c * classSum S T L σ
        (fun κ => (κ.mult ρ : ℝ) * qR κ) ≤ (N ρ : ℝ) * GUp E N k Rn Rd ω -
        HLo E N k Rn Rd ω ρ := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left this hω0
    have e : c * ((N ρ : ℝ) * (R + k - 1)) = N ρ * Tn k Rn Rd * FX := by
      rw [mul_left_comm, hT']; ring
    nlinarith
  have hhi : c * Dv S T L σ ωR k R ρ ≤ ((N ρ * Tn k Rn Rd * FX : ℕ) : ℝ) -
      ω ρ * ((N ρ : ℝ) * GLo E N k Rn Rd ω - HUp E N k Rn Rd ω ρ) := by
    rw [hD]
    push_cast
    have : (N ρ : ℝ) * GLo E N k Rn Rd ω - HUp E N k Rn Rd ω ρ ≤
        (N ρ : ℝ) * (c * classSum S T L σ qR) - c * classSum S T L σ
        (fun κ => (κ.mult ρ : ℝ) * qR κ) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left this hω0
    have e : c * ((N ρ : ℝ) * (R + k - 1)) = N ρ * Tn k Rn Rd * FX := by
      rw [mul_left_comm, hT']; ring
    nlinarith
  have hX : (XB E N k Rn Rd ω ρ : ℝ) = max
      |((N ρ * Tn k Rn Rd * FX : ℕ) : ℝ) - ω ρ * ((N ρ : ℝ) * GUp E N k Rn Rd ω -
        HLo E N k Rn Rd ω ρ)|
      |((N ρ * Tn k Rn Rd * FX : ℕ) : ℝ) - ω ρ * ((N ρ : ℝ) * GLo E N k Rn Rd ω -
        HUp E N k Rn Rd ω ρ)| := by
    unfold XB
    rw [Nat.cast_max, natAbs_cast, natAbs_cast]
    push_cast
    rfl
  rw [le_div_iff₀ hc, hX]
  calc |Dv S T L σ ωR k R ρ| * c = |c * Dv S T L σ ωR k R ρ| := by
        rw [abs_mul, abs_of_pos hc, mul_comm]
    _ ≤ _ := abs_le_max_abs_abs hlo hhi

end

theorem cT_eq {k Rn Rd : ℕ} (hk : 1 ≤ k) (hRd : 0 < Rd) :
    (Rd : ℝ) * FX * ((Rn : ℝ) / Rd + k - 1) = (Tn k Rn Rd : ℝ) * FX := by
  unfold Tn
  push_cast
  rw [Nat.cast_sub hk]
  have : (Rd : ℝ) ≠ 0 := by exact_mod_cast hRd.ne'
  field_simp
  push_cast
  ring

/-- **Soundness of the checker.** -/
theorem core_of_cert {k : ℕ} (hk : 3 ≤ k) {S T L : Finset ℕ} (hS : S.card = k)
    (hT : T.card = k) (hL : L.card = k) {σ : ℕ → ℕ} (hσ : Set.BijOn σ (S : Set ℕ) (T : Set ℕ))
    (hch : ChainType S T σ) {Rn Rd : ℕ} (hRd : 0 < Rd) (hR1 : Rd ≤ Rn) {E : Finset Role}
    {N ω : Role → ℕ} {ρ₀ : Role} {via : Role → Cls} (hE : RLc S T L σ = E)
    (hN : ∀ ρ, nRole S T L σ ρ = N ρ) (hcert : CertOK E N k Rn Rd ω ρ₀ via)
    (t : ℕ → ℝ) (ht : ∀ e ∈ L, 0 < t e) : CoreIneq k ((Rn : ℝ) / Rd) S T L σ t := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hcert
  set R : ℝ := (Rn : ℝ) / Rd with hRdef
  set ωR : Role → ℝ := fun ρ => (ω ρ : ℝ) with hωR
  set cc : ℝ := Rd * FX with hcc_def
  have hRd' : (0 : ℝ) < Rd := by exact_mod_cast hRd
  have hcc : 0 < cc := mul_pos hRd' FX_pos
  set B : Role → ℝ := fun ρ => (XB E N k Rn Rd ω ρ : ℝ) / cc with hBdef
  have hM : ∀ κ, (massN E N k Rn Rd κ : ℝ) = Rd * massF S T L σ R κ :=
    massN_eq hσ hE hN hS hT hRd hR1
  have hMF : ∀ κ, massF S T L σ R κ = (massN E N k Rn Rd κ : ℝ) / Rd := fun κ => by
    rw [hM κ]; field_simp
  have hW := Wt_eq hE hN ω
  -- the facts on the via classes
  have hv : ∀ ρ' ∈ E.erase ρ₀, InFam S T L σ (via ρ') ∧ 0 < massN E N k Rn Rd (via ρ') ∧
      0 < WZ E N ω (via ρ') ∧ (via ρ').mult ρ' < N ρ' ∧ (via ρ').mult ρ₀ < N ρ₀ := by
    intro ρ' hρ'
    obtain ⟨i1, i2, i3, i4, -, -⟩ := h4 ρ' hρ'
    have hF := (inFam_iff hE).2 i1
    exact ⟨hF, i2, cAll_of hE h3 hF i2, i3, i4⟩
  have hR0 : 0 ≤ R := by positivity
  refine core_of_flow hk hS hT hL hσ hch hR0 ωR ρ₀ via B ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  · rw [hE]; exact fun ρ hρ => by simp only [hωR]; exact_mod_cast h1 ρ hρ
  · rw [hE]; exact h2
  · intro ρ' hρ'
    rw [hE] at hρ'
    obtain ⟨i1, i2, -, i3, i4⟩ := hv ρ' hρ'
    refine ⟨i1, ?_, ?_, ?_⟩
    · rw [hMF]; exact div_pos (by exact_mod_cast i2) hRd'
    · rw [nn_eq hN, sub_pos]; exact_mod_cast i3
    · rw [nn_eq hN, sub_pos]; exact_mod_cast i4
  · exact fun ρ _ => Dv_abs_le hσ hE hN hS hT (by omega) hRd hR1 h3 ρ
  · intro ρ' hρ'
    rw [hE] at hρ'
    obtain ⟨-, i2, iW, i3, -⟩ := hv ρ' hρ'
    obtain ⟨-, -, -, -, i5, -⟩ := h4 ρ' hρ'
    have i5' : (XB E N k Rn Rd ω ρ' : ℝ) * (WZ E N ω (via ρ') : ℝ) ≤
        (ω ρ' : ℝ) * FX * massN E N k Rn Rd (via ρ') * ((N ρ' : ℝ) - (via ρ').mult ρ') := by
      have := (Int.cast_le (R := ℝ)).2 i5
      push_cast [Nat.cast_sub i3.le] at this
      exact this
    have hWr : (0 : ℝ) < WZ E N ω (via ρ') := by exact_mod_cast iW
    simp only [hBdef, Pst, hW, hMF, nn_eq hN, hωR]
    rw [div_le_iff₀ hcc]
    have e : (ω ρ' : ℝ) / (WZ E N ω (via ρ') : ℝ) * ((massN E N k Rn Rd (via ρ') : ℝ) / Rd *
        ((N ρ' : ℝ) - (via ρ').mult ρ')) * cc = (ω ρ' : ℝ) * FX * massN E N k Rn Rd (via ρ') *
        ((N ρ' : ℝ) - (via ρ').mult ρ') / (WZ E N ω (via ρ') : ℝ) := by
      rw [hcc_def]; field_simp
    rw [e, le_div_iff₀ hWr]
    exact i5'
  · intro ρ' hρ'
    rw [hE] at hρ' ⊢
    obtain ⟨-, i2, iW, -, i4⟩ := hv ρ' hρ'
    obtain ⟨-, -, -, -, -, i6⟩ := h4 ρ' hρ'
    have i6' : (XBv E N k Rn Rd ω ρ₀ via ρ' : ℝ) * (WZ E N ω (via ρ') : ℝ) ≤
        (ω ρ₀ : ℝ) * FX * massN E N k Rn Rd (via ρ') * ((N ρ₀ : ℝ) - (via ρ').mult ρ₀) := by
      have := (Int.cast_le (R := ℝ)).2 i6
      push_cast [Nat.cast_sub i4.le] at this
      exact this
    have hWr : (0 : ℝ) < WZ E N ω (via ρ') := by exact_mod_cast iW
    have hs : (∑ ρ'' ∈ E.erase ρ₀, if via ρ'' = via ρ' then B ρ'' else 0) =
        (XBv E N k Rn Rd ω ρ₀ via ρ' : ℝ) / cc := by
      unfold XBv
      push_cast
      rw [sum_div]
      refine sum_congr rfl fun ρ'' _ => ?_
      split_ifs <;> simp [hBdef]
    rw [hs]
    simp only [Pst, hW, hMF, nn_eq hN, hωR]
    rw [div_le_iff₀ hcc]
    have e : (ω ρ₀ : ℝ) / (WZ E N ω (via ρ') : ℝ) * ((massN E N k Rn Rd (via ρ') : ℝ) / Rd *
        ((N ρ₀ : ℝ) - (via ρ').mult ρ₀)) * cc = (ω ρ₀ : ℝ) * FX * massN E N k Rn Rd (via ρ') *
        ((N ρ₀ : ℝ) - (via ρ').mult ρ₀) / (WZ E N ω (via ρ') : ℝ) := by
      rw [hcc_def]; field_simp
    rw [e, le_div_iff₀ hWr]
    exact i6'
  · -- the entropy
    have hk1 : 1 ≤ k := by omega
    have hA1 : (A1 E N k Rn Rd ω : ℝ) ≤
        cc * classSum S T L σ (fun κ => massF S T L σ R κ * Real.log (Wt S T L σ ωR κ)) := by
      unfold A1
      rw [cSum_cast, ← classSum_eq hE, ← classSum_mul]
      refine classSum_le fun κ hκ => ?_
      by_cases hm : massN E N k Rn Rd κ = 0
      · rw [hMF, hm]; simp
      · have iW := cAll_of hE h3 hκ (Nat.pos_of_ne_zero hm)
        have hWN := WN_cast iW
        have hWp := WN_pos iW
        rw [hW, ← hWN, hMF]
        have hl := LLo_le hWp
        push_cast
        have e : cc * ((massN E N k Rn Rd κ : ℝ) / Rd * Real.log (WN E N ω κ)) =
            massN E N k Rn Rd κ * (FX * Real.log (WN E N ω κ)) := by
          rw [hcc_def]; field_simp
        rw [e]
        exact mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
    have hA2 : cc * ((R + k - 1) * ∑ ρ ∈ RLc S T L σ, (nRole S T L σ ρ : ℝ) *
        Real.log (ωR ρ)) ≤ (A2 E N k Rn Rd ω : ℝ) := by
      unfold A2
      rw [← mul_assoc, hcc_def, hRdef, cT_eq hk1 hRd, hE, mul_assoc, Nat.cast_mul]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [mul_sum, Nat.cast_sum]
      refine sum_le_sum fun ρ hρ => ?_
      rw [hN]
      push_cast
      have hl := le_LUp (h1 ρ hρ)
      simp only [hωR]
      nlinarith [(Nat.cast_nonneg (N ρ) : (0 : ℝ) ≤ N ρ)]
    have hpen : cc * penB S T L σ ωR R ρ₀ via B ≤ (pen E N k Rn Rd ω ρ₀ via : ℝ) := by
      unfold penB pen
      rw [hE, mul_sum, Nat.cast_sum]
      refine sum_le_sum fun ρ' hρ' => ?_
      obtain ⟨-, i2, iW, i3, i4⟩ := hv ρ' hρ'
      have hWN := WN_cast iW
      have hWp := WN_pos iW
      have hs : (∑ ρ'' ∈ E.erase ρ₀, if via ρ'' = via ρ' then B ρ'' else 0) =
          (XBv E N k Rn Rd ω ρ₀ via ρ' : ℝ) / cc := by
        unfold XBv
        push_cast
        rw [sum_div]
        refine sum_congr rfl fun ρ'' _ => ?_
        split_ifs <;> simp [hBdef]
      rw [hs]
      simp only [hBdef, hW, ← hWN, hMF, nn_eq hN, hωR]
      have hω1 : (0 : ℝ) < ω ρ' := by exact_mod_cast h1 ρ' (mem_of_mem_erase hρ')
      have hω0 : (0 : ℝ) < ω ρ₀ := by exact_mod_cast h1 ρ₀ h2
      have hm : (0 : ℝ) < massN E N k Rn Rd (via ρ') := by exact_mod_cast i2
      have hn1 : (0 : ℝ) < (N ρ' : ℝ) - (via ρ').mult ρ' := by
        rw [sub_pos]; exact_mod_cast i3
      have hn0 : (0 : ℝ) < (N ρ₀ : ℝ) - (via ρ').mult ρ₀ := by
        rw [sub_pos]; exact_mod_cast i4
      have hF := FX_pos
      rw [Nat.cast_add, mul_add]
      refine add_le_add ?_ ?_
      · refine le_trans (le_of_eq ?_) (div_le_cdiv ?_)
        · push_cast [Nat.cast_sub i3.le]
          rw [hcc_def]
          field_simp
        · have : 0 < N ρ' - (via ρ').mult ρ' := by omega
          have := h1 ρ' (mem_of_mem_erase hρ')
          unfold FX
          positivity
      · refine le_trans (le_of_eq ?_) (div_le_cdiv ?_)
        · push_cast [Nat.cast_sub i4.le]
          rw [hcc_def]
          field_simp
        · have : 0 < N ρ₀ - (via ρ').mult ρ₀ := by omega
          have := h1 ρ₀ h2
          unfold FX
          positivity
    have htg : cc * (R * k * Real.log ((k : ℝ) - 1) + k * ((k : ℝ) - 1) *
        Real.log ((k : ℝ) - 2)) ≤ (tgtN k Rn Rd : ℝ) := by
      unfold tgtN
      have l1 := le_LUp (n := k - 1) (by omega)
      have l2 := le_LUp (n := k - 2) (by omega)
      rw [Nat.cast_sub (by omega)] at l1 l2
      have hk1' : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub hk1]; simp
      simp only [Nat.cast_add, Nat.cast_mul, hk1']
      simp only [Nat.cast_one, Nat.cast_ofNat] at l1 l2
      have e : cc * (R * k * Real.log ((k : ℝ) - 1) + k * ((k : ℝ) - 1) *
          Real.log ((k : ℝ) - 2)) = Rn * k * (FX * Real.log ((k : ℝ) - 1)) +
          k * ((k : ℝ) - 1) * Rd * (FX * Real.log ((k : ℝ) - 2)) := by
        rw [hcc_def, hRdef]; field_simp
      rw [e]
      have hk' : (0 : ℝ) ≤ (k : ℝ) - 1 := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        linarith
      have c1 : (0 : ℝ) ≤ Rn * k := by positivity
      have c2 : (0 : ℝ) ≤ k * ((k : ℝ) - 1) * Rd := by positivity
      nlinarith [mul_le_mul_of_nonneg_left l1 c1, mul_le_mul_of_nonneg_left l2 c2]
    have h5' : (tgtN k Rn Rd : ℝ) + A2 E N k Rn Rd ω + pen E N k Rn Rd ω ρ₀ via ≤
        A1 E N k Rn Rd ω := by exact_mod_cast h5
    refine le_of_mul_le_mul_left ?_ hcc
    unfold dualV
    nlinarith

end Outerplanar.Wecc
