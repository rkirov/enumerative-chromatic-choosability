/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.ChainOnePlusAux

/-!
# Lemma CH1⁺: chain-type SI on the one-vertex strip for `k ≤ 9`, `R ≤ 131/100`

The proof of Lemma CH1 (`ch1_core`, `ChainOneCore.lean`) with the diagonal star slack
(`diag_star_slack`): for `R > 6/5` and `k ≤ 9` the moved colours are paid with
`γ = 1 + R/(k-1) ≥ 23/20` times the star slack, through (PB3D_γ) (`ch1_cost_plus`).

* `ch1_core_plus`, `ch1_extended_plus` — chain-type `SI_σ(R)`, `4 ≤ k ≤ 9`, `0 ≤ R ≤ 131/100`;
* `chainSI_plus` — `ChainSI k 0 R`;
* `ch1Hyp_nine` — `CH1Hyp 9 (ρ² (1 + ε₀))` (`ρ² (1 + ε₀) = 1.30958…` at `k = 9`).

## Provenance

`ai_research_notes/k24free/FABLE_WHEELS.md`, §2.1, Lemma CH1⁺, and `FABLE_CHAINS.md` §2.4
(Theorem CH₁, case `k = 9`), refereed in `REFEREE_WHEELS.md`, `REFEREE_CHAINS.md`.

Formalized by Claude.
-/

namespace Outerplanar.Wecc

open Finset

/-- **Chain-type SI for a one-vertex strip**, normalised weights, multiplied by `k (R + k - 1)`,
`4 ≤ k ≤ 9`, `R ≤ 131/100`. -/
theorem ch1_core_plus {k : ℕ} (hk : 4 ≤ k) (hk9 : k ≤ 9) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R ≤ 131 / 100)
    {S T L : Finset ℕ} (hS : S.card = k) (hT : T.card = k) (hL : L.card = k)
    (σ : ℕ → ℕ) (hσ : Set.BijOn σ (S : Set ℕ) (T : Set ℕ)) (hch : ChainType S T σ)
    {t : ℕ → ℝ} (ht0 : ∀ e, e ∉ L → t e = 0) (htpos : ∀ e ∈ L, 0 < t e)
    (hsum : ∑ e ∈ L, t e = 1) :
    R * k * Real.log ((k : ℝ) - 1) + k * ((k : ℝ) - 1) * Real.log ((k : ℝ) - 2)
        + (R + k - 1) * ∑ e ∈ L, Real.log (t e)
      ≤ R * ∑ c ∈ S, Real.log (oneW L t c (σ c))
        + ∑ c ∈ S, ∑ d ∈ T with d ≠ σ c, Real.log (oneW L t c d) := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have ht : ∀ e, 0 ≤ t e := fun e => by
    by_cases he : e ∈ L
    · exact (htpos e he).le
    · rw [ht0 e he]
  have hW : ∀ c d, 0 < oneW L t c d := oneW_pos (by omega) htpos
  have h1t : ∀ c, 0 < 1 - t c := fun c => by
    have := hW c c; rw [oneW_eq ht0 hsum, ite_eq_left rfl] at this; linarith
  have h2t : ∀ c d, c ≠ d → 0 < 1 - t c - t d := fun c d h => by
    have := hW c d; rw [oneW_eq ht0 hsum, ite_eq_right (Ne.symm h)] at this; linarith
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ → ℝ, ∀ e, ℓ e = Real.log (1 - t e) := ⟨_, fun _ => rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ → ℕ → ℝ, ∀ c d,
      κ c d = if c = d then 0 else Real.log (1 - t c - t d) - ℓ c - ℓ d :=
    ⟨_, fun _ _ => rfl⟩
  have hℓ0 : ∀ e, ℓ e ≤ 0 := fun e => by
    rw [hℓ]; exact Real.log_nonpos (h1t e).le (by linarith [ht e])
  have hℓL : ∀ e, e ∉ L → ℓ e = 0 := fun e he => by rw [hℓ, ht0 e he]; simp
  have hκ0 : ∀ c d, κ c d ≤ 0 := by
    intro c d
    rw [hκ]
    split_ifs with h
    · exact le_rfl
    · rw [hℓ, hℓ]
      have := Real.log_le_log (h2t c d h)
        (show 1 - t c - t d ≤ (1 - t c) * (1 - t d) by nlinarith [mul_nonneg (ht c) (ht d)])
      rw [Real.log_mul (h1t c).ne' (h1t d).ne'] at this
      linarith
  have hκL : ∀ c d, (c ∉ L ∨ d ∉ L) → κ c d = 0 := by
    intro c d h
    rw [hκ]
    split_ifs
    · rfl
    · rw [hℓ, hℓ]; rcases h with h | h <;> simp [ht0 _ h]
  have hκd : ∀ c, κ c c = 0 := fun c => by rw [hκ, ite_eq_left rfl]
  have hκs : ∀ c d, κ c d = κ d c := by
    intro c d
    rw [hκ, hκ]
    by_cases h : c = d
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; ring_nf
  have hlogW : ∀ c d, Real.log (oneW L t c d) = ℓ c + (if d = c then 0 else ℓ d) + κ c d := by
    intro c d
    rw [oneW_eq ht0 hsum, hκ, hℓ, hℓ]
    by_cases h : d = c
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (Ne.symm h)]; ring
  have hScard : (S.card : ℝ) = k := by exact_mod_cast hS
  -- the diagonal class
  have hX : ∑ c ∈ S, Real.log (oneW L t c (σ c))
      = ∑ c ∈ S, ℓ c + ∑ c ∈ S with σ c ≠ c, ℓ (σ c) + ∑ c ∈ S, κ c (σ c) := by
    rw [Finset.sum_congr rfl (fun c _ => hlogW c (σ c)), Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_filter]
    congr 2
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : σ c = c <;> simp [h]
  -- the off-diagonal class
  set M := S.filter (fun c => c ∈ T.erase (σ c)) with hM
  have hrow : ∀ c ∈ S, ∑ d ∈ T with d ≠ σ c, Real.log (oneW L t c d)
      = ((k : ℝ) - 1) * ℓ c + (∑ d ∈ T, ℓ d - ℓ (σ c))
        - (if c ∈ T.erase (σ c) then ℓ c else 0) + ∑ d ∈ T with d ≠ σ c, κ c d := by
    intro c hc
    have hσc : σ c ∈ T := hσ.mapsTo hc
    have h1 : ∀ d, (if d = c then 0 else ℓ d) = ℓ d - (if d = c then ℓ d else 0) := fun d => by
      split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun d _ => hlogW c d), Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_const, Finset.filter_ne', card_erase_of_mem hσc, hT,
      Finset.sum_congr rfl (fun d _ => h1 d), Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.sum_erase_eq_sub hσc, nsmul_eq_mul, Nat.cast_sub (by omega)]
    simp only [Nat.cast_one]
    ring
  have hY : ∑ c ∈ S, ∑ d ∈ T with d ≠ σ c, Real.log (oneW L t c d)
      = ((k : ℝ) - 1) * ∑ c ∈ S, ℓ c + ((k : ℝ) - 1) * ∑ d ∈ T, ℓ d - ∑ c ∈ M, ℓ c
        + ∑ c ∈ S, ∑ d ∈ T with d ≠ σ c, κ c d := by
    rw [Finset.sum_congr rfl hrow]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      sum_comp_tau hσ ℓ, hScard, ← Finset.mul_sum]
    rw [hM, Finset.sum_filter]
    ring
  -- the moved colours whose image is in `S` are mapped onto `M`
  set P := S.filter (fun c => σ c ≠ c) with hP
  have hPsplit : ∑ c ∈ P, ℓ (σ c)
      = ∑ c ∈ P.filter (fun c => σ c ∉ S), ℓ (σ c) + ∑ c ∈ M, ℓ c := by
    rw [← Finset.sum_filter_add_sum_filter_not P (fun c => σ c ∉ S)]
    congr 1
    refine Finset.sum_nbij σ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro c hc
      simp only [hP, hM, mem_filter, mem_erase, not_not] at hc ⊢
      refine ⟨hc.2, ?_, hσ.mapsTo hc.1.1⟩
      intro h
      exact hc.1.2 (hσ.injOn hc.2 hc.1.1 h.symm)
    · intro a ha b hb h
      simp only [coe_filter, hP, mem_filter] at ha hb
      exact hσ.injOn ha.1.1 hb.1.1 h
    · intro d hd
      simp only [coe_filter, hM, mem_erase] at hd
      obtain ⟨c, hc, rfl⟩ := hσ.surjOn hd.2.2
      refine ⟨c, ?_, rfl⟩
      simp only [coe_filter, hP, mem_filter, not_not]
      refine ⟨⟨hc, fun h => hd.2.1 ?_⟩, hd.1⟩
      rw [h, h]
  have hi3 : ∑ e ∈ L, ℓ e ≤ ∑ c ∈ S, ℓ c + ∑ c ∈ P.filter (fun c => σ c ∉ S), ℓ (σ c) := by
    have hdisj : Disjoint S ((P.filter (fun c => σ c ∉ S)).image σ) := by
      rw [Finset.disjoint_right]
      intro x hx
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
      exact (mem_filter.1 hc).2
    have himg : ∑ c ∈ P.filter (fun c => σ c ∉ S), ℓ (σ c)
        = ∑ x ∈ (P.filter (fun c => σ c ∉ S)).image σ, ℓ x := by
      rw [Finset.sum_image]
      intro a ha b hb hab
      exact hσ.injOn (mem_filter.1 (mem_filter.1 ha).1).1 (mem_filter.1 (mem_filter.1 hb).1).1 hab
    rw [himg, ← Finset.sum_union hdisj]
    exact sum_le_sum_of_nonpos_supp hℓ0 hℓL
  have hiS : ∑ e ∈ L, ℓ e ≤ ∑ c ∈ S, ℓ c := sum_le_sum_of_nonpos_supp hℓ0 hℓL
  have hiT : ∑ e ∈ L, ℓ e ≤ ∑ c ∈ T, ℓ c := sum_le_sum_of_nonpos_supp hℓ0 hℓL
  -- the κ terms
  set N := P.filter (fun c => σ c ∉ S ∨ c ∉ T) with hN
  set Lk := P.filter (fun c => ¬(σ c ∉ S ∨ c ∉ T)) with hLk
  have hKd : ∑ c ∈ S, κ c (σ c) = ∑ c ∈ N, κ c (σ c) + ∑ c ∈ Lk, κ c (σ c) := by
    rw [hN, hLk, Finset.sum_filter_add_sum_filter_not, hP, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : σ c = c
    · simp [h, hκd]
    · simp [h]
  have hYκ : ∑ x ∈ L ×ˢ L, κ x.1 x.2 - ∑ c ∈ N, κ c (σ c) - ∑ c ∈ S, κ c (σ c)
      ≤ ∑ c ∈ S, ∑ d ∈ T with d ≠ σ c, κ c d := by
    have h1 : ∀ c ∈ S, ∑ d ∈ T with d ≠ σ c, κ c d = ∑ d ∈ T, κ c d - κ c (σ c) := by
      intro c hc
      rw [Finset.filter_ne', Finset.sum_erase_eq_sub (hσ.mapsTo hc)]
    have h2 : ∑ c ∈ S, ∑ d ∈ T, κ c d = ∑ x ∈ S ×ˢ T, κ x.1 x.2 :=
      (Finset.sum_product S T (fun x => κ x.1 x.2)).symm
    have h3 : ∑ c ∈ N, κ c (σ c) = ∑ x ∈ N.image (fun c => (σ c, c)), κ x.1 x.2 := by
      rw [Finset.sum_image (fun a _ b _ h => (Prod.ext_iff.1 h).2)]
      exact Finset.sum_congr rfl fun c _ => hκs _ _
    have hdisj : Disjoint (S ×ˢ T) (N.image (fun c => (σ c, c))) := by
      rw [Finset.disjoint_right]
      intro x hx hx'
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
      rw [hN, mem_filter] at hc
      rw [Finset.mem_product] at hx'
      rcases hc.2 with h | h
      · exact h hx'.1
      · exact h hx'.2
    have h4 : ∑ x ∈ L ×ˢ L, κ x.1 x.2
        ≤ ∑ x ∈ (S ×ˢ T) ∪ N.image (fun c => (σ c, c)), κ x.1 x.2 :=
      sum_le_sum_of_nonpos_supp (fun x => hκ0 x.1 x.2)
        (fun x hx => hκL x.1 x.2 (by rw [Finset.mem_product] at hx; tauto))
    rw [Finset.sum_union hdisj, ← h2, ← h3] at h4
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
    linarith
  have hKN : ∑ c ∈ N, κ c (σ c) ≤ 0 := Finset.sum_nonpos fun c _ => hκ0 c (σ c)
  -- the constant instance
  have hΛ : ∑ e ∈ L, ℓ e = ∑ e ∈ L, Real.log (1 - t e) := Finset.sum_congr rfl fun e _ => hℓ e
  have hAM1 := amgm_diag (by omega) hL htpos hsum
  rw [← hΛ] at hAM1
  have hrel : ∑ e ∈ L, ∑ e' ∈ L.erase e, Real.log (1 - t e - t e')
      = 2 * ((k : ℝ) - 1) * ∑ e ∈ L, ℓ e + ∑ x ∈ L ×ˢ L, κ x.1 x.2 := by
    have hin : ∀ e ∈ L, ∑ e' ∈ L.erase e, Real.log (1 - t e - t e')
        = ((k : ℝ) - 1) * ℓ e + (∑ e' ∈ L, ℓ e' - ℓ e) + ∑ e' ∈ L, κ e e' := by
      intro e he
      have h : ∀ e' ∈ L.erase e, Real.log (1 - t e - t e') = ℓ e + ℓ e' + κ e e' := by
        intro e' he'
        have hne : e ≠ e' := (Finset.ne_of_mem_erase he').symm
        rw [hκ, ite_eq_right hne]; ring
      rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_erase_of_mem he, hL, Finset.sum_erase_eq_sub he,
        Finset.sum_erase_eq_sub he, hκd, nsmul_eq_mul, Nat.cast_sub (by omega)]
      simp
    rw [Finset.sum_congr rfl hin, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, hL, ← Finset.mul_sum, nsmul_eq_mul,
      Finset.sum_product L L (fun x => κ x.1 x.2)]
    ring
  -- the moved common colours in `L`
  set A := M.filter (fun c => c ∈ L) with hA
  set B := A.filter (fun c => σ c ∈ A) with hB
  have hMA : ∑ c ∈ M, ℓ c = ∑ c ∈ A, ℓ c := by
    rw [hA]
    exact (Finset.sum_filter_of_ne fun x _ h => by
      by_contra hx; exact h (hℓL x hx)).symm
  have hmemA : ∀ c, c ∈ A ↔ c ∈ S ∧ c ≠ σ c ∧ c ∈ T ∧ c ∈ L := by
    intro c; simp only [hA, hM, mem_filter, mem_erase]; tauto
  have hLkB : ∑ c ∈ Lk, κ c (σ c) = ∑ c ∈ B, κ c (σ c) := by
    refine (Finset.sum_subset ?_ ?_).symm
    · intro c hc
      rw [hB, mem_filter, hmemA, hmemA] at hc
      simp only [hLk, hP, mem_filter, not_or, not_not]
      exact ⟨⟨hc.1.1, Ne.symm hc.1.2.1⟩, hc.2.1, hc.1.2.2.1⟩
    · intro c hc hcB
      simp only [hLk, hP, mem_filter, not_or, not_not] at hc
      by_cases hin : c ∈ L ∧ σ c ∈ L
      · exfalso; apply hcB
        rw [hB, mem_filter, hmemA, hmemA]
        refine ⟨⟨hc.1.1, Ne.symm hc.1.2, hc.2.2, hin.1⟩, hc.2.1, fun h => hc.1.2 ?_,
          hσ.mapsTo hc.1.1, hin.2⟩
        exact hσ.injOn hc.2.1 hc.1.1 h.symm
      · exact hκL _ _ (by tauto)
  -- the cost
  have hR2 : R ≤ 2 := by linarith
  obtain ⟨Γs, Γd, hAM1', hAM2, hcost⟩ : ∃ Γs Γd : ℝ,
      (k : ℝ) * Real.log ((k : ℝ) - 1) + ∑ e ∈ L, Real.log (t e) + Γd ≤ ∑ e ∈ L, ℓ e ∧
      (k : ℝ) * ((k : ℝ) - 1) * Real.log ((k : ℝ) - 2)
      + ((k : ℝ) - 1) * ∑ e ∈ L, Real.log (t e) + Γs
        ≤ 2 * ((k : ℝ) - 1) * ∑ e ∈ L, ℓ e + ∑ x ∈ L ×ˢ L, κ x.1 x.2 ∧
      (R - 1) * (-∑ c ∈ M, ℓ c - ∑ c ∈ Lk, κ c (σ c))
        ≤ ((k : ℝ) - 1) * (∑ c ∈ S, ℓ c + ∑ c ∈ T, ℓ c - 2 * ∑ e ∈ L, ℓ e) + Γs + R * Γd := by
    have hMn : ∑ c ∈ M, ℓ c ≤ 0 := Finset.sum_nonpos fun c _ => hℓ0 c
    have hLkn : ∑ c ∈ Lk, κ c (σ c) ≤ 0 := Finset.sum_nonpos fun c _ => hκ0 c (σ c)
    by_cases hcase : R ≤ 1 ∨ A = ∅
    · refine ⟨0, 0, by linarith, ?_, ?_⟩
      · have := amgm_off (by omega) hL htpos hsum
        rw [hrel] at this; linarith
      · have h1 : 0 ≤ ((k : ℝ) - 1) * (∑ c ∈ S, ℓ c + ∑ c ∈ T, ℓ c - 2 * ∑ e ∈ L, ℓ e) :=
          mul_nonneg (by linarith) (by linarith)
        rcases hcase with h | h
        · have := mul_le_mul_of_nonneg_right (show R - 1 ≤ 0 by linarith)
            (show 0 ≤ -∑ c ∈ M, ℓ c - ∑ c ∈ Lk, κ c (σ c) by linarith)
          linarith
        · have hB0 : B = ∅ := by rw [hB, h]; rfl
          rw [hMA, hLkB, h, hB0]; simp; linarith
    push Not at hcase
    obtain ⟨hR1, hAne⟩ := hcase
    obtain ⟨c₀, hc₀⟩ := hAne
    rw [hmemA] at hc₀
    -- `S ≠ T`
    have hST : S ≠ T := by
      intro hST
      subst hST
      exact hc₀.2.1 (chainType_self hσ hch hc₀.1).symm
    have hcardI : (S ∩ T).card ≤ k - 1 := by
      by_contra h
      push Not at h
      have h1 : S ∩ T = S := Finset.eq_of_subset_of_card_le inter_subset_left (by omega)
      have h2 : S ∩ T = T := Finset.eq_of_subset_of_card_le inter_subset_right (by omega)
      exact hST (h1.symm.trans h2)
    obtain ⟨z, hzL, hz⟩ : ∃ z ∈ L, z ∉ S ∩ T := by
      by_contra h
      push Not at h
      have := card_le_card (show L ⊆ S ∩ T from h)
      omega
    have hAsub : A ⊆ L.erase z := by
      intro c hc
      rw [hmemA] at hc
      rw [mem_erase]
      exact ⟨fun h => hz (h ▸ mem_inter.2 ⟨hc.1, hc.2.2.1⟩), hc.2.2.2⟩
    have hAk : A.card ≤ k - 1 := by
      have : A ⊆ S ∩ T := fun c hc => by
        rw [hmemA] at hc; exact mem_inter.2 ⟨hc.1, hc.2.2.1⟩
      exact (card_le_card this).trans hcardI
    have hinj : Set.InjOn σ (A : Set ℕ) := hσ.injOn.mono fun c hc => by
      rw [mem_coe, hmemA] at hc; exact hc.1
    have hne : ∀ c ∈ A, σ c ≠ c := fun c hc => by rw [hmemA] at hc; exact Ne.symm hc.2.1
    have hΓ0 : 0 ≤ ∑ c ∈ A, Gam (t c) (t z) := Finset.sum_nonneg fun c hc =>
      gam_nonneg (htpos c (mem_of_mem_erase (hAsub hc))) (htpos z hzL)
    refine ⟨∑ c ∈ A, Gam (t c) (t z), (∑ c ∈ A, Gam (t c) (t z)) / ((k : ℝ) - 1), ?_, ?_, ?_⟩
    · have := diag_star_slack hk hL htpos hsum hzL hAsub
      rw [← hΛ] at this; exact this
    · have := star_slack hk hL htpos hsum hzL hAsub
      rw [hrel] at this; linarith
    · have hc : (R - 1) * (∑ c ∈ A, -Real.log (1 - t c) + ∑ c ∈ A with σ c ∈ A,
          -(Real.log (1 - t c - t (σ c)) - Real.log (1 - t c) - Real.log (1 - t (σ c))))
          ≤ ((k : ℝ) - 1) * (-Real.log (1 - t z)) + ∑ c ∈ A, Gam (t c) (t z)
            + R * ((∑ c ∈ A, Gam (t c) (t z)) / ((k : ℝ) - 1)) := by
        have hd0 : 0 ≤ R * ((∑ c ∈ A, Gam (t c) (t z)) / ((k : ℝ) - 1)) :=
          mul_nonneg hR0 (div_nonneg hΓ0 (by linarith))
        rcases le_or_gt R (6 / 5) with h6 | h6
        · have := ch1_cost hk hL htpos hsum (r := R - 1) (by linarith) (by linarith) hzL hAsub
            hAk hinj hne
          linarith
        · have := ch1_cost_plus hk hL htpos hsum (r := R - 1) (by linarith) (by linarith) hzL
            hAsub hAk hinj hne
          rw [← Finset.mul_sum] at this
          have hk9' : (k : ℝ) ≤ 9 := by exact_mod_cast hk9
          have hq : 3 / 20 ≤ R / ((k : ℝ) - 1) := by
            rw [le_div_iff₀ (by linarith)]; nlinarith
          have e : R * ((∑ c ∈ A, Gam (t c) (t z)) / ((k : ℝ) - 1))
              = (∑ c ∈ A, Gam (t c) (t z)) * (R / ((k : ℝ) - 1)) := by ring
          nlinarith [mul_le_mul_of_nonneg_left hq hΓ0]
      have e1 : ∑ c ∈ A, -Real.log (1 - t c) = -∑ c ∈ M, ℓ c := by
        rw [hMA, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun c _ => by rw [hℓ]
      have e2 : ∑ c ∈ B, -(Real.log (1 - t c - t (σ c)) - Real.log (1 - t c)
          - Real.log (1 - t (σ c))) = -∑ c ∈ Lk, κ c (σ c) := by
        rw [hLkB, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun c hcB => ?_
        rw [hB, mem_filter] at hcB
        rw [hκ, ite_eq_right (Ne.symm (hne c hcB.1)), hℓ, hℓ]
      rw [e1, e2] at hc
      have hz' : ∑ c ∈ S, ℓ c + ∑ c ∈ T, ℓ c - 2 * ∑ e ∈ L, ℓ e ≥ -ℓ z := by
        rcases not_and_or.1 (fun h => hz (mem_inter.2 h)) with h | h
        · have := sum_le_sum_of_nonpos_supp (A := insert z S) hℓ0 hℓL
          rw [Finset.sum_insert h] at this; linarith
        · have := sum_le_sum_of_nonpos_supp (A := insert z T) hℓ0 hℓL
          rw [Finset.sum_insert h] at this; linarith
      have := mul_le_mul_of_nonneg_left hz' (show (0 : ℝ) ≤ (k : ℝ) - 1 by linarith)
      rw [hℓ z] at this
      linarith
  rw [hKd] at hYκ
  rw [hX, hY, hPsplit, hKd]
  exact ch1_combine_plus hR0 hR2 hAM1' hAM2 hi3 hYκ hKN (by linarith [hcost])

/-- **Chain-type SI for a one-vertex strip**, all positive weights, `4 ≤ k ≤ 9`. -/
theorem ch1_extended_plus {k : ℕ} (hk : 4 ≤ k) (hk9 : k ≤ 9) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R ≤ 131 / 100)
    {S T L : Finset ℕ} (hS : S.card = k) (hT : T.card = k) (hL : L.card = k)
    (σ : ℕ → ℕ) (hσ : Set.BijOn σ (S : Set ℕ) (T : Set ℕ)) (hch : ChainType S T σ)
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
  have hcore := ch1_core_plus hk hk9 hR0 hR hS hT hL σ hσ hch ht0 htpos hsum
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

/-- **Lemma CH1⁺**: chain-type SI on the one-vertex strip, `4 ≤ k ≤ 9`, `0 < R ≤ 131/100`. -/
theorem chainSI_plus {k : ℕ} (hk : 4 ≤ k) (hk9 : k ≤ 9) {R : ℝ} (hR0 : 0 < R)
    (hR : R ≤ 131 / 100) : ChainSI k 0 R := by
  intro S T hS hT σ hσ hch L ω hL hω
  unfold SI
  rw [pD_zero, pA_zero, pathW_zero, Fin.prod_univ_one, lamA]
  exact ch1_extended_plus hk hk9 hR0.le hR hS hT (hL 0) σ hσ hch (hω 0)

/-- **Theorem CH₁ for `k = 9`**: `CH1Hyp 9 (ρ² (1 + ε₀))`. -/
theorem ch1Hyp_nine : CH1Hyp 9 (rho 9 ^ 2 * (1 + eps0 9)) := by
  intro R hR0 hR
  exact chainSI_plus (by norm_num) le_rfl hR0 (hR.trans (by norm_num [rho, eps0]))

end Outerplanar.Wecc
