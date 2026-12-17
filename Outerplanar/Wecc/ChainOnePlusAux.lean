/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.ChainOneCore
import Outerplanar.Wecc.ChainOnePBPlus

/-!
# Lemma CH1⁺: the diagonal star slack and the cost with `γ = 23/20`

* `diag_star_slack` — the slack of the diagonal arithmetic–geometric mean inequality:
  `k log (k-1) + Σ log t + (1/(k-1)) Σ_{c ∈ A} Γ(t_c, t_z) ≤ Σ log (1 - t_e)`, `A ⊆ L ∖ {z}`;
* `ch1_cost_plus` — `ch1_cost` with `r ≤ 31/100`, paid by `(k-1)|ℓ_z| + (23/20) Σ_A Γ(t_c, t_z)`
  (via (PB3D_γ), `pb3d_plus`);
* `ch1_combine_plus` — the final linear combination with the diagonal slack.

## Provenance

`ai_research_notes/k24free/FABLE_WHEELS.md`, §2.1, Lemma CH1⁺ (the star argument of Lemma S\*
applied to `S_D`), refereed in `REFEREE_WHEELS.md`.

Formalized by Claude.
-/

namespace Outerplanar.Wecc

open Finset

/-- **The diagonal star slack.** -/
theorem diag_star_slack {L : Finset ℕ} {k : ℕ} (hk : 4 ≤ k) (hL : L.card = k) {t : ℕ → ℝ}
    (htpos : ∀ e ∈ L, 0 < t e) (hsum : ∑ e ∈ L, t e = 1) {z : ℕ} (hz : z ∈ L)
    {A : Finset ℕ} (hA : A ⊆ L.erase z) :
    (k : ℝ) * Real.log ((k : ℝ) - 1) + ∑ e ∈ L, Real.log (t e)
      + (∑ c ∈ A, Gam (t c) (t z)) / ((k : ℝ) - 1)
      ≤ ∑ e ∈ L, Real.log (1 - t e) := by
  set G := ∑ e ∈ L, Real.log (t e) with hG
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  set s : ℕ → ℝ := fun e => ((k : ℝ) - 1) * Real.log (1 - t e)
    - ((k : ℝ) - 1) * Real.log ((k : ℝ) - 1) - (G - Real.log (t e)) with hs
  have hone : ∀ e ∈ L, 0 ≤ s e ∧ ∀ c ∈ A, c ≠ e → z ≠ e → Gam (t c) (t z) ≤ s e := by
    intro e he
    set F := L.erase e with hF
    have hc : ((F.card : ℕ) : ℝ) = k - 1 := by
      rw [hF, card_erase_of_mem he, hL, Nat.cast_sub (by omega)]; simp
    have hFsum : ∑ x ∈ F, t x = 1 - t e := by rw [hF, Finset.sum_erase_eq_sub he, hsum]
    have hFlog : ∑ x ∈ F, Real.log (t x) = G - Real.log (t e) := by
      rw [hF, Finset.sum_erase_eq_sub he]
    have htF : ∀ x ∈ F, 0 < t x := fun x hx => htpos x (mem_of_mem_erase hx)
    have hne : F.Nonempty := by rw [← Finset.card_pos, hF, card_erase_of_mem he, hL]; omega
    refine ⟨?_, fun c hcA hce hze => ?_⟩
    · have h1 := amgm_log hne htF
      rw [hc, hFsum, hFlog] at h1
      simp only [hs]; linarith
    · have hcL : c ∈ L := mem_of_mem_erase (hA hcA)
      have hcz : c ≠ z := ne_of_mem_erase (hA hcA)
      have hcF : c ∈ F := by rw [hF]; simp [hce, hcL]
      have hzF : z ∈ F := by rw [hF]; simp [hze, hz]
      have h5 := gam_amgm htF hcF hzF hcz
      rw [hc, hFsum, hFlog] at h5
      simp only [hs]; linarith
  -- averaging over `c`
  have havg : ∀ e ∈ L, ∑ c ∈ A, (if c ≠ e ∧ z ≠ e then Gam (t c) (t z) else 0)
      ≤ ((k : ℝ) - 2) * s e := by
    intro e he
    obtain ⟨hs0, hsc⟩ := hone e he
    by_cases hze : z ≠ e
    · have h0 : ∀ c ∈ A, (if c ≠ e ∧ z ≠ e then Gam (t c) (t z) else 0)
          = if c ≠ e then Gam (t c) (t z) else 0 := fun c _ => by simp [hze]
      rw [Finset.sum_congr rfl h0, ← Finset.sum_filter]
      have hsub : A.filter (fun c => c ≠ e) ⊆ (L.erase e).erase z := by
        intro c hc
        rw [mem_filter] at hc
        have := hA hc.1
        rw [mem_erase] at this
        simp only [mem_erase]
        exact ⟨this.1, hc.2, this.2⟩
      have hcard : ((A.filter (fun c => c ≠ e)).card : ℝ) ≤ (k : ℝ) - 2 := by
        have h1 := card_le_card hsub
        have hzF : z ∈ L.erase e := by simp only [mem_erase]; exact ⟨hze, hz⟩
        rw [card_erase_of_mem hzF, card_erase_of_mem he, hL] at h1
        have h2 : ((A.filter (fun c => c ≠ e)).card : ℝ) ≤ ((k - 1 - 1 : ℕ) : ℝ) := by
          exact_mod_cast h1
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h2
        simp only [Nat.cast_one] at h2
        linarith
      have h1 := Finset.sum_le_card_nsmul (A.filter (fun c => c ≠ e))
        (fun c => Gam (t c) (t z)) (s e) (fun c hc => hsc c (mem_filter.1 hc).1
          (mem_filter.1 hc).2 hze)
      rw [nsmul_eq_mul] at h1
      have h2 := mul_le_mul_of_nonneg_right hcard hs0
      linarith
    · have : ∀ c ∈ A, (if c ≠ e ∧ z ≠ e then Gam (t c) (t z) else 0) = 0 := fun c _ => by
        rw [ite_eq_right]; intro h; exact absurd h.2 hze
      rw [Finset.sum_congr rfl this, Finset.sum_const_zero]
      exact mul_nonneg (by linarith) hs0
  -- counting
  have hcount : ∀ c ∈ A, ∑ e ∈ L, (if c ≠ e ∧ z ≠ e then Gam (t c) (t z) else 0)
      = ((k : ℝ) - 2) * Gam (t c) (t z) := by
    intro c hcA
    have hcL : c ∈ L := mem_of_mem_erase (hA hcA)
    have hcz : c ≠ z := ne_of_mem_erase (hA hcA)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfilt : L.filter (fun e => c ≠ e ∧ z ≠ e) = (L.erase c).erase z := by
      ext e
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨Ne.symm h3, Ne.symm h2, h1⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h3, Ne.symm h2, Ne.symm h1⟩
    have hzc : z ∈ L.erase c := by simp [Ne.symm hcz, hz]
    rw [hfilt, card_erase_of_mem hzc, card_erase_of_mem hcL, hL, Nat.cast_sub (by omega),
      Nat.cast_sub (by omega)]
    simp only [Nat.cast_one]
    ring
  have hlhs : ∑ e ∈ L, ∑ c ∈ A, (if c ≠ e ∧ z ≠ e then Gam (t c) (t z) else 0)
      = ((k : ℝ) - 2) * ∑ c ∈ A, Gam (t c) (t z) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl hcount
  have hrhs : ∑ e ∈ L, s e = ((k : ℝ) - 1) * ∑ e ∈ L, Real.log (1 - t e)
      - (k : ℝ) * ((k : ℝ) - 1) * Real.log ((k : ℝ) - 1) - ((k : ℝ) - 1) * G := by
    simp only [hs, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hL, ← Finset.mul_sum,
      ← hG]
    ring
  have hall := Finset.sum_le_sum havg
  rw [hlhs, ← Finset.mul_sum, hrhs] at hall
  have hk2 : 0 < (k : ℝ) - 2 := by linarith
  have key : ∑ c ∈ A, Gam (t c) (t z)
      ≤ ((k : ℝ) - 1) * ∑ e ∈ L, Real.log (1 - t e)
        - (k : ℝ) * ((k : ℝ) - 1) * Real.log ((k : ℝ) - 1) - ((k : ℝ) - 1) * G :=
    le_of_mul_le_mul_left hall hk2
  have hk1 : 0 < (k : ℝ) - 1 := by linarith
  have h3 : (∑ c ∈ A, Gam (t c) (t z)) / ((k : ℝ) - 1)
      ≤ ∑ e ∈ L, Real.log (1 - t e) - (k : ℝ) * Real.log ((k : ℝ) - 1) - G := by
    rw [div_le_iff₀ hk1]; linarith
  linarith

/-- **The links and the moved colours are paid** by `(k-1)|ℓ_z| + (23/20) Σ_A Γ(t_c, t_z)`,
for `r ≤ 31/100`. -/
theorem ch1_cost_plus {k : ℕ} (hk : 4 ≤ k) {L : Finset ℕ} (hL : L.card = k) {t : ℕ → ℝ}
    (htpos : ∀ e ∈ L, 0 < t e) (hsum : ∑ e ∈ L, t e = 1) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ 31 / 100) {z : ℕ} (hz : z ∈ L) {A : Finset ℕ} (hA : A ⊆ L.erase z)
    (hAk : A.card ≤ k - 1) {σ : ℕ → ℕ} (hσA : Set.InjOn σ (A : Set ℕ))
    (hσne : ∀ c ∈ A, σ c ≠ c) :
    r * (∑ c ∈ A, -Real.log (1 - t c) + ∑ c ∈ A with σ c ∈ A,
      -(Real.log (1 - t c - t (σ c)) - Real.log (1 - t c) - Real.log (1 - t (σ c))))
    ≤ ((k : ℝ) - 1) * (-Real.log (1 - t z)) + ∑ c ∈ A, 23 / 20 * Gam (t c) (t z) := by
  have hAL : ∀ c ∈ A, c ∈ L ∧ c ≠ z := fun c hc =>
    ⟨mem_of_mem_erase (hA hc), ne_of_mem_erase (hA hc)⟩
  have hk4 : 4 ≤ L.card := by omega
  have hz1 : 0 < 1 - t z := by
    obtain ⟨x, hx⟩ : ∃ x ∈ L, x ≠ z := by
      by_contra h; push Not at h
      have := card_le_card (show L ⊆ {z} from fun x hx => mem_singleton.2 (h x hx))
      simp at this; omega
    have := Finset.add_le_sum (fun i hi => (htpos i hi).le) hx.1 hz hx.2
    linarith [htpos x hx.1]
  have hlz : 0 ≤ -Real.log (1 - t z) := by
    have := Real.log_nonpos hz1.le (by linarith [htpos z hz]); linarith
  -- one colour
  set f : ℕ → ℝ := fun c =>
    -Real.log (1 - t z) + 23 / 20 * Gam (t c) (t z) - r * (-Real.log (1 - t c))
    with hf
  have hf0 : ∀ c ∈ A, 0 ≤ f c := by
    intro c hc
    obtain ⟨hcL, hcz⟩ := hAL c hc
    have h3 : t c + t z < 1 := by
      have := Finset.add_le_sum (fun i hi => (htpos i hi).le) hcL hz hcz
      obtain ⟨x, hxL, hx⟩ : ∃ x ∈ L, x ≠ c ∧ x ≠ z := by
        by_contra h; push Not at h
        have := card_le_card (show L ⊆ {c, z} from fun x hx => by
          by_cases h1 : x = c
          · simp [h1]
          · simp [h x hx h1])
        have := card_insert_le c ({z} : Finset ℕ)
        simp at this; omega
      have := three_lt_one hk4 htpos hsum hcL hz hxL hcz (Ne.symm hx.1) (Ne.symm hx.2)
      linarith [htpos x hxL]
    have hpb := pb_half (htpos c hcL) (htpos z hz) h3
    have hlc : 0 ≤ -Real.log (1 - t c) := by
      have := Real.log_nonpos (x := 1 - t c) (by linarith [htpos z hz]) (by linarith [htpos c hcL])
      linarith
    have := mul_le_mul_of_nonneg_right (show r ≤ 1 / 3 by linarith) hlc
    have := gam_nonneg (htpos c hcL) (htpos z hz)
    simp only [hf]; linarith
  -- one link
  set B := A.filter (fun c => σ c ∈ A) with hB
  have hlink : ∀ c ∈ B, r * (-(Real.log (1 - t c - t (σ c)) - Real.log (1 - t c)
      - Real.log (1 - t (σ c)))) ≤ f c / 2 + f (σ c) / 2 := by
    intro c hc
    rw [hB, mem_filter] at hc
    obtain ⟨hcL, hcz⟩ := hAL c hc.1
    obtain ⟨hdL, hdz⟩ := hAL (σ c) hc.2
    have h3 := three_lt_one hk4 htpos hsum hcL hdL hz (Ne.symm (hσne c hc.1)) hcz hdz
    have hp := pb3d_plus (htpos c hcL) (htpos (σ c) hdL) (htpos z hz) h3
    have hX : 0 ≤ -Real.log (1 - t c - t (σ c)) + Real.log (1 - t c) / 2
        + Real.log (1 - t (σ c)) / 2 := by
      have hc1 : 0 < 1 - t c - t (σ c) := by linarith [htpos z hz]
      have e1 := Real.log_le_log hc1 (show 1 - t c - t (σ c) ≤ 1 - t c by linarith [htpos _ hdL])
      have e2 := Real.log_le_log hc1 (show 1 - t c - t (σ c) ≤ 1 - t (σ c) by
        linarith [htpos _ hcL])
      linarith
    have hκ : 0 ≤ -(Real.log (1 - t c - t (σ c)) - Real.log (1 - t c)
        - Real.log (1 - t (σ c))) := by
      have hc1 : 0 < 1 - t c - t (σ c) := by linarith [htpos z hz]
      have := Real.log_le_log hc1 (show 1 - t c - t (σ c) ≤ (1 - t c) * (1 - t (σ c)) by
        nlinarith [htpos _ hcL, htpos _ hdL])
      have n1 : 1 - t c ≠ 0 := by linarith [htpos z hz, htpos _ hdL]
      have n2 : 1 - t (σ c) ≠ 0 := by linarith [htpos z hz, htpos _ hcL]
      rw [Real.log_mul n1 n2] at this
      linarith
    have m1 := mul_le_mul_of_nonneg_right hr hX
    have m2 := mul_le_mul_of_nonneg_left (show (0 : ℝ) ≤ -Real.log (1 - t c) / 2 +
      -Real.log (1 - t (σ c)) / 2 by
        have := Real.log_nonpos (x := 1 - t c) (by linarith [htpos z hz, htpos _ hdL])
          (by linarith [htpos _ hcL])
        have := Real.log_nonpos (x := 1 - t (σ c)) (by linarith [htpos z hz, htpos _ hcL])
          (by linarith [htpos _ hdL])
        linarith) hr0
    simp only [hf]
    nlinarith
  -- adding up
  have hs1 := Finset.sum_le_sum hlink
  rw [Finset.sum_add_distrib] at hs1
  have hB1 : ∑ c ∈ B, f c / 2 ≤ ∑ c ∈ A, f c / 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun c hc _ => by linarith [hf0 c hc])
  have hB2 : ∑ c ∈ B, f (σ c) / 2 ≤ ∑ c ∈ A, f c / 2 := by
    rw [← Finset.sum_image (f := fun c => f c / 2) (fun a ha b hb h =>
      hσA (mem_filter.1 ha).1 (mem_filter.1 hb).1 h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => by obtain ⟨c, hc, rfl⟩ := mem_image.1 hx; exact (mem_filter.1 hc).2)
      (fun c hc _ => by linarith [hf0 c hc])
  have hA2 : ∑ c ∈ A, f c / 2 + ∑ c ∈ A, f c / 2 = ∑ c ∈ A, f c := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun c _ => by ring
  have hfs : ∑ c ∈ A, f c
      = (A.card : ℝ) * (-Real.log (1 - t z)) + ∑ c ∈ A, 23 / 20 * Gam (t c) (t z)
      - r * ∑ c ∈ A, -Real.log (1 - t c) := by
    simp only [hf, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, Finset.mul_sum]
  have hcard : (A.card : ℝ) ≤ (k : ℝ) - 1 := by
    have : ((A.card : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hAk
    rw [Nat.cast_sub (by omega)] at this; simpa using this
  have := mul_le_mul_of_nonneg_right hcard hlz
  rw [mul_add, Finset.mul_sum (s := B)]
  linarith

/-- The final linear combination, with the diagonal slack `Γd`. -/
theorem ch1_combine_plus {R k Λ G K₀ SS ST Q1 Mℓ KN KL Yκ L1 L2 Γs Γd : ℝ} (hR0 : 0 ≤ R)
    (hR2 : R ≤ 2) (hAM1 : k * L1 + G + Γd ≤ Λ)
    (hAM2 : k * (k - 1) * L2 + (k - 1) * G + Γs ≤ 2 * (k - 1) * Λ + K₀)
    (hi3 : Λ ≤ SS + Q1) (hYκ : K₀ - KN - (KN + KL) ≤ Yκ) (hKN : KN ≤ 0)
    (hcost : (R - 1) * (-Mℓ - KL) ≤ (k - 1) * (SS + ST - 2 * Λ) + Γs + R * Γd) :
    R * k * L1 + k * (k - 1) * L2 + (R + k - 1) * G
      ≤ R * (SS + (Q1 + Mℓ) + (KN + KL)) + ((k - 1) * SS + (k - 1) * ST - Mℓ + Yκ) := by
  have h1 := mul_le_mul_of_nonneg_left hAM1 hR0
  have h2 := mul_le_mul_of_nonneg_left hi3 hR0
  have h3 : 0 ≤ (R - 2) * KN := mul_nonneg_of_nonpos_of_nonpos (by linarith) hKN
  nlinarith

end Outerplanar.Wecc
