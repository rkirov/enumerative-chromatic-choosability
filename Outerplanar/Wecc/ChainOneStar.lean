/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.ChainOnePB
import Outerplanar.Wecc.StripOneAux

/-!
# The star slack of the second AM–GM (Lemma S\*)

For weights `t > 0` on a list `L` of `k ≥ 4` colours with sum `1`, the second AM–GM of the
constant instance,
`Σ_{e ≠ e'} log (1 - t_e - t_e') ≥ k (k-1) log (k-2) + (k-1) Σ_e log t_e`, has slack at least
`Σ_{c ∈ A} Γ(t_c, t_z)` for every `z ∈ L` and `A ⊆ L ∖ {z}` (`star_slack`).

Proof: the slack is `(1/(k-2)) Σ_{e ≠ e'} s_{ee'}`, `s_{ee'}` the AM–GM slack of the `k - 2`
numbers `t_x`, `x ∉ {e, e'}`; replacing `t_c`, `t_z` by their mean raises `Σ log` by `Γ(t_c, t_z)`
(`gam_amgm`), so `s_{ee'} ≥ Γ(t_c, t_z)`; average over the at most `k - 3` such `c`, and count:
each `c` is avoided, together with `z`, by `(k-2)(k-3)` ordered pairs.

## Provenance

`ai_research_notes/k24free/FABLE_WHEELS.md`, §2.1 (Lemma S\*), refereed in
`ai_research_notes/k24free/REFEREE_WHEELS.md`.

Formalized by Claude.
-/

namespace Outerplanar.Wecc

open Finset

/-- AM–GM with one pair replaced by its mean. -/
theorem gam_amgm {F : Finset ℕ} {t : ℕ → ℝ} (ht : ∀ x ∈ F, 0 < t x) {c z : ℕ} (hc : c ∈ F)
    (hz : z ∈ F) (hcz : c ≠ z) :
    (F.card : ℝ) * Real.log F.card + ∑ x ∈ F, Real.log (t x) + Gam (t c) (t z)
      ≤ F.card * Real.log (∑ x ∈ F, t x) := by
  set m := (t c + t z) / 2 with hm
  have hm0 : 0 < m := by have := ht c hc; have := ht z hz; positivity
  set t' : ℕ → ℝ := fun x => if x = c ∨ x = z then m else t x with ht'
  have ht'pos : ∀ x ∈ F, 0 < t' x := fun x hx => by
    simp only [ht']; split_ifs
    · exact hm0
    · exact ht x hx
  have hsplit : ∀ g : ℝ → ℝ, ∀ x,
      g (t' x) = g (t x) + (if x = c then g m - g (t c) else 0)
        + (if x = z then g m - g (t z) else 0) := by
    intro g x
    by_cases h1 : x = c
    · subst h1; simp [ht', hcz]
    · by_cases h2 : x = z
      · subst h2; simp [ht', h1]
      · simp [ht', h1, h2]
  have hs1 : ∑ x ∈ F, t' x = ∑ x ∈ F, t x := by
    have e1 : ∀ x, t' x = t x + (if x = c then m - t c else 0) + (if x = z then m - t z else 0) :=
      fun x => by simpa only [id] using hsplit id x
    rw [Finset.sum_congr rfl (fun x _ => e1 x)]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', hc, hz, ite_true]
    rw [hm]; ring
  have hs2 : ∑ x ∈ F, Real.log (t' x) = ∑ x ∈ F, Real.log (t x) + Gam (t c) (t z) := by
    rw [Finset.sum_congr rfl (fun x _ => hsplit Real.log x)]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', hc, hz, ite_true]
    unfold Gam; ring
  have h := amgm_log ⟨c, hc⟩ ht'pos
  rw [hs1, hs2] at h
  linarith

theorem sum_erase_offDiag (L : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ e ∈ L, ∑ e' ∈ L.erase e, f e e' = ∑ p ∈ L.offDiag, f p.1 p.2 := by
  have h : L.offDiag = (L ×ˢ L).filter (fun p => p.1 ≠ p.2) := by
    ext p; simp [mem_offDiag, and_assoc]
  rw [h, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.filter_ne, Finset.sum_filter]

/-- **The star slack** (Lemma S\*). -/
theorem star_slack {L : Finset ℕ} {k : ℕ} (hk : 4 ≤ k) (hL : L.card = k) {t : ℕ → ℝ}
    (htpos : ∀ e ∈ L, 0 < t e) (hsum : ∑ e ∈ L, t e = 1) {z : ℕ} (hz : z ∈ L)
    {A : Finset ℕ} (hA : A ⊆ L.erase z) :
    (k : ℝ) * ((k : ℝ) - 1) * Real.log ((k : ℝ) - 2) + ((k : ℝ) - 1) * ∑ e ∈ L, Real.log (t e)
      + ∑ c ∈ A, Gam (t c) (t z)
      ≤ ∑ e ∈ L, ∑ e' ∈ L.erase e, Real.log (1 - t e - t e') := by
  set G := ∑ e ∈ L, Real.log (t e) with hG
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  -- the slack of one pair
  set s : ℕ → ℕ → ℝ := fun e e' => ((k : ℝ) - 2) * Real.log (1 - t e - t e')
    - ((k : ℝ) - 2) * Real.log ((k : ℝ) - 2) - (G - Real.log (t e) - Real.log (t e')) with hs
  set P : ℕ → ℕ → ℕ → Prop := fun c e e' => c ≠ e ∧ c ≠ e' ∧ z ≠ e ∧ z ≠ e' with hP
  have hpair : ∀ e ∈ L, ∀ e' ∈ L.erase e,
      0 ≤ s e e' ∧ ∀ c ∈ A, P c e e' → Gam (t c) (t z) ≤ s e e' := by
    intro e he e' he'
    set F := (L.erase e).erase e' with hF
    have hc : ((F.card : ℕ) : ℝ) = k - 2 := by
      rw [hF, card_erase_of_mem he', card_erase_of_mem he, hL, Nat.cast_sub (by omega),
        Nat.cast_sub (by omega)]
      simp; ring
    have hFsum : ∑ x ∈ F, t x = 1 - t e - t e' := by
      rw [hF, Finset.sum_erase_eq_sub he', Finset.sum_erase_eq_sub he, hsum]
    have hFlog : ∑ x ∈ F, Real.log (t x) = G - Real.log (t e) - Real.log (t e') := by
      rw [hF, Finset.sum_erase_eq_sub he', Finset.sum_erase_eq_sub he]
    have htF : ∀ x ∈ F, 0 < t x := fun x hx =>
      htpos x (mem_of_mem_erase (mem_of_mem_erase hx))
    have hne : F.Nonempty := by
      rw [← Finset.card_pos, hF, card_erase_of_mem he', card_erase_of_mem he, hL]; omega
    refine ⟨?_, fun c hcA hPc => ?_⟩
    · have h1 := amgm_log hne htF
      rw [hc, hFsum, hFlog] at h1
      simp only [hs]; linarith
    · obtain ⟨h1, h2, h3, h4⟩ := hPc
      have hcL : c ∈ L := mem_of_mem_erase (hA hcA)
      have hcz : c ≠ z := ne_of_mem_erase (hA hcA)
      have hcF : c ∈ F := by rw [hF]; simp [h1, h2, hcL]
      have hzF : z ∈ F := by rw [hF]; simp [h3, h4, hz]
      have h5 := gam_amgm htF hcF hzF hcz
      rw [hc, hFsum, hFlog] at h5
      simp only [hs]; linarith
  -- averaging over `c`
  have havg : ∀ e ∈ L, ∀ e' ∈ L.erase e,
      ∑ c ∈ A, (if P c e e' then Gam (t c) (t z) else 0) ≤ ((k : ℝ) - 3) * s e e' := by
    intro e he e' he'
    obtain ⟨hs0, hsc⟩ := hpair e he e' he'
    by_cases hze : z ≠ e ∧ z ≠ e'
    · rw [← Finset.sum_filter]
      have hsub : A.filter (fun c => P c e e') ⊆ ((L.erase e).erase e').erase z := by
        intro c hc
        rw [mem_filter] at hc
        obtain ⟨hcA, h1, h2, _, _⟩ := hc
        have := hA hcA
        rw [mem_erase] at this
        simp only [mem_erase]
        exact ⟨this.1, h2, h1, this.2⟩
      have hcard : ((A.filter (fun c => P c e e')).card : ℝ) ≤ (k : ℝ) - 3 := by
        have h1 := card_le_card hsub
        have hzF : z ∈ (L.erase e).erase e' := by
          simp only [mem_erase]; exact ⟨hze.2, hze.1, hz⟩
        rw [card_erase_of_mem hzF, card_erase_of_mem he', card_erase_of_mem he, hL] at h1
        have h2 : ((A.filter (fun c => P c e e')).card : ℝ) ≤ ((k - 1 - 1 - 1 : ℕ) : ℝ) := by
          exact_mod_cast h1
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h2
        simp only [Nat.cast_one] at h2
        linarith
      have h1 := Finset.sum_le_card_nsmul (A.filter (fun c => P c e e'))
        (fun c => Gam (t c) (t z)) (s e e') (fun c hc => hsc c (mem_filter.1 hc).1
          (mem_filter.1 hc).2)
      rw [nsmul_eq_mul] at h1
      have h2 := mul_le_mul_of_nonneg_right hcard hs0
      linarith
    · have : ∀ c ∈ A, (if P c e e' then Gam (t c) (t z) else 0) = 0 := fun c _ => by
        rw [ite_eq_right]; intro hPc; exact absurd ⟨hPc.2.2.1, hPc.2.2.2⟩ hze
      rw [Finset.sum_congr rfl this, Finset.sum_const_zero]
      exact mul_nonneg (by linarith) hs0
  -- counting
  have hcount : ∀ c ∈ A, ∑ e ∈ L, ∑ e' ∈ L.erase e, (if P c e e' then Gam (t c) (t z) else 0)
      = ((k : ℝ) - 2) * ((k : ℝ) - 3) * Gam (t c) (t z) := by
    intro c hcA
    have hcL : c ∈ L := mem_of_mem_erase (hA hcA)
    have hcz : c ≠ z := ne_of_mem_erase (hA hcA)
    rw [sum_erase_offDiag L (fun e e' => if P c e e' then Gam (t c) (t z) else 0),
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfilt : L.offDiag.filter (fun p => P c p.1 p.2) = ((L.erase c).erase z).offDiag := by
      ext ⟨e, e'⟩
      simp only [mem_filter, mem_offDiag, mem_erase, hP]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩
        exact ⟨⟨Ne.symm h6, Ne.symm h4, h1⟩, ⟨Ne.symm h7, Ne.symm h5, h2⟩, h3⟩
      · rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h7⟩
        exact ⟨⟨h3, h6, h7⟩, Ne.symm h2, Ne.symm h5, Ne.symm h1, Ne.symm h4⟩
    have hzc : z ∈ L.erase c := by simp [Ne.symm hcz, hz]
    rw [hfilt, offDiag_card, card_erase_of_mem hzc, card_erase_of_mem hcL, hL]
    have h3 : 3 ≤ k := by omega
    push_cast [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_sub (show 1 ≤ k - 1 by omega),
      Nat.cast_mul, Nat.cast_sub (show k - 1 - 1 ≤ (k - 1 - 1) * (k - 1 - 1) by nlinarith)]
    ring
  have hlhs : ∑ e ∈ L, ∑ e' ∈ L.erase e, ∑ c ∈ A, (if P c e e' then Gam (t c) (t z) else 0)
      = ((k : ℝ) - 2) * ((k : ℝ) - 3) * ∑ c ∈ A, Gam (t c) (t z) := by
    rw [sum_erase_offDiag L (fun e e' => ∑ c ∈ A, if P c e e' then Gam (t c) (t z) else 0),
      Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [← hcount c hc, sum_erase_offDiag L (fun e e' => if P c e e' then Gam (t c) (t z) else 0)]
  have hrhs : ∑ e ∈ L, ∑ e' ∈ L.erase e, s e e'
      = ((k : ℝ) - 2) * ∑ e ∈ L, ∑ e' ∈ L.erase e, Real.log (1 - t e - t e')
        - (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * Real.log ((k : ℝ) - 2)
        - ((k : ℝ) - 1) * ((k : ℝ) - 2) * G := by
    have hin : ∀ e ∈ L, ∑ e' ∈ L.erase e, s e e'
        = ((k : ℝ) - 2) * ∑ e' ∈ L.erase e, Real.log (1 - t e - t e')
          - ((k : ℝ) - 1) * (((k : ℝ) - 2) * Real.log ((k : ℝ) - 2))
          - (((k : ℝ) - 2) * G - ((k : ℝ) - 2) * Real.log (t e)) := by
      intro e he
      have hc : ((L.erase e).card : ℝ) = k - 1 := by
        rw [card_erase_of_mem he, hL, Nat.cast_sub (by omega)]; simp
      have a1 : ∑ e' ∈ L.erase e, Real.log (t e') = G - Real.log (t e) := by
        rw [Finset.sum_erase_eq_sub he]
      simp only [hs, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hc, a1,
        Finset.mul_sum]
      ring
    rw [Finset.sum_congr rfl hin]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hL, ← Finset.mul_sum, ← hG]
    ring
  have hall := Finset.sum_le_sum fun e he => Finset.sum_le_sum fun e' he' => havg e he e' he'
  simp only [← Finset.mul_sum] at hall
  rw [hlhs, hrhs] at hall
  have hpos : 0 < ((k : ℝ) - 2) * ((k : ℝ) - 3) := by nlinarith
  have key : ((k : ℝ) - 2) * ((k : ℝ) - 3) * (∑ c ∈ A, Gam (t c) (t z)
      + ((k : ℝ) * ((k : ℝ) - 1) * Real.log ((k : ℝ) - 2) + ((k : ℝ) - 1) * G))
      ≤ ((k : ℝ) - 2) * ((k : ℝ) - 3)
        * ∑ e ∈ L, ∑ e' ∈ L.erase e, Real.log (1 - t e - t e') := by
    nlinarith
  have := le_of_mul_le_mul_left key hpos
  linarith

end Outerplanar.Wecc
