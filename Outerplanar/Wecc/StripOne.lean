/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.StripOneAux

/-!
# The strip inequality for a one-vertex strip

A one-vertex strip is a path `x – z – y`. With the list `L` and the weights `ω` of `z`, its
profile on the hub colours `(c, d)` is `oneW L ω c d`, the total weight of the colours of `z`
that avoid both `c` and `d`.

Fix hub lists `S = L x`, `T = L y` and a bijection `τ : S → T` that is the identity on `S ∩ T`.
For `R ≥ 0` put `λ_A = 1 / (k (R + k - 1))` and `λ_D = R λ_A`; the matrix that is `λ_D` on the
pairs `(c, τ c)` and `λ_A` elsewhere has all row and column sums `1 / k`. The *strip inequality*
`SI_τ(R)` is

  `λ_D Σ_c log W(c, τ c) + λ_A Σ_{d ≠ τ c} log W(c, d)
     ≥ k λ_D log (k - 1) + k (k - 1) λ_A log (k - 2) + log (gmean L ω)`.

* `si_one_extended` — `SI_τ(R)` holds for a one-vertex strip when `k ≥ 3` and `R ≤ 2`, or `k ≥ 4` and
  `R ≤ 81 / 16`.
* `si_one_core` — the same for weights normalised to sum `1`, multiplied through by
  `k (R + k - 1)`. Proof: write `log (1 - t_c - t_d) = ℓ_c + ℓ_d + κ_cd` with `ℓ, κ ≤ 0`
  supported on `L`; compare with the constant instance `S = T = L` (two AM–GMs), losing only
  the exposed pairs `(p, τ p)`, which cost nothing for `R ≤ 2`; for `2 < R ≤ 81 / 16` interpolate
  between `R = 2` and `R = 81 / 16`, where pairs of mass `≤ 9/10` are paid by a polynomial
  inequality and the (at most one) heavier pair by the slack of the first AM–GM.

## Provenance

Paper proof: `ai_research_notes/k24free/FABLE_TWO_ROOT_IDEAS.md`, §5 (Lemma 2, Theorems 5a and
5b), refereed in `ai_research_notes/k24free/REFEREE_TWO_ROOT.md` (2026-11 AI research
collaboration on this repository).
-/

namespace Outerplanar.Wecc

open Finset

/-- The profile of a one-vertex strip: the weight of the colours of the middle vertex avoiding
both hub colours. -/
noncomputable def oneW (L : Finset ℕ) (ω : ℕ → ℝ) (c d : ℕ) : ℝ :=
  ∑ e ∈ L with e ≠ c ∧ e ≠ d, ω e

/-- The profile of a one-vertex strip, for weights summing to one and vanishing off the list. -/
theorem oneW_eq {L : Finset ℕ} {t : ℕ → ℝ} (ht0 : ∀ e, e ∉ L → t e = 0)
    (hsum : ∑ e ∈ L, t e = 1) (c d : ℕ) :
    oneW L t c d = 1 - t c - (if d = c then 0 else t d) := by
  unfold oneW
  rw [Finset.sum_filter]
  have hsel : ∀ a, ∑ e ∈ L, (if a = e then t e else 0) = t a := by
    intro a
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · rw [ht0 a h]
  by_cases hdc : d = c
  · subst hdc
    have h : ∀ e ∈ L, (if e ≠ d ∧ e ≠ d then t e else 0) = t e - (if d = e then t e else 0) := by
      intro e _
      by_cases h1 : d = e
      · subst h1; simp
      · simp [h1, Ne.symm h1]
    rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, hsel, hsum]
    simp
  · have h : ∀ e ∈ L, (if e ≠ c ∧ e ≠ d then t e else 0)
        = t e - (if c = e then t e else 0) - (if d = e then t e else 0) := by
      intro e _
      by_cases h1 : c = e
      · subst h1; simp [hdc]
      · by_cases h2 : d = e
        · subst h2; simp [h1]
        · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsel, hsel, hsum,
      ite_eq_right hdc]

theorem oneW_pos {L : Finset ℕ} (hL : 3 ≤ L.card) {t : ℕ → ℝ} (htpos : ∀ e ∈ L, 0 < t e)
    (c d : ℕ) : 0 < oneW L t c d := by
  unfold oneW
  apply Finset.sum_pos (fun e he => htpos e (mem_filter.1 he).1)
  have hsub : (L.erase c).erase d ⊆ L.filter (fun e => e ≠ c ∧ e ≠ d) := by
    intro e he
    simp only [mem_erase, mem_filter] at he ⊢
    exact ⟨he.2.2, he.2.1, he.1⟩
  apply Finset.Nonempty.mono hsub
  rw [← Finset.card_pos]
  have h1 := Finset.pred_card_le_card_erase (s := L) (a := c)
  have h2 := Finset.pred_card_le_card_erase (s := L.erase c) (a := d)
  omega

/-- The final linear combination. -/
theorem si_one_combine {R k L1 L2 G Λ K₀ SS ST A B D YY : ℝ}
    (hkR : (3 ≤ k ∧ R ≤ 2) ∨ (4 ≤ k ∧ R ≤ 81 / 16)) (hR : 0 ≤ R)
    (hYY : K₀ - D - D ≤ YY) (hSS : Λ ≤ SS + B) (hST : Λ ≤ ST + A)
    (hAM1 : k * L1 + G ≤ Λ) (hAM2 : k * (k - 1) * L2 + (k - 1) * G ≤ 2 * (k - 1) * Λ + K₀)
    (hA : A ≤ 0) (hB : B ≤ 0) (hD : D ≤ 0)
    (hHard : 4 ≤ k → 0 ≤ (81 / 16) * (Λ - k * L1 - G) + ((49 / 16) * D - (k - 1) * (A + B))) :
    R * k * L1 + k * (k - 1) * L2 + (R + k - 1) * G
      ≤ R * (SS + B + D) + ((k - 1) * SS + (k - 1) * ST + YY) := by
  have hk3 : 3 ≤ k := by rcases hkR with h | h <;> linarith
  have hRX : R * Λ ≤ R * (SS + B) := mul_le_mul_of_nonneg_left hSS hR
  have hk1 : (k - 1) * (2 * Λ - A - B) ≤ (k - 1) * (SS + ST) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  by_cases hR2 : R ≤ 2
  · have h1 : 0 ≤ R * (Λ - k * L1 - G) := mul_nonneg hR (by linarith)
    have h2 : 0 ≤ (R - 2) * D := mul_nonneg_of_nonpos_of_nonpos (by linarith) hD
    have h3 : 0 ≤ (k - 1) * (-(A + B)) := mul_nonneg (by linarith) (by linarith)
    linarith
  · have hk4 : 4 ≤ k ∧ R ≤ 81 / 16 := by
      rcases hkR with h | h
      · exact absurd h.2 hR2
      · exact h
    have h1 : 0 ≤ (81 / 16 - R) * (2 * (Λ - k * L1 - G) - (k - 1) * (A + B)) :=
      mul_nonneg (by linarith) (by nlinarith)
    have h2 : 0 ≤ (R - 2) * ((81 / 16) * (Λ - k * L1 - G) + ((49 / 16) * D - (k - 1) * (A + B))) :=
      mul_nonneg (by linarith) (hHard hk4.1)
    linarith

/-- **The strip inequality for a one-vertex strip**, for normalised weights `t`
(`Σ_L t = 1`, `t = 0` off `L`), multiplied through by `k (R + k - 1)`. -/
theorem si_one_core {k : ℕ} {R : ℝ} (hkR : (3 ≤ k ∧ R ≤ 2) ∨ (4 ≤ k ∧ R ≤ 81 / 16)) (hR : 0 ≤ R)
    {S T L : Finset ℕ} (hT : T.card = k) (hL : L.card = k)
    (τ : ℕ → ℕ) (hτ : Set.BijOn τ S T) (hτI : ∀ c ∈ S, c ∈ T → τ c = c)
    {t : ℕ → ℝ} (ht0 : ∀ e, e ∉ L → t e = 0) (htpos : ∀ e ∈ L, 0 < t e)
    (hsum : ∑ e ∈ L, t e = 1) :
    R * k * Real.log ((k : ℝ) - 1) + k * ((k : ℝ) - 1) * Real.log ((k : ℝ) - 2)
        + (R + k - 1) * ∑ e ∈ L, Real.log (t e)
      ≤ R * ∑ c ∈ S, Real.log (oneW L t c (τ c))
        + ∑ c ∈ S, ∑ d ∈ T with d ≠ τ c, Real.log (oneW L t c d) := by
  have hk3 : 3 ≤ k := by rcases hkR with h | h <;> omega
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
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
  -- the diagonal class
  have hX : ∑ c ∈ S, Real.log (oneW L t c (τ c))
      = ∑ c ∈ S, ℓ c + ∑ c ∈ S with τ c ≠ c, ℓ (τ c) + ∑ c ∈ S, κ c (τ c) := by
    rw [Finset.sum_congr rfl (fun c _ => hlogW c (τ c)), Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_filter]
    congr 2
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : τ c = c <;> simp [h]
  -- the off-diagonal class
  have hrow : ∀ c ∈ S, ∑ d ∈ T with d ≠ τ c, Real.log (oneW L t c d)
      = ((k : ℝ) - 1) * ℓ c + (∑ d ∈ T, ℓ d - ℓ (τ c)) + ∑ d ∈ T with d ≠ τ c, κ c d := by
    intro c hc
    have hτc : τ c ∈ T := hτ.mapsTo hc
    have h : ∀ d ∈ T.filter (fun d => d ≠ τ c),
        Real.log (oneW L t c d) = ℓ c + ℓ d + κ c d := by
      intro d hd
      rw [mem_filter] at hd
      have hdc : d ≠ c := by
        rintro rfl
        exact hd.2 (hτI d hc hd.1).symm
      rw [hlogW, ite_eq_right hdc]
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.filter_ne', Finset.card_erase_of_mem hτc, hT, Finset.sum_erase_eq_sub hτc,
      nsmul_eq_mul, Nat.cast_sub (by omega)]
    simp
  have hY : ∑ c ∈ S, ∑ d ∈ T with d ≠ τ c, Real.log (oneW L t c d)
      = ((k : ℝ) - 1) * ∑ c ∈ S, ℓ c + ((k : ℝ) - 1) * ∑ d ∈ T, ℓ d
        + ∑ c ∈ S, ∑ d ∈ T with d ≠ τ c, κ c d := by
    rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, sum_comp_tau hτ ℓ, ← Finset.mul_sum,
      nsmul_eq_mul]
    have hScard : (S.card : ℝ) = k := by
      rw [← hT]; exact_mod_cast (Finset.card_nbij τ (fun _ ha => hτ.mapsTo ha) hτ.injOn hτ.surjOn)
    rw [hScard]
    ring
  -- the constant instance
  have hΛ : ∑ e ∈ L, ℓ e = ∑ e ∈ L, Real.log (1 - t e) := Finset.sum_congr rfl fun e _ => hℓ e
  have hAM1 := amgm_diag (by omega) hL htpos hsum
  rw [← hΛ] at hAM1
  have hAM2 := amgm_off hk3 hL htpos hsum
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
  rw [hrel] at hAM2
  -- the bookkeeping inequalities
  have hSS := ell_bound_S hτ hτI hℓ0 hℓL
  have hST := ell_bound_T (L := L) hτI hℓ0 hℓL
  have hYY := kappa_bound hτ hτI hκ0 hκL hκd
  have hD2 : ∑ c ∈ S, κ (τ c) c = ∑ c ∈ S, κ c (τ c) :=
    Finset.sum_congr rfl fun c _ => hκs _ _
  rw [hD2] at hYY
  have hDP : ∑ c ∈ S, κ c (τ c) = ∑ c ∈ S with τ c ≠ c, κ c (τ c) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : τ c = c
    · simp [h, hκd]
    · simp [h]
  -- the exposed pairs (Theorem 5b)
  have hHard : (4 : ℝ) ≤ k → 0 ≤ (81 / 16) * (∑ e ∈ L, ℓ e - k * Real.log ((k : ℝ) - 1)
        - ∑ e ∈ L, Real.log (t e))
      + ((49 / 16) * ∑ c ∈ S, κ c (τ c) - ((k : ℝ) - 1)
          * (∑ c ∈ S with τ c ≠ c, ℓ c + ∑ c ∈ S with τ c ≠ c, ℓ (τ c))) := by
    intro hk4
    have hk4' : 4 ≤ k := by exact_mod_cast hk4
    set P := S.filter (fun c => τ c ≠ c) with hP
    have hPS : ∀ c ∈ P, c ∈ S ∧ τ c ≠ c := fun c hc => by rw [hP, mem_filter] at hc; exact hc
    have hSD : 0 ≤ ∑ e ∈ L, ℓ e - k * Real.log ((k : ℝ) - 1) - ∑ e ∈ L, Real.log (t e) := by
      linarith
    have hPsum : ∑ c ∈ P, (t c + t (τ c)) ≤ 1 := by
      have hdisj : Disjoint P (P.image τ) := by
        rw [Finset.disjoint_right]
        intro x hx hxP
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
        exact tau_not_mem hτ hτI (hPS c hc).1 (hPS c hc).2 (hPS _ hxP).1
      have himg : ∑ c ∈ P, t (τ c) = ∑ x ∈ P.image τ, t x := by
        rw [Finset.sum_image]
        intro a ha b hb hab
        exact hτ.injOn (hPS a ha).1 (hPS b hb).1 hab
      rw [Finset.sum_add_distrib, himg, ← Finset.sum_union hdisj, ← hsum]
      exact sum_le_sum_of_nonneg_supp ht ht0
    have hβ : ∀ c ∈ P, (49 / 16) * κ c (τ c) - ((k : ℝ) - 1) * (ℓ c + ℓ (τ c))
        = (49 / 16) * (Real.log (1 - t c - t (τ c)) - Real.log (1 - t c) - Real.log (1 - t (τ c)))
          - ((k : ℝ) - 1) * (Real.log (1 - t c) + Real.log (1 - t (τ c))) := by
      intro c hc
      rw [hκ, ite_eq_right (Ne.symm (hPS c hc).2), hℓ, hℓ]
    have hsmall : ∀ c ∈ P, t c + t (τ c) ≤ 9 / 10 →
        0 ≤ (49 / 16) * κ c (τ c) - ((k : ℝ) - 1) * (ℓ c + ℓ (τ c)) := by
      intro c hc h
      rw [hβ c hc]
      exact strip_small_pair (ht c) (ht (τ c)) h hk4
    have hsplit : (49 / 16) * ∑ c ∈ S, κ c (τ c) - ((k : ℝ) - 1)
          * (∑ c ∈ P, ℓ c + ∑ c ∈ P, ℓ (τ c))
        = ∑ c ∈ P, ((49 / 16) * κ c (τ c) - ((k : ℝ) - 1) * (ℓ c + ℓ (τ c))) := by
      rw [hDP, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_add_distrib]
    rw [hsplit]
    by_cases hbig : ∃ c ∈ P, 9 / 10 < t c + t (τ c)
    · obtain ⟨c₀, hc₀, hbig⟩ := hbig
      rw [← Finset.add_sum_erase _ _ hc₀]
      have hrest : 0 ≤ ∑ c ∈ P.erase c₀, ((49 / 16) * κ c (τ c) - ((k : ℝ) - 1) * (ℓ c + ℓ (τ c))) := by
        apply Finset.sum_nonneg
        intro c hc
        apply hsmall c (mem_of_mem_erase hc)
        have h1 : t c + t (τ c) ≤ ∑ x ∈ P.erase c₀, (t x + t (τ x)) :=
          Finset.single_le_sum (f := fun x => t x + t (τ x))
            (fun i _ => add_nonneg (ht i) (ht (τ i))) hc
        have h2 := Finset.add_sum_erase P (fun x => t x + t (τ x)) hc₀
        linarith
      have hc0 : 0 ≤ (81 / 16) * (∑ e ∈ L, ℓ e - k * Real.log ((k : ℝ) - 1) - ∑ e ∈ L, Real.log (t e))
          + ((49 / 16) * κ c₀ (τ c₀) - ((k : ℝ) - 1) * (ℓ c₀ + ℓ (τ c₀))) := by
        by_cases hin : c₀ ∈ L ∧ τ c₀ ∈ L
        · have hlarge := strip_large_pair (n := k - 2) (by omega) (by omega) htpos hsum hin.1
            hin.2 (Ne.symm (hPS c₀ hc₀).2) hbig
          have hn : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
          have e1 : (k : ℝ) - 2 + 2 = k := by ring
          have e2 : (k : ℝ) - 2 + 1 = k - 1 := by ring
          rw [hn, e1, e2, ← hΛ] at hlarge
          rw [hβ c₀ hc₀]
          linarith
        · have h0 : κ c₀ (τ c₀) = 0 := hκL _ _ (by tauto)
          rw [h0]
          have := mul_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ) - 1)
            (by linarith [hℓ0 c₀, hℓ0 (τ c₀)] : (0 : ℝ) ≤ -(ℓ c₀ + ℓ (τ c₀)))
          linarith
      linarith
    · push Not at hbig
      have : 0 ≤ ∑ c ∈ P, ((49 / 16) * κ c (τ c) - ((k : ℝ) - 1) * (ℓ c + ℓ (τ c))) :=
        Finset.sum_nonneg fun c hc => hsmall c hc (hbig c hc)
      linarith
  have hkR' : ((3 : ℝ) ≤ k ∧ R ≤ 2) ∨ ((4 : ℝ) ≤ k ∧ R ≤ 81 / 16) := by
    rcases hkR with h | h
    · exact Or.inl ⟨by exact_mod_cast h.1, h.2⟩
    · exact Or.inr ⟨by exact_mod_cast h.1, h.2⟩
  rw [hX, hY]
  exact si_one_combine hkR' hR hYY hSS hST hAM1 hAM2
    (Finset.sum_nonpos fun c _ => hℓ0 c) (Finset.sum_nonpos fun c _ => hℓ0 (τ c))
    (Finset.sum_nonpos fun c _ => hκ0 c (τ c)) hHard

/-- **The strip inequality for a one-vertex strip.** -/
theorem si_one_extended {k : ℕ} {R : ℝ} (hkR : (3 ≤ k ∧ R ≤ 2) ∨ (4 ≤ k ∧ R ≤ 81 / 16)) (hR : 0 ≤ R)
    {S T L : Finset ℕ} (hS : S.card = k) (hT : T.card = k) (hL : L.card = k)
    (τ : ℕ → ℕ) (hτ : Set.BijOn τ S T) (hτI : ∀ c ∈ S, c ∈ T → τ c = c)
    {ω : ℕ → ℝ} (hω : ∀ e ∈ L, 0 < ω e) :
    (k : ℝ) * (R * (1 / (k * (R + k - 1)))) * Real.log ((k : ℝ) - 1)
        + (k : ℝ) * ((k : ℝ) - 1) * (1 / (k * (R + k - 1))) * Real.log ((k : ℝ) - 2)
        + Real.log (gmean L ω)
      ≤ (R * (1 / (k * (R + k - 1)))) * ∑ c ∈ S, Real.log (oneW L ω c (τ c))
        + (1 / (k * (R + k - 1))) * ∑ c ∈ S, ∑ d ∈ T with d ≠ τ c, Real.log (oneW L ω c d) := by
  have hk3 : 3 ≤ k := by rcases hkR with h | h <;> omega
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  set σ := ∑ e ∈ L, ω e with hσ
  have hne : L.Nonempty := by rw [← Finset.card_pos, hL]; omega
  have hσpos : 0 < σ := Finset.sum_pos hω hne
  set t : ℕ → ℝ := fun e => if e ∈ L then ω e / σ else 0 with htdef
  have ht0 : ∀ e, e ∉ L → t e = 0 := fun e he => by simp [htdef, he]
  have htL : ∀ e ∈ L, t e = ω e / σ := fun e he => by simp [htdef, he]
  have htpos : ∀ e ∈ L, 0 < t e := fun e he => by
    rw [htL e he]; exact div_pos (hω e he) hσpos
  have hsum : ∑ e ∈ L, t e = 1 := by
    rw [Finset.sum_congr rfl htL, ← Finset.sum_div, div_self hσpos.ne']
  have hW : ∀ c d, oneW L ω c d = σ * oneW L t c d := by
    intro c d
    unfold oneW
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [htL e (mem_filter.1 he).1]
    field_simp
  have hWpos := oneW_pos (by omega) htpos
  have hlogW : ∀ c d, Real.log (oneW L ω c d) = Real.log σ + Real.log (oneW L t c d) :=
    fun c d => by rw [hW, Real.log_mul hσpos.ne' (hWpos c d).ne']
  have hG : Real.log (gmean L ω) = Real.log σ + (k : ℝ)⁻¹ * ∑ e ∈ L, Real.log (t e) := by
    rw [log_gmean, hL]
    have h : ∀ e ∈ L, Real.log (ω e) = Real.log σ + Real.log (t e) := fun e he => by
      rw [htL e he, Real.log_div (hω e he).ne' hσpos.ne']; ring
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_const, hL, nsmul_eq_mul]
    field_simp
  have hX : ∑ c ∈ S, Real.log (oneW L ω c (τ c))
      = k * Real.log σ + ∑ c ∈ S, Real.log (oneW L t c (τ c)) := by
    rw [Finset.sum_congr rfl (fun c _ => hlogW c (τ c)), Finset.sum_add_distrib,
      Finset.sum_const, hS, nsmul_eq_mul]
  have hrow : ∀ c ∈ S, ∑ d ∈ T with d ≠ τ c, Real.log (oneW L ω c d)
      = ((k : ℝ) - 1) * Real.log σ + ∑ d ∈ T with d ≠ τ c, Real.log (oneW L t c d) := by
    intro c hc
    have hcard : (T.filter (fun d => d ≠ τ c)).card = k - 1 := by
      rw [Finset.filter_ne', card_erase_of_mem (hτ.mapsTo hc), hT]
    rw [Finset.sum_congr rfl (fun d _ => hlogW c d), Finset.sum_add_distrib, Finset.sum_const,
      hcard, nsmul_eq_mul, Nat.cast_sub (by omega)]
    simp
  have hY : ∑ c ∈ S, ∑ d ∈ T with d ≠ τ c, Real.log (oneW L ω c d)
      = k * (((k : ℝ) - 1) * Real.log σ)
        + ∑ c ∈ S, ∑ d ∈ T with d ≠ τ c, Real.log (oneW L t c d) := by
    rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, Finset.sum_const, hS, nsmul_eq_mul]
  have hcore := si_one_core hkR hR hT hL τ hτ hτI ht0 htpos hsum
  rw [hX, hY, hG]
  set lam := 1 / ((k : ℝ) * (R + k - 1)) with hlam
  have hRk : 0 < R + k - 1 := by linarith
  have hden : 0 < (k : ℝ) * (R + k - 1) := by positivity
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  have e1 : lam * ((k : ℝ) * (R + k - 1)) = 1 := by rw [hlam]; field_simp
  have e2 : lam * (R + k - 1) = (k : ℝ)⁻¹ := by
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    rw [hlam]
    field_simp
  have h := mul_le_mul_of_nonneg_left hcore hlam0
  have e3 : lam * ((k : ℝ) * (R + k - 1)) * Real.log σ = Real.log σ := by rw [e1, one_mul]
  have e4 : lam * (R + k - 1) * ∑ e ∈ L, Real.log (t e)
      = (k : ℝ)⁻¹ * ∑ e ∈ L, Real.log (t e) := by rw [e2]
  linarith

/-- The original one-vertex bound, used by the theta proof. -/
theorem si_one {k : ℕ} {R : ℝ} (hkR : (3 ≤ k ∧ R ≤ 2) ∨ (4 ≤ k ∧ R ≤ 5)) (hR : 0 ≤ R)
    {S T L : Finset ℕ} (hS : S.card = k) (hT : T.card = k) (hL : L.card = k)
    (τ : ℕ → ℕ) (hτ : Set.BijOn τ S T) (hτI : ∀ c ∈ S, c ∈ T → τ c = c)
    {ω : ℕ → ℝ} (hω : ∀ e ∈ L, 0 < ω e) :
    (k : ℝ) * (R * (1 / (k * (R + k - 1)))) * Real.log ((k : ℝ) - 1)
        + (k : ℝ) * ((k : ℝ) - 1) * (1 / (k * (R + k - 1))) * Real.log ((k : ℝ) - 2)
        + Real.log (gmean L ω)
      ≤ (R * (1 / (k * (R + k - 1)))) * ∑ c ∈ S, Real.log (oneW L ω c (τ c))
        + (1 / (k * (R + k - 1))) * ∑ c ∈ S, ∑ d ∈ T with d ≠ τ c, Real.log (oneW L ω c d) :=
  si_one_extended (hkR.imp_right fun h => ⟨h.1, by linarith [h.2]⟩) hR hS hT hL τ hτ hτI hω

end Outerplanar.Wecc
