/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.ChainOneStar
import Outerplanar.Wecc.StripOne
import Outerplanar.Wecc.ChainCH

/-!
# Chain-type twisted SI for a one-vertex strip, `R ≤ 127/100` (Lemma CH1)

For hub lists `S`, `T` and a bijection `σ : S → T` of chain type (no cycle of length `≥ 2`
inside `S ∩ T`), the strip inequality `SI_σ(R)` holds for a one-vertex strip, all lists and
weights, whenever `0 ≤ R ≤ 127/100` and `k ≥ 4` (`ch1_extended`, `chainSI_zero`). Hence
`CH1Hyp k (ρ² (1 + ε₀))` for every `k ≥ 10` (`ch1Hyp_of_ten`).

Proof (normalised weights `t`, `ℓ_c = log (1 - t_c)`, `κ_cd = log (1 - t_c - t_d) - ℓ_c - ℓ_d`):
the excess of the inequality is at least
`(k-1)(Σ_S ℓ + Σ_T ℓ - 2 Σ_L ℓ) + Σ_{c∈A} Γ(t_c,t_z) + (R-2) κ(exposed) + (R-1)(Σ_M ℓ + κ(links))`,
`M` the moved common colours, `A = M ∩ L`; for `R ≤ 1` every term is `≥ 0`. For `R > 1` a colour
`z ∈ L ∖ (S ∩ T)` exists (chain type: `S = T` forces `σ = id`), the first term is
`≥ (k-1)|ℓ_z|`, the second is Lemma S\*, and the links (`c, σc ∈ A`) are paid by halves with
(PB3D), the rest with (PB½) (`ch1_cost`).

## Provenance

`ai_research_notes/k24free/FABLE_WHEELS.md`, §2.1 (Lemma CH1, with the constant `3/10`; here
`27/100`, which covers the wheel ratios for `k ≥ 10`), and `FABLE_CHAINS.md` §2.4 (Theorem CH₁,
case `k ≥ 10`), refereed in `REFEREE_WHEELS.md` and `REFEREE_CHAINS.md`. The bookkeeping of the
linear terms follows `StripOne.lean`.

Formalized by Claude.
-/

namespace Outerplanar.Wecc

open Finset

/-- Three distinct colours of a list of at least four positive weights summing to one. -/
theorem three_lt_one {L : Finset ℕ} (hL : 4 ≤ L.card) {t : ℕ → ℝ} (htpos : ∀ e ∈ L, 0 < t e)
    (hsum : ∑ e ∈ L, t e = 1) {a b c : ℕ} (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : t a + t b + t c < 1 := by
  have hsub : ({a, b, c} : Finset ℕ) ⊆ L := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with h | h | h <;> simp [*]
  have hcard : ({a, b, c} : Finset ℕ).card = 3 := by
    rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
  obtain ⟨d, hdL, hd⟩ : ∃ d ∈ L, d ∉ ({a, b, c} : Finset ℕ) := by
    by_contra h
    push Not at h
    have := card_le_card (show L ⊆ {a, b, c} from h)
    omega
  have h := Finset.sum_lt_sum_of_subset hsub hdL hd (htpos d hdL)
    (fun j hj _ => (htpos j hj).le)
  rw [hsum, sum_insert (by simp [hab, hac]), sum_pair hbc] at h
  linarith

/-- A bijection of a finite set onto itself has periodic points everywhere. -/
theorem exists_period {S : Finset ℕ} {σ : ℕ → ℕ} (hσ : Set.BijOn σ (S : Set ℕ) (S : Set ℕ))
    {c : ℕ} (hc : c ∈ S) : ∃ n, σ^[n + 1] c = c := by
  have hmaps : Set.MapsTo (fun i => σ^[i] c) (range (S.card + 1) : Set ℕ) (S : Set ℕ) :=
    fun i _ => hσ.mapsTo.iterate i hc
  obtain ⟨i, _, j, _, hij, heq⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to (by simp) hmaps
  have hinj := hσ.injOn.iterate hσ.mapsTo
  rcases lt_or_gt_of_ne hij with h | h
  · refine ⟨j - i - 1, ?_⟩
    have e : j - i - 1 + 1 = j - i := by omega
    rw [e]
    apply hinj i (hσ.mapsTo.iterate _ hc) hc
    rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]
    exact heq.symm
  · refine ⟨i - j - 1, ?_⟩
    have e : i - j - 1 + 1 = i - j := by omega
    rw [e]
    apply hinj j (hσ.mapsTo.iterate _ hc) hc
    rw [← Function.iterate_add_apply, show j + (i - j) = i by omega]
    exact heq

/-- A chain-type bijection of `S` onto itself is the identity. -/
theorem chainType_self {S : Finset ℕ} {σ : ℕ → ℕ} (hσ : Set.BijOn σ (S : Set ℕ) (S : Set ℕ))
    (hch : ChainType S S σ) {c : ℕ} (hc : c ∈ S) : σ c = c := by
  obtain ⟨n, hn⟩ := exists_period hσ hc
  exact hch c hc n (fun j _ => ⟨hσ.mapsTo.iterate j hc, hσ.mapsTo.iterate j hc⟩) hn

/-! ### The cost of the moved common colours -/

/-- **The links and the moved colours are paid** by `(k-1)|ℓ_z| + Σ_A Γ(t_c, t_z)`. -/
theorem ch1_cost {k : ℕ} (hk : 4 ≤ k) {L : Finset ℕ} (hL : L.card = k) {t : ℕ → ℝ}
    (htpos : ∀ e ∈ L, 0 < t e) (hsum : ∑ e ∈ L, t e = 1) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ 27 / 100) {z : ℕ} (hz : z ∈ L) {A : Finset ℕ} (hA : A ⊆ L.erase z)
    (hAk : A.card ≤ k - 1) {σ : ℕ → ℕ} (hσA : Set.InjOn σ (A : Set ℕ))
    (hσne : ∀ c ∈ A, σ c ≠ c) :
    r * (∑ c ∈ A, -Real.log (1 - t c) + ∑ c ∈ A with σ c ∈ A,
      -(Real.log (1 - t c - t (σ c)) - Real.log (1 - t c) - Real.log (1 - t (σ c))))
    ≤ ((k : ℝ) - 1) * (-Real.log (1 - t z)) + ∑ c ∈ A, Gam (t c) (t z) := by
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
  set f : ℕ → ℝ := fun c => -Real.log (1 - t z) + Gam (t c) (t z) - r * (-Real.log (1 - t c))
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
    have hp := pb3d (htpos c hcL) (htpos (σ c) hdL) (htpos z hz) h3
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
  have hfs : ∑ c ∈ A, f c = (A.card : ℝ) * (-Real.log (1 - t z)) + ∑ c ∈ A, Gam (t c) (t z)
      - r * ∑ c ∈ A, -Real.log (1 - t c) := by
    simp only [hf, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, Finset.mul_sum]
  have hcard : (A.card : ℝ) ≤ (k : ℝ) - 1 := by
    have : ((A.card : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hAk
    rw [Nat.cast_sub (by omega)] at this; simpa using this
  have := mul_le_mul_of_nonneg_right hcard hlz
  rw [mul_add, Finset.mul_sum (s := B)]
  linarith

end Outerplanar.Wecc
