/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Analytic

/-!
# Auxiliary inequalities for the one-vertex strip inequality

Real-analytic and bookkeeping lemmas used by `Outerplanar/Wecc/StripOne.lean`:

* `sum_le_sum_of_nonpos_supp` — a nonpositive function supported on `B` has its smallest finite
  sum over `B`;
* `amgm_log` — AM–GM in logarithmic form;
* `strip_small_pair`, `strip_large_pair` — the two cases of the exposed-pair estimate of
  Theorem 5b (pair mass at most `9/10`, resp. above it, where the slack of the first AM–GM is
  used).

## Provenance

Paper proof: `ai_research_notes/k24free/FABLE_TWO_ROOT_IDEAS.md`, §5 (Lemma 2, Theorems 5a and
5b), refereed in `ai_research_notes/k24free/REFEREE_TWO_ROOT.md`. The extension to
81 / 16 is from `ai_research_notes/k24free/pr4/WeightedK24.lean`.
-/

namespace Outerplanar.Wecc

open Finset

/-- A nonpositive function supported on `B` has its smallest sum over `B`. -/
theorem sum_le_sum_of_nonpos_supp {α : Type*} [DecidableEq α] {A B : Finset α} {f : α → ℝ}
    (hf : ∀ x, f x ≤ 0) (hB : ∀ x, x ∉ B → f x = 0) : ∑ x ∈ B, f x ≤ ∑ x ∈ A, f x := by
  have h1 : ∑ x ∈ A ∩ B, f x = ∑ x ∈ A, f x :=
    Finset.sum_subset inter_subset_left fun x hxA hx =>
      hB x fun hxB => hx (mem_inter.2 ⟨hxA, hxB⟩)
  have h2 : ∑ x ∈ A ∩ B, (-f x) ≤ ∑ x ∈ B, (-f x) :=
    Finset.sum_le_sum_of_subset_of_nonneg inter_subset_right fun x _ _ => by linarith [hf x]
  rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib] at h2
  linarith

/-- A nonnegative function supported on `B` has its largest sum over `B`. -/
theorem sum_le_sum_of_nonneg_supp {α : Type*} [DecidableEq α] {A B : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hB : ∀ x, x ∉ B → f x = 0) : ∑ x ∈ A, f x ≤ ∑ x ∈ B, f x := by
  have h := sum_le_sum_of_nonpos_supp (A := A) (B := B) (f := fun x => -f x)
    (fun x => by linarith [hf x]) (fun x hx => by simp [hB x hx])
  simp only [Finset.sum_neg_distrib] at h
  linarith

/-- AM–GM, logarithmic form. -/
theorem amgm_log {F : Finset ℕ} (hF : F.Nonempty) {v : ℕ → ℝ} (hv : ∀ c ∈ F, 0 < v c) :
    (F.card : ℝ) * Real.log F.card + ∑ c ∈ F, Real.log (v c)
      ≤ F.card * Real.log (∑ c ∈ F, v c) := by
  have hc : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  have h1 := Real.log_le_log (mul_pos hc (gmean_pos F v)) (card_mul_gmean_le_sum hF hv)
  rw [Real.log_mul hc.ne' (gmean_pos F v).ne', log_gmean] at h1
  have h2 : (F.card : ℝ) * ((F.card : ℝ)⁻¹ * ∑ c ∈ F, Real.log (v c))
      = ∑ c ∈ F, Real.log (v c) := by
    field_simp
  have h3 := mul_le_mul_of_nonneg_left h1 hc.le
  rw [mul_add, h2] at h3
  linarith

/-- Retain a factor of `1 - u/12` in the quartic bound for small exposed mass. -/
theorem small_pair_slack {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 9 / 10) :
    (1 - u / 2) ^ 4 ≤ (1 - u) * (1 - u / 12) := by
  have h1 := sub_nonneg.mpr hu'
  have h2 : 0 ≤ 11 / 12 - 17 / 12 * u + 1 / 2 * u ^ 2 - 1 / 16 * u ^ 3 := by
    nlinarith [sq_nonneg (9 / 10 - u), mul_nonneg (sq_nonneg (9 / 10 - u)) h1]
  nlinarith [mul_nonneg hu h2]

/-- The original small-pair polynomial follows by dropping the extra factor. -/
theorem small_pair_poly {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 9 / 10) :
    ((1 - a) * (1 - b)) ^ 2 ≤ 1 - a - b := by
  have h := small_pair_slack (add_nonneg ha hb) hab
  have hp : (1 - a) * (1 - b) ≤ (1 - (a + b) / 2) ^ 2 := by
    nlinarith [sq_nonneg (a - b)]
  have hx : 0 ≤ (1 - a) * (1 - b) := mul_nonneg (by linarith) (by linarith)
  nlinarith [pow_le_pow_left₀ hx hp 2, mul_nonneg (show 0 ≤ 1 - (a + b) by linarith)
    (add_nonneg ha hb)]

/-- At `R = 81 / 16` the logarithmic interaction has coefficient `R - 2 = 49 / 16`. -/
theorem strip_small_pair {a b k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 9 / 10)
    (hk : 4 ≤ k) :
    0 ≤ (49 / 16) * (Real.log (1 - a - b) - Real.log (1 - a) - Real.log (1 - b))
      - (k - 1) * (Real.log (1 - a) + Real.log (1 - b)) := by
  set u := a + b with hu
  have h0 : 0 ≤ u := by linarith
  have poly : (1 - u / 2) ^ 4 ≤ (1 - a - b) * (1 - u / 12) := by
    rw [show 1 - a - b = 1 - u by linarith]
    exact small_pair_slack h0 hab
  have hp : 0 < 1 - u / 2 := by linarith
  have hd : 0 < 1 - u / 12 := by linarith
  have h := Real.log_le_log (pow_pos hp 4) poly
  rw [Real.log_pow, Real.log_mul (by linarith) hd.ne'] at h
  push_cast at h
  have happ := Real.log_le_log (mul_pos (show 0 < 1 - a by linarith)
    (show 0 < 1 - b by linarith)) (show (1 - a) * (1 - b) ≤ (1 - u / 2) ^ 2 by
      rw [hu]; nlinarith [sq_nonneg (a - b)])
  rw [Real.log_mul (by linarith) (by linarith), Real.log_pow] at happ
  push_cast at happ
  have hc := Real.log_le_sub_one_of_pos hd
  have ht := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at ht
  have hi : (1 - u / 2)⁻¹ ≤ 1 + u := by rw [inv_le_iff_one_le_mul₀ hp]; nlinarith
  have hs := mul_nonneg (sub_nonneg.mpr hk)
    (neg_nonneg.mpr (Real.log_nonpos hp.le (by linarith)))
  have hs' := mul_le_mul_of_nonneg_left happ (show 0 ≤ k - 1 by linarith)
  linarith

/-- `3^n ≥ (n+1)²` for `n ≥ 2`. -/
theorem three_pow_ge (n : ℕ) (hn : 2 ≤ n) : (n + 1) ^ 2 ≤ 3 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    calc (m + 1 + 1) ^ 2 ≤ 3 * (m + 1) ^ 2 := by nlinarith
      _ ≤ 3 * 3 ^ m := Nat.mul_le_mul_left 3 ih
      _ = 3 ^ (m + 1) := by ring

/-- The numerical heart of the large-pair case: `(n+2) log(n+1) ≤ n log 9 + n log n`. -/
theorem large_pair_num (n : ℕ) (hn : 2 ≤ n) :
    ((n : ℝ) + 2) * Real.log ((n : ℝ) + 1)
      ≤ n * Real.log 9 + n * Real.log n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 : ((n : ℝ) + 1) ^ 2 ≤ 3 ^ n := by exact_mod_cast three_pow_ge n hn
  have h3l := Real.log_le_log (by positivity) h3
  rw [Real.log_pow, Real.log_pow] at h3l
  push_cast at h3l
  have h9 : Real.log (3 * ((n : ℝ) + 1)) ≤ Real.log (9 * n) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by positivity)]
    at h9
  have h9' := mul_le_mul_of_nonneg_left h9 (by positivity : (0 : ℝ) ≤ n)
  nlinarith

/-- **Exposed pair of large mass** (Theorem 5b, `u > 9/10`): the slack of the first AM–GM pays
for the pair. Here `L` has `n + 2` colours. -/
theorem strip_large_pair {L : Finset ℕ} {n : ℕ} (hn : 2 ≤ n) (hL : L.card = n + 2)
    {t : ℕ → ℝ} (htpos : ∀ e ∈ L, 0 < t e) (hsum : ∑ e ∈ L, t e = 1)
    {p q : ℕ} (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) (hu : 9 / 10 < t p + t q) :
    0 ≤ (81 / 16) * (∑ e ∈ L, Real.log (1 - t e) - ((n : ℝ) + 2) * Real.log ((n : ℝ) + 1)
          - ∑ e ∈ L, Real.log (t e))
      + ((49 / 16) * (Real.log (1 - t p - t q) - Real.log (1 - t p) - Real.log (1 - t q))
          - ((n : ℝ) + 1) * (Real.log (1 - t p) + Real.log (1 - t q))) := by
  have hq' : q ∈ L.erase p := mem_erase.2 ⟨hpq.symm, hq⟩
  set rest := (L.erase p).erase q with hrest
  have hcard : rest.card = n := by
    rw [hrest, card_erase_of_mem hq', card_erase_of_mem hp, hL]; omega
  have hsplit : ∀ f : ℕ → ℝ, ∑ e ∈ L, f e = f p + f q + ∑ e ∈ rest, f e := by
    intro f
    rw [hrest, ← Finset.add_sum_erase L f hp, ← Finset.add_sum_erase (L.erase p) f hq']
    ring
  have hrestL : ∀ e ∈ rest, e ∈ L := fun e he => mem_of_mem_erase (mem_of_mem_erase he)
  have hne : rest.Nonempty := by rw [← Finset.card_pos, hcard]; omega
  set v := ∑ e ∈ rest, t e with hvdef
  have hv : 1 - t p - t q = v := by have := hsplit t; linarith
  have hvpos : 0 < v := Finset.sum_pos (fun e he => htpos e (hrestL e he)) hne
  have hv10 : v < 1 / 10 := by linarith
  have htp := htpos p hp
  have htq := htpos q hq
  -- the other colours
  have hle : ∀ e ∈ rest, t e ≤ v := fun e he =>
    Finset.single_le_sum (f := t) (fun i hi => (htpos i (hrestL i hi)).le) he
  have hl_rest : (n : ℝ) * Real.log (9 / 10) ≤ ∑ e ∈ rest, Real.log (1 - t e) := by
    have : ∑ e ∈ rest, Real.log (9 / 10) ≤ ∑ e ∈ rest, Real.log (1 - t e) :=
      Finset.sum_le_sum fun e he =>
        Real.log_le_log (by norm_num) (by linarith [hle e he])
    rwa [Finset.sum_const, hcard, nsmul_eq_mul] at this
  have hamgm := amgm_log hne (v := t) (fun e he => htpos e (hrestL e he))
  rw [hcard, ← hvdef] at hamgm
  -- the pair
  have hpq4 : t p * t q ≤ 1 / 4 := by nlinarith [sq_nonneg (t p - t q)]
  have hlpq : Real.log (t p) + Real.log (t q) ≤ -Real.log 4 := by
    rw [← Real.log_mul htp.ne' htq.ne', ← Real.log_inv]
    exact Real.log_le_log (mul_pos htp htq) (by norm_num; linarith)
  have hlp : Real.log (1 - t p) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have hlq : Real.log (1 - t q) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have hlv : Real.log v ≤ -Real.log 10 := by
    rw [← Real.log_inv]
    exact Real.log_le_log hvpos (by norm_num; linarith)
  -- numbers
  have hnum := large_pair_num n hn
  -- Retain one copy of the pair term to cover the stronger numerical bound.
  have hpair : Real.log (1 - t p) + Real.log (1 - t q) ≤ -Real.log 2 := by
    rw [← Real.log_mul (by linarith) (by linarith), ← Real.log_inv]
    apply Real.log_le_log (mul_pos (by linarith) (by linarith))
    norm_num
    nlinarith
  have h410 : (49 / 16) * Real.log 10 ≤ (81 / 16) * Real.log 4 + Real.log 2 := by
    have := Real.log_le_log (by norm_num) (by norm_num : (10 : ℝ) ^ 49 ≤ 4 ^ 81 * 2 ^ 16)
    rw [Real.log_pow, Real.log_mul (by norm_num) (by norm_num), Real.log_pow,
      Real.log_pow] at this
    push_cast at this
    linarith
  have h910 : Real.log (9 / 10) = Real.log 9 - Real.log 10 := Real.log_div (by norm_num) (by norm_num)
  rw [h910] at hl_rest
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hA := mul_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ) - 2)
    (by linarith : (0 : ℝ) ≤ -(Real.log (1 - t p) + Real.log (1 - t q)))
  have hB := mul_le_mul_of_nonneg_left hlv (by linarith : (0 : ℝ) ≤ (81 / 16) * (n : ℝ) - (49 / 16))
  rw [hsplit (fun e => Real.log (1 - t e)), hsplit (fun e => Real.log (t e)), hv]
  linarith

/-! ### The two AM–GM inequalities of the constant instance -/

/-- First AM–GM: `Σ_e log (1 - t_e) ≥ k log (k-1) + Σ_e log t_e`. -/
theorem amgm_diag {L : Finset ℕ} {k : ℕ} (hk : 2 ≤ k) (hL : L.card = k) {t : ℕ → ℝ}
    (htpos : ∀ e ∈ L, 0 < t e) (hsum : ∑ e ∈ L, t e = 1) :
    (k : ℝ) * Real.log ((k : ℝ) - 1) + ∑ e ∈ L, Real.log (t e)
      ≤ ∑ e ∈ L, Real.log (1 - t e) := by
  set G := ∑ e ∈ L, Real.log (t e) with hG
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h : ∀ e ∈ L, ((k : ℝ) - 1) * Real.log ((k : ℝ) - 1) + (G - Real.log (t e))
      ≤ ((k : ℝ) - 1) * Real.log (1 - t e) := by
    intro e he
    have hc : ((L.erase e).card : ℝ) = k - 1 := by
      rw [card_erase_of_mem he, hL, Nat.cast_sub (by omega)]; simp
    have hne : (L.erase e).Nonempty := by
      rw [← Finset.card_pos, card_erase_of_mem he, hL]; omega
    have h1 := amgm_log hne (v := t) (fun c hc => htpos c (mem_of_mem_erase hc))
    rw [hc, Finset.sum_erase_eq_sub he, Finset.sum_erase_eq_sub he, hsum] at h1
    linarith
  have hs := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, hL,
    ← Finset.mul_sum, nsmul_eq_mul, nsmul_eq_mul, ← hG] at hs
  have h2 : ((k : ℝ) - 1) * ((k : ℝ) * Real.log ((k : ℝ) - 1) + G)
      ≤ ((k : ℝ) - 1) * ∑ e ∈ L, Real.log (1 - t e) := by linarith
  exact le_of_mul_le_mul_left h2 (by linarith)

/-- Second AM–GM: `Σ_{e ≠ e'} log (1 - t_e - t_e') ≥ k(k-1) log (k-2) + (k-1) Σ_e log t_e`. -/
theorem amgm_off {L : Finset ℕ} {k : ℕ} (hk : 3 ≤ k) (hL : L.card = k) {t : ℕ → ℝ}
    (htpos : ∀ e ∈ L, 0 < t e) (hsum : ∑ e ∈ L, t e = 1) :
    (k : ℝ) * ((k : ℝ) - 1) * Real.log ((k : ℝ) - 2) + ((k : ℝ) - 1) * ∑ e ∈ L, Real.log (t e)
      ≤ ∑ e ∈ L, ∑ e' ∈ L.erase e, Real.log (1 - t e - t e') := by
  set G := ∑ e ∈ L, Real.log (t e) with hG
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have step1 : ∀ e ∈ L, ∀ e' ∈ L.erase e,
      ((k : ℝ) - 2) * Real.log ((k : ℝ) - 2) + (G - Real.log (t e) - Real.log (t e'))
        ≤ ((k : ℝ) - 2) * Real.log (1 - t e - t e') := by
    intro e he e' he'
    have hc : (((L.erase e).erase e').card : ℝ) = k - 2 := by
      rw [card_erase_of_mem he', card_erase_of_mem he, hL, Nat.cast_sub (by omega),
        Nat.cast_sub (by omega)]
      simp; ring
    have hne : ((L.erase e).erase e').Nonempty := by
      rw [← Finset.card_pos, card_erase_of_mem he', card_erase_of_mem he, hL]; omega
    have h1 := amgm_log hne (v := t)
      (fun c hc => htpos c (mem_of_mem_erase (mem_of_mem_erase hc)))
    rw [hc, Finset.sum_erase_eq_sub he', Finset.sum_erase_eq_sub he', Finset.sum_erase_eq_sub he,
      Finset.sum_erase_eq_sub he, hsum] at h1
    linarith
  have step2 : ∀ e ∈ L,
      ((k : ℝ) - 1) * (((k : ℝ) - 2) * Real.log ((k : ℝ) - 2)) + ((k : ℝ) - 2) * (G - Real.log (t e))
        ≤ ((k : ℝ) - 2) * ∑ e' ∈ L.erase e, Real.log (1 - t e - t e') := by
    intro e he
    have hc : ((L.erase e).card : ℝ) = k - 1 := by
      rw [card_erase_of_mem he, hL, Nat.cast_sub (by omega)]; simp
    have hs := Finset.sum_le_sum (step1 e he)
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, hc, Finset.sum_erase_eq_sub he, ← Finset.mul_sum] at hs
    linarith
  have hs := Finset.sum_le_sum step2
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hL, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hL, ← hG] at hs
  have h2 : ((k : ℝ) - 2) * ((k : ℝ) * ((k : ℝ) - 1) * Real.log ((k : ℝ) - 2) + ((k : ℝ) - 1) * G)
      ≤ ((k : ℝ) - 2) * ∑ e ∈ L, ∑ e' ∈ L.erase e, Real.log (1 - t e - t e') := by linarith
  exact le_of_mul_le_mul_left h2 (by linarith)

/-! ### Bookkeeping for the hub bijection -/

section Tau

variable {S T : Finset ℕ} {τ : ℕ → ℕ}

theorem tau_not_mem (hτ : Set.BijOn τ S T) (hτI : ∀ c ∈ S, c ∈ T → τ c = c) {c : ℕ}
    (hc : c ∈ S) (hne : τ c ≠ c) : τ c ∉ S := by
  intro h
  have h1 : τ (τ c) = τ c := hτI (τ c) h (hτ.mapsTo hc)
  exact hne (hτ.injOn h hc h1)

theorem sum_comp_tau (hτ : Set.BijOn τ S T) (f : ℕ → ℝ) :
    ∑ c ∈ S, f (τ c) = ∑ d ∈ T, f d :=
  Finset.sum_nbij τ (fun _ ha => hτ.mapsTo ha) hτ.injOn hτ.surjOn (fun _ _ => rfl)

theorem ell_bound_S (hτ : Set.BijOn τ S T) (hτI : ∀ c ∈ S, c ∈ T → τ c = c) {L : Finset ℕ}
    {ℓ : ℕ → ℝ} (hℓ : ∀ e, ℓ e ≤ 0) (hℓL : ∀ e, e ∉ L → ℓ e = 0) :
    ∑ e ∈ L, ℓ e ≤ ∑ c ∈ S, ℓ c + ∑ c ∈ S with τ c ≠ c, ℓ (τ c) := by
  have hdisj : Disjoint S ((S.filter (fun c => τ c ≠ c)).image τ) := by
    rw [Finset.disjoint_right]
    intro x hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    rw [mem_filter] at hc
    exact tau_not_mem hτ hτI hc.1 hc.2
  have himg : ∑ c ∈ S with τ c ≠ c, ℓ (τ c)
      = ∑ x ∈ (S.filter (fun c => τ c ≠ c)).image τ, ℓ x := by
    rw [Finset.sum_image]
    intro a ha b hb hab
    exact hτ.injOn (mem_filter.1 ha).1 (mem_filter.1 hb).1 hab
  rw [himg, ← Finset.sum_union hdisj]
  exact sum_le_sum_of_nonpos_supp hℓ hℓL

theorem ell_bound_T (hτI : ∀ c ∈ S, c ∈ T → τ c = c) {L : Finset ℕ}
    {ℓ : ℕ → ℝ} (hℓ : ∀ e, ℓ e ≤ 0) (hℓL : ∀ e, e ∉ L → ℓ e = 0) :
    ∑ e ∈ L, ℓ e ≤ ∑ d ∈ T, ℓ d + ∑ c ∈ S with τ c ≠ c, ℓ c := by
  have hdisj : Disjoint T (S.filter (fun c => τ c ≠ c)) := by
    rw [Finset.disjoint_right]
    intro x hx hxT
    rw [mem_filter] at hx
    exact hx.2 (hτI x hx.1 hxT)
  rw [← Finset.sum_union hdisj]
  exact sum_le_sum_of_nonpos_supp hℓ hℓL

theorem kappa_bound (hτ : Set.BijOn τ S T) (hτI : ∀ c ∈ S, c ∈ T → τ c = c) {L : Finset ℕ}
    {κ : ℕ → ℕ → ℝ} (hκ : ∀ c d, κ c d ≤ 0) (hκL : ∀ c d, (c ∉ L ∨ d ∉ L) → κ c d = 0)
    (hκd : ∀ c, κ c c = 0) :
    ∑ x ∈ L ×ˢ L, κ x.1 x.2 - ∑ c ∈ S, κ c (τ c) - ∑ c ∈ S, κ (τ c) c
      ≤ ∑ c ∈ S, ∑ d ∈ T with d ≠ τ c, κ c d := by
  have h1 : ∀ c ∈ S, ∑ d ∈ T with d ≠ τ c, κ c d = ∑ d ∈ T, κ c d - κ c (τ c) := by
    intro c hc
    rw [Finset.filter_ne', Finset.sum_erase_eq_sub (hτ.mapsTo hc)]
  have h2 : ∑ c ∈ S, ∑ d ∈ T, κ c d = ∑ x ∈ S ×ˢ T, κ x.1 x.2 :=
    (Finset.sum_product S T (fun x => κ x.1 x.2)).symm
  have h3 : ∑ c ∈ S, κ (τ c) c
      = ∑ x ∈ (S.filter (fun c => τ c ≠ c)).image (fun c => (τ c, c)), κ x.1 x.2 := by
    rw [Finset.sum_image (fun a _ b _ h => (Prod.ext_iff.1 h).2), Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : τ c = c
    · simp [h, hκd]
    · simp [h]
  have hdisj : Disjoint (S ×ˢ T) ((S.filter (fun c => τ c ≠ c)).image (fun c => (τ c, c))) := by
    rw [Finset.disjoint_right]
    intro x hx hx'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    rw [mem_filter] at hc
    exact tau_not_mem hτ hτI hc.1 hc.2 (Finset.mem_product.1 hx').1
  have h4 : ∑ x ∈ L ×ˢ L, κ x.1 x.2
      ≤ ∑ x ∈ (S ×ˢ T) ∪ (S.filter (fun c => τ c ≠ c)).image (fun c => (τ c, c)), κ x.1 x.2 :=
    sum_le_sum_of_nonpos_supp (fun x => hκ x.1 x.2)
      (fun x hx => hκL x.1 x.2 (by rw [Finset.mem_product] at hx; tauto))
  rw [Finset.sum_union hdisj, ← h2, ← h3] at h4
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
  linarith

end Tau

end Outerplanar.Wecc
