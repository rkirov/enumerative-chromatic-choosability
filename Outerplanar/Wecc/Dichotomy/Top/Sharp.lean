/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Top.LogState
import Outerplanar.Wecc.Dichotomy.Top.Ordered

/-!
# The threshold for topological minors is of order `t² / log t`

* `wecc_of_not_isTopMinor_log`: a finite graph without `K₂,ₜ` as a topological minor is weighted `k`-ECC if
  `k ≥ 10 ^ 60` and `4 * 10 ^ 8 * (t + 1) ^ 2 ≤ k * log k`;
* `eccAt_of_not_isTopMinor_log`: the same for ordinary enumerative chromatic-choosability;
* `threshold_top`: for `t ≥ 2` the smallest uniform threshold lies between `t ^ 2 / (13000 * log t)` and
  `10 ^ 60 * t ^ 2 / log t`. The lower bound is from `Ordered.lean`.

For ordinary minors the threshold is linear in `t`, see `Linear.lean`. The quadratic bound of `TopMinor.lean`
has the better constant unless `k` is astronomically large.

## Provenance

`Outerplanar/Wecc/LogTopological.md` (Codex) for the upper bound. Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset

variable {k t q h : ℕ}

/-! ### The numbers -/

/-- The choice of `h`, slightly more than `k ^ (1 / 100)`. -/
theorem exists_root (hk : 10 ^ 60 ≤ k) : ∃ h : ℕ, 4 ≤ h ∧ (10 : ℝ) ^ 18 * h ^ 20 ≤ k ∧
    Real.log k ≤ 100 * Real.log h := by
  have hkR : (10 : ℝ) ^ 60 ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hkR
  set x : ℝ := (k : ℝ) ^ (1 / 100 : ℝ) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos hk0 _
  have hx1 : x ^ 100 = k := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hk0.le]; norm_num
  have hx3 : 3 < x := by
    by_contra! hc
    have h1 := pow_le_pow_left₀ hx0.le hc 100
    rw [hx1] at h1
    have h2 : (3 : ℝ) ^ 100 < 10 ^ 60 := by norm_num
    linarith
  refine ⟨⌈x⌉₊, ?_, ?_, ?_⟩
  · exact Nat.lt_ceil.mpr (by exact_mod_cast hx3)
  · have h1 : (⌈x⌉₊ : ℝ) ≤ 2 * x := by linarith [Nat.ceil_lt_add_one hx0.le]
    have h4 : (4 : ℝ) ≤ ⌈x⌉₊ := by exact_mod_cast Nat.lt_ceil.mpr (by exact_mod_cast hx3)
    set H : ℝ := (⌈x⌉₊ : ℝ)
    have h2 := pow_le_pow_left₀ (by linarith) h1 100
    rw [mul_pow, hx1] at h2
    have h3 := pow_le_pow_left₀ (by norm_num) h4 80
    have h5 : H ^ 100 = H ^ 20 * H ^ 80 := by ring
    have h6 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ H ^ 20 by positivity)
    have h7 : (10 : ℝ) ^ 18 * 2 ^ 100 ≤ 4 ^ 80 := by norm_num
    have h8 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ H ^ 20 by positivity)
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 2 ^ 100 by positivity)
    linarith
  · have h1 : Real.log k = 100 * Real.log x := by rw [← hx1, Real.log_pow]; norm_num
    rw [h1]
    linarith [Real.log_le_log hx0 (Nat.le_ceil x)]

/-- The main smallness estimate. -/
theorem root_le (h4 : 4 ≤ h) (hk : (10 : ℝ) ^ 18 * h ^ 20 ≤ k)
    (hq : 10 ^ 6 * (q : ℝ) ^ 2 ≤ k * Real.log h) : 10 ^ 8 * (h : ℝ) ^ 9 * q ≤ k := by
  have hh : (4 : ℝ) ≤ h := by exact_mod_cast h4
  have hk0 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
  have h1 : Real.log h ≤ h := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h2 := hq.trans (mul_le_mul_of_nonneg_left h1 hk0.le)
  refine le_of_sq_le_sq ?_ hk0.le
  have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 10 ^ 10 * h ^ 18 by positivity)
  have h5 : (10 : ℝ) ^ 10 * h ^ 19 ≤ k := by
    refine le_trans ?_ hk
    have : (h : ℝ) ^ 19 ≤ h ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith [pow_pos (show (0 : ℝ) < h by linarith) 19]
  have h6 := mul_le_mul_of_nonneg_right h5 hk0.le
  nlinarith

theorem logNum_of (h4 : 4 ≤ h) (hk0 : 0 < k) (htq : t + 1 ≤ q) (hroot : 10 ^ 8 * (h : ℝ) ^ 9 * q ≤ k)
    (hq : 10 ^ 6 * (q : ℝ) ^ 2 ≤ k * Real.log h) : LogNum k h t q := by
  have : NeZero k := ⟨hk0.ne'⟩
  have hk : (0 : ℝ) < k := by exact_mod_cast hk0
  have hh : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have ht : (t : ℝ) ≤ q := by exact_mod_cast (show t ≤ q by omega)
  set p : ℝ := q / k with hp
  have hp0 : 0 ≤ p := by positivity
  have hqp : (q : ℝ) = p * k := by rw [hp]; field_simp
  have key : ∀ n ≤ 9, (h : ℝ) ^ n * p ≤ 1 / 10 ^ 8 := fun n hn => by
    have h1 : (h : ℝ) ^ n ≤ h ^ 9 := pow_le_pow_right₀ hh hn
    have h2 := mul_le_mul_of_nonneg_right h1 hp0
    refine h2.trans ?_
    rw [hp, ← mul_div_assoc, div_le_div_iff₀ hk (by positivity)]
    linarith
  have k0 : p ≤ 1 / 10 ^ 8 := by simpa using key 0 (by norm_num)
  have k1 : (h : ℝ) * p ≤ 1 / 10 ^ 8 := by simpa using key 1 (by norm_num)
  have k2 := key 2 (by norm_num)
  have k3 := key 3 (by norm_num)
  have k4 := key 4 (by norm_num)
  have k6 := key 6 (by norm_num)
  have pp : ∀ n ≤ 9, (h : ℝ) ^ n * p * p ≤ 1 / 10 ^ 8 := fun n hn =>
    (mul_le_of_le_one_right (by positivity) (k0.trans (by norm_num))).trans (key n hn)
  refine ⟨by omega, ⟨zh_nonneg, ?_, htq⟩, ?_, ?_, ?_⟩
  · have e : 16 * zh k h * q = 25344 * (h ^ 2 * p) := by unfold zh; rw [hp]; ring
    rw [e]; linarith
  · have e : 192 * (h : ℝ) * zh k h * q ^ 2 / k + 6 * q / k = 304128 * (h ^ 3 * p * p) + 6 * p := by
      unfold zh; rw [hp]; ring
    rw [e]; linarith [pp 3 (by norm_num)]
  · have e : 4 * (h : ℝ) * (rh k h * (16 * zh k h * q ^ 2) + q * (4 / k + rh k h))
        = 4866048 * (h ^ 6 * p * p) + 16 * (h * p) + 192 * (h ^ 4 * p) := by
      unfold zh rh; rw [hp]; ring
    rw [e]; linarith [pp 6 (by norm_num)]
  · have hX : (q : ℝ) ^ 2 / k ≤ Real.log h / 10 ^ 6 := by
      rw [div_le_div_iff₀ hk (by positivity)]; linarith
    set X : ℝ := q ^ 2 / k with hXdef
    have hX0 : 0 ≤ X := by positivity
    have htk : (h : ℝ) ^ 3 * (t / k) ≤ 1 / 10 ^ 8 :=
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht hk.le) (by positivity)).trans k3
    have e : clo k h t q = X * (307200 + 136249344 * (h ^ 3 * (t / k))
        + 272498688 * (h ^ 3 * p) + 3853910016 * (h ^ 4 * p)) := by
      unfold clo zh; rw [hp, hXdef]; ring
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left (show 307200 + 136249344 * ((h : ℝ) ^ 3 * (t / k))
        + 272498688 * (h ^ 3 * p) + 3853910016 * (h ^ 4 * p) ≤ 400000 by linarith) hX0
    have h2 : 0 ≤ Real.log h := Real.log_nonneg hh
    linarith

/-! ### The theorems -/

section Graph

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The threshold `t² / log t`.** A finite graph without `K₂,ₜ` as a topological minor is weighted `k`-ECC if
`k ≥ 10 ^ 60` and `k * log k` is at least a constant times `(t + 1) ^ 2`. -/
theorem wecc_of_not_isTopMinor_log (hG : ¬ IsTopMinor (completeBipartiteGraph (Fin 2) (Fin t)) G)
    (hk : 10 ^ 60 ≤ k) (ht : 4 * 10 ^ 8 * ((t : ℝ) + 1) ^ 2 ≤ k * Real.log k) : WECC G k := by
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk
  have : NeZero k := ⟨hk0.ne'⟩
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  obtain ⟨h, h4, h20, hlog⟩ := exists_root hk
  have hh : (4 : ℝ) ≤ h := by exact_mod_cast h4
  have hq : 10 ^ 6 * ((2 * t + 2 : ℕ) : ℝ) ^ 2 ≤ k * Real.log h := by
    have := mul_le_mul_of_nonneg_left hlog hkR.le
    push_cast
    linarith
  have hroot := root_le h4 h20 hq
  have N := logNum_of (t := t) h4 hk0 (by omega) hroot hq
  set Q : ℝ := ((2 * t + 2 : ℕ) : ℝ) with hQ
  have hQ1 : 1 ≤ Q := by rw [hQ]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) t]
  have hsmall : 4 * 10 ^ 11 * ((h : ℝ) ^ 3 * Q) ≤ k := by
    have h1 : (4 : ℝ) ^ 6 ≤ h ^ 6 := pow_le_pow_left₀ (by norm_num) hh 6
    have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ h ^ 3 * Q by positivity)
    have h3 : 10 ^ 8 * (h : ℝ) ^ 9 * Q = 10 ^ 8 * (h ^ 6 * (h ^ 3 * Q)) := by ring
    have h5 : 0 ≤ (h : ℝ) ^ 3 * Q := by positivity
    linarith
  have hh2 : (h : ℝ) ^ 2 * Q ≤ h ^ 3 * Q :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) (by linarith)
  have hh3 : Q ≤ (h : ℝ) ^ 3 * Q := le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by linarith))
  obtain ⟨E, hO⟩ := exists_orients G
  have hE := logEdgeEstimate (E := E) N (by linarith) (by
    rw [div_le_iff₀ hkR]; unfold logC; linarith) (fun h => hG h.isTopMinor) hO
  refine wecc_of_edgeEstimate_log hO ?_ ?_ hE
  · unfold logC
    have : (1 : ℝ) ≤ h ^ 2 := one_le_pow₀ (by linarith)
    nlinarith
  · have h1 : Real.log h ≤ h - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have h2 : 1 + Real.log k ≤ 100 * h := by linarith
    unfold logC
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 197 * (4 * 10 ^ 6 * (h : ℝ) ^ 2 * Q) by positivity)
    refine h3.trans ?_
    linarith

/-- The same for ordinary enumerative chromatic-choosability. -/
theorem eccAt_of_not_isTopMinor_log (hG : ¬ IsTopMinor (completeBipartiteGraph (Fin 2) (Fin t)) G)
    (hk : 10 ^ 60 ≤ k) (ht : 4 * 10 ^ 8 * ((t : ℝ) + 1) ^ 2 ≤ k * Real.log k) : G.ECCAt k :=
  (wecc_of_not_isTopMinor_log hG hk ht).eccAt

end Graph

/-- **The order of the threshold for topological minors.** All graphs without `K₂,ₜ` as a topological minor are
`k`-ECC for `k ≥ 10 ^ 60 * t ^ 2 / log t`, and no uniform threshold is smaller than
`t ^ 2 / (13000 * log t)`. -/
theorem threshold_top (ht : 2 ≤ t) :
    (∀ k : ℕ, 10 ^ 60 * (t : ℝ) ^ 2 / Real.log t ≤ k → ClassECCAt
      (fun G => ¬ IsTopMinor (completeBipartiteGraph (Fin 2) (Fin t)) G) k) ∧
    ∀ K ≥ 1, (∀ k ≥ K, ClassECCAt
      (fun G => ¬ IsTopMinor (completeBipartiteGraph (Fin 2) (Fin t)) G) k) →
        (t : ℝ) ^ 2 / (13000 * Real.log t) ≤ K := by
  have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hl2 := Real.log_two_gt_d9
  have hl : 1 / 2 < Real.log t := by
    have := Real.log_le_log two_pos ht2; linarith
  have hl0 : 0 < Real.log t := by linarith
  have hlt : Real.log t ≤ t := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  constructor
  · intro k hk V _ _ G _ hG
    rw [div_le_iff₀ hl0] at hk
    have h1 : (10 : ℝ) ^ 60 * t ≤ k := by
      refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < t by linarith)
      have := mul_le_mul_of_nonneg_left hlt (Nat.cast_nonneg (α := ℝ) k)
      linarith
    have h2 : (10 : ℝ) ^ 60 ≤ k := by linarith
    have h3 : Real.log t ≤ Real.log k := Real.log_le_log (by linarith) (by linarith)
    refine eccAt_of_not_isTopMinor_log hG (by exact_mod_cast h2) ?_
    have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) k)
    have h5 : ((t : ℝ) + 1) ^ 2 ≤ (2 * t) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h6 : (0 : ℝ) ≤ t ^ 2 := by positivity
    linarith
  · intro K hK h
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have h1 := sq_lt_of_threshold_top (K := 17 * K) (by omega) fun k hk => h k (by omega)
    push_cast at h1
    rw [div_le_iff₀ (by positivity)]
    by_contra! hc
    -- `K` is small compared with `t²`
    have h2 : (K : ℝ) ≤ t ^ 2 / 6500 := by
      rw [le_div_iff₀ (by norm_num)]; nlinarith
    have h3 : 17 * (K : ℝ) + 3 ≤ 20 * K := by linarith
    have h4 : 17 * (K : ℝ) + 3 ≤ t ^ 2 := by nlinarith
    have h5 : Real.log (17 * K + 3) ≤ 2 * Real.log t := by
      have := Real.log_le_log (show (0 : ℝ) < 17 * K + 3 by positivity) h4
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    have h6 := mul_le_mul h3 h5 (Real.log_nonneg (by linarith)) (by positivity)
    linarith

end Outerplanar.Wecc.Dichotomy

#print axioms Outerplanar.Wecc.Dichotomy.wecc_of_not_isTopMinor_log
#print axioms Outerplanar.Wecc.Dichotomy.eccAt_of_not_isTopMinor_log
#print axioms Outerplanar.Wecc.Dichotomy.threshold_top
