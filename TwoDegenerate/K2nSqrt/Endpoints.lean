/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import TwoDegenerate.K2nSqrt.Main
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Two endpoints for the four hub-pair classes

An argument developed in this project. Hold the list omission parameter fixed
and interpolate in the ratio of the two ordinary fibre counts. This allows
the endpoint estimates to be proved without splitting into analytic regimes.
-/

namespace SimpleGraph.TwoDegenerate.K2nSqrt

open Real Finset

/-- Interpolate any exponential whose decay rate lies between zero and L. -/
private lemma chord {n N L d t c : ℝ} (hL : 0 < L) (hd : 0 ≤ d) (hd' : d ≤ L)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hz : exp (-(n*L)) = (1-t) + t * exp (-(N*L))) :
    (1-t) * exp c + t * exp (-(N*d)+c) ≤ exp (-(n*d)+c) := by
  have h := (Real.concaveOn_rpow (div_nonneg hd hL.le) ((div_le_one hL).mpr hd')).2
    (show (1:ℝ) ∈ Set.Ici 0 from (zero_le_one : (0:ℝ) ≤ 1))
    (show exp (-(N*L)) ∈ Set.Ici 0 from (exp_pos _).le)
    (sub_nonneg.mpr ht') ht (by ring)
  simp only [smul_eq_mul, mul_one, one_rpow, ← hz] at h
  have e (x : ℝ) : exp (-(x*L)) ^ (d/L) = exp (-(x*d)) := by
    rw [Real.rpow_def_of_pos (exp_pos _), log_exp]
    congr 1
    field_simp
  rw [e, e] at h
  rw [exp_add, exp_add]
  nlinarith only [mul_le_mul_of_nonneg_right h (exp_pos c).le]

lemma interpolate {k r n N l d w : ℝ} (hl : 0 < l) (hd : 0 ≤ d)
    (hn : 0 ≤ n) (hn' : n ≤ N) (hN : 0 < N) (hr : 0 ≤ r) (hs : r ≤ k)
    (h₀ : target k 0 0 ≤ lowerG k r 0 0 (d/l) w)
    (h₁ : target k (N*l) (N*d) ≤ lowerG k r (N*l) (N*d) (d/l) w) :
    target k (n*l) (n*d) ≤ lowerG k r (n*l) (n*d) (d/l) w := by
  let L := l+d
  have hL : 0 < L := by unfold L; linarith
  have hden : 0 < 1-exp (-(N*L)) := sub_pos.mpr (exp_lt_one_iff.mpr (by
    exact neg_neg_of_pos (mul_pos hN hL)))
  let t := (1-exp (-(n*L))) / (1-exp (-(N*L)))
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg hn hL.le)))) hden.le
  have ht' : t ≤ 1 := (div_le_one hden).mpr (sub_le_sub_left
    (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hn' hL.le))) _)
  have hz : exp (-(n*L)) = (1-t) + t * exp (-(N*L)) := by
    have h := div_mul_cancel₀ (1-exp (-(n*L))) hden.ne'
    change t * (1-exp (-(N*L))) = _ at h
    linarith
  have hc := chord (d := d/4) (c := -(r/(k-r)*(1+3*(d/l)/4)*w))
    hL (by positivity) (by unfold L; linarith) ht ht' hz
  have hm := chord (d := l/2+d) (c := (1-r/(2*(k-r)))*w)
    hL (by positivity) (by unfold L; linarith) ht ht' hz
  have ho : exp (-(n*L)+(2+d/l)*w) =
      (1-t)*exp ((2+d/l)*w)+t*exp (-(N*L)+(2+d/l)*w) := by
    rw [exp_add, hz, exp_add]; ring
  have hP := mul_le_mul_of_nonneg_left hc (sq_nonneg (k-r))
  have hM := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*r*(k-r) from
    mul_nonneg (by positivity) (sub_nonneg.mpr hs))
  simp only [lowerG, target, neg_zero, sub_zero, zero_div, zero_add, exp_zero, mul_one,
    zero_sub] at h₀ h₁ ⊢
  unfold L at hz ho
  rw [show -(n*l)-n*d = -(n*(l+d)) by ring, ho, hz]
  -- Normalize the exponents before taking the weighted sum.
  ring_nf at hP hM h₀ h₁ ⊢
  linarith only [hP,hM,mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left h₁ ht]

private lemma start_endpoint {k r a w : ℝ} (hk : 6 ≤ k) (hr : 0 ≤ r) (hr1 : r = 0 ∨ 1 ≤ r)
    (ha : 0 ≤ a) (ha' : a ≤ 1/4) (hw : 0 ≤ w) (hs' : 0 < k-r) :
    target k 0 0 ≤ lowerG k r 0 0 a w := by
  have hh : 0 ≤ r*(r-1) := by
    by_cases h : 1 ≤ r
    · exact mul_nonneg hr (sub_nonneg.mpr h)
    · rw [hr1.resolve_right h]; simp
  have hD := mul_le_mul_of_nonneg_left (add_one_le_exp w) hr
  have hP := mul_le_mul_of_nonneg_left (add_one_le_exp (-(r/(k-r)*(1+3*a/4)*w)))
    (sq_nonneg (k-r))
  have hO := mul_le_mul_of_nonneg_left (add_one_le_exp ((2+a)*w)) hh
  have hM := mul_le_mul_of_nonneg_left (add_one_le_exp ((1-r/(2*(k-r)))*w))
    (show 0 ≤ 2*r*(k-r) from mul_nonneg (by positivity) hs'.le)
  have slope : 0 ≤ k-1+a*(r-1-3*(k-r)/4) := by
    nlinarith [mul_nonneg ha hr, mul_le_mul_of_nonneg_right ha' (show 0 ≤ k by linarith)]
  simp only [lowerG, target, neg_zero, sub_zero, zero_div, zero_add, exp_zero, mul_one, zero_sub]
  have h := add_le_add (add_le_add (add_le_add hD hP) hO) hM
  refine le_trans ?_ h
  field_simp
  nlinarith only [mul_nonneg (mul_nonneg hr hw) slope]

lemma tail_bound {k x : ℝ} (hk : 6 ≤ k) (hx : 5/3*(k-1) ≤ x) :
    k*(k-1)*exp (-x) ≤ 1/8 := by
  have h : 0 ≤ k-1 := by linarith
  have h₁ := pow_div_factorial_le_exp x (by linarith) 5
  norm_num [Nat.factorial] at h₁
  have h₂ := pow_le_pow_left₀ (show 0 ≤ 5/3*(k-1) by linarith) hx 5
  have h₃ := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (show (0:ℝ) ≤ 5 by norm_num) (show 5 ≤ k-1 by linarith) 3)
    (sq_nonneg (k-1))
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  nlinarith only [h₁,h₂,h₃,mul_nonneg h (show 0 ≤ k-6 by linarith)]

lemma private_bound {s r a y w z : ℝ} (hs : 2 ≤ s) (hr : 0 ≤ r)
    (ha : 1 ≤ a) (ha' : a ≤ 1+3/16) (hz0 : 0 ≤ z)
    (hy : z ≤ log 2 - y - (a-1)^2) :
    r+s+z ≤ r * exp w + s^2*exp (-y-r/s*a*w) := by
  have hs0 : 0 < s := by linarith
  have ha0 : 0 < a := by linarith
  have hlog : a-1-(a-1)^2 ≤ log a := by
    have h := log_le_sub_one_of_pos (inv_pos.mpr ha0)
    rw [log_inv] at h
    have h' := mul_le_mul_of_nonneg_right h ha0.le
    rw [sub_mul, inv_mul_cancel₀ ha0.ne'] at h'
    apply le_of_mul_le_mul_right _ ha0
    nlinarith only [h', mul_nonneg (sq_nonneg (a-1)) (sub_nonneg.mpr ha)]
  have hls := log_le_log (by norm_num) hs
  have bound : a + z ≤ 1 + log a + log s - y := by
    linarith
  have h := linear_add_exp_ge ha0 hs0 (show 0 < s^2*exp (-y) by positivity) (r/s*w)
  rw [show a*(s^2*exp (-y))/s = a*s*exp (-y) by field_simp,
    log_mul (by positivity) (by positivity), log_mul ha0.ne' hs0.ne', log_exp,
    show s*(r/s*w) = r*w by field_simp,
    mul_assoc (s^2), ← exp_add, show -y + -(a*(r/s*w)) = -y-r/s*a*w by ring] at h
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp w) hr
  have hz : s+z ≤ s/a*(1+(log a+log s + -y)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha0]
    nlinarith only [mul_le_mul_of_nonneg_left bound hs0.le,
      mul_nonneg (show 0 ≤ s-a by linarith) hz0]
  linarith only [hz,he,h]

lemma rate_bounds {k : ℕ} (hk : 6 ≤ k) :
    del k / ell k ≤ 1/4 ∧ ((k:ℝ)-1)^2 * del k ≤ 25/24 := by
  have h : (6:ℝ) ≤ k := by exact_mod_cast hk
  have hk3 : 3 ≤ k := by omega
  have hk0 : (0:ℝ) < k := by linarith
  have hkp : (0:ℝ) < k-2 := by linarith
  constructor
  · rw [div_le_iff₀ (ell_pos hk3)]
    refine (del_le hk3).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
      (ell_ge hk3) (by norm_num : (0:ℝ) ≤ 1/4)))
    field_simp
    linarith
  · refine (mul_le_mul_of_nonneg_left (del_le hk3) (sq_nonneg _)).trans ?_
    field_simp
    nlinarith

lemma target_tail {k : ℕ} {n : ℝ} (hk : 6 ≤ k) (hn : 2*((k:ℝ)-1)^2 ≤ n) :
    target k (n*ell k) (n*del k) ≤ k+1/8 := by
  have h : (6:ℝ) ≤ k := by exact_mod_cast hk
  have hk3 : 3 ≤ k := by omega
  have hk0 : (0:ℝ) < k := by linarith
  have hn0 : 0 ≤ n := by nlinarith [sq_nonneg ((k:ℝ)-1)]
  have hx : 5/3*((k:ℝ)-1) ≤ n*ell k := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ell_ge hk3) hn0)
    field_simp
    nlinarith
  unfold target
  rw [show -(n*ell k)-n*del k = -(n*ell k+n*del k) by ring]
  exact add_le_add_right (tail_bound h (by linarith [mul_nonneg hn0 (del_nonneg hk3)])) _

/-- The endpoint at twice the square for positive intersection, and four times
the square for disjoint hubs. The latter will allow a single periodic witness. -/
theorem two_endpoints {k : ℕ} {r n w : ℝ} (hk : 6 ≤ k) (hn : 0 ≤ n)
    (hr : r = 0 ∨ 1 ≤ r) (hs : 2 ≤ (k:ℝ)-r) (hw : 0 ≤ w)
    (hlim : n ≤ if r = 0 then 4*((k:ℝ)-1)^2 else 2*((k:ℝ)-1)^2) :
    target k (n*ell k) (n*del k) ≤
      lowerG k r (n*ell k) (n*del k) (del k/ell k) w := by
  have h : (6:ℝ) ≤ k := by exact_mod_cast hk
  have hk3 : 3 ≤ k := by omega
  have hl := ell_pos hk3
  have hd := del_nonneg hk3
  have hr0 : 0 ≤ r := by rcases hr with e|e <;> linarith
  have hkm : (0:ℝ) < k-1 := by linarith
  obtain ⟨ha,hb⟩ := rate_bounds hk
  have ha0 := div_nonneg hd hl.le
  refine interpolate hl hd hn hlim (by split <;> positivity) hr0 (by linarith)
    (start_endpoint h hr0 hr ha0 ha hw (by linarith)) ?_
  split
  · next e =>
    subst r
    refine (target_tail hk (by nlinarith [sq_nonneg ((k:ℝ)-1)])).trans ?_
    simp only [lowerG, zero_mul, zero_div, sub_zero, mul_zero, add_zero, zero_add]
    have he : 1/4 ≤ exp (-(4*((k:ℝ)-1)^2 * del k / 4)) := by
      have hlog := log_two_gt_d9
      rw [show (1:ℝ)/4 = exp (-(log 2 + log 2)) by
        rw [exp_neg, exp_add, exp_log (by norm_num)]; norm_num]
      exact exp_le_exp.mpr (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left he (sq_nonneg (k:ℝ))]
  · next e =>
    have hr1 := hr.resolve_left e
    refine (target_tail hk le_rfl).trans ?_
    simp only [lowerG]
    have hp := private_bound (r := r) (w := w) (y := 2*((k:ℝ)-1)^2 * del k / 4)
      hs hr0 (by linarith : 1 ≤ 1+3*(del k/ell k)/4) (by linarith)
      (by norm_num : (0:ℝ) ≤ 1/8) (by
        nlinarith [log_two_gt_d9, mul_nonneg ha0 (sub_nonneg.mpr ha)])
    have hO := mul_nonneg (mul_nonneg hr0 (sub_nonneg.mpr hr1))
      (exp_pos (-(2*((k:ℝ)-1)^2*ell k)-2*((k:ℝ)-1)^2*del k+(2+del k/ell k)*w)).le
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg
      (mul_nonneg (by positivity) (show 0 ≤ (k:ℝ)-r by linarith)) (exp_pos _).le))
    linarith only [hp,hO]

end SimpleGraph.TwoDegenerate.K2nSqrt
