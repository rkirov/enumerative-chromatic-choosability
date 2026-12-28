/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Removing one vertex: the inequalities in one variable

See `Outerplanar/Wecc/VertexRemoval.md`. A vertex `z` of degree `s ≤ 3` is removed, `n = k - s`.
`p` is the weight of a colour at `z`; for nearly critical weights it is at most `1.01 / n`.

Formalized by Claude.
-/

namespace Outerplanar.Wecc.VertexRemoval

open Real

/-- `k - s`. -/
noncomputable def nn (s k : ℕ) : ℝ := (k : ℝ) - s
/-- The slope of the tangent line. -/
noncomputable def lam (s k : ℕ) : ℝ := (k : ℝ) ^ 2 / nn s k
/-- The upper bound for the weights at `z`. -/
noncomputable def rb (s k : ℕ) : ℝ := 101 / 100 / nn s k
/-- What `s - 1` neighbours leave at `z`. -/
noncomputable def aa (s k : ℕ) : ℝ := 1 - ((s : ℝ) - 1) * rb s k
/-- The inverse of the upper bound for the marginals. -/
noncomputable def kp (k : ℕ) : ℝ := (k : ℝ) - 1 / 100
/-- The share left at a light end after two colours are forbidden. -/
noncomputable def eta (s k : ℕ) : ℝ := 1 - 2 / (1 + (kp k - 3) * (1 - rb s k / aa s k))
/-- `n (k - 2)`. -/
noncomputable def MM (s k : ℕ) : ℝ := nn s k * ((k : ℝ) - 2)
/-- The share of the `H`-term given away at a missing colour. -/
noncomputable def dl (s k : ℕ) : ℝ := 1 / MM s k
/-- The share received by one pair. -/
noncomputable def dl' (s k : ℕ) : ℝ := dl s k * (1 - dl s k / 2)
/-- The gain of a missing colour. -/
noncomputable def gg (s k : ℕ) (p : ℝ) : ℝ :=
  -log p + lam s k * p - log (nn s k) - k / nn s k
/-- The gain of a present colour. -/
noncomputable def ff (s k : ℕ) (p : ℝ) : ℝ := log (1 - s * p) + gg s k p

/-- The admissible pairs of a degree and a number of colours. -/
def Adm (s k : ℕ) : Prop := (s = 1 ∧ 6 ≤ k) ∨ (s = 2 ∧ 6 ≤ k) ∨ (s = 3 ∧ 8 ≤ k)

theorem Adm.six {s k : ℕ} (h : Adm s k) : 6 ≤ k := by unfold Adm at h; omega
theorem Adm.s_le {s k : ℕ} (h : Adm s k) : s ≤ 3 := by unfold Adm at h; omega
theorem Adm.s_pos {s k : ℕ} (h : Adm s k) : 1 ≤ s := by unfold Adm at h; omega

/-- `s ≤ 0.6 n`. -/
theorem Adm.s_le_nn {s k : ℕ} (h : Adm s k) : (s : ℝ) ≤ 3 / 5 * nn s k := by
  unfold nn
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
    · have : ((_ : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr h
      push_cast at this ⊢
      linarith

theorem Adm.nn_ge {s k : ℕ} (h : Adm s k) : 4 ≤ nn s k := by
  unfold nn
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
    · have : ((_ : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr h
      push_cast at this ⊢
      linarith

theorem Adm.nn_pos {s k : ℕ} (h : Adm s k) : 0 < nn s k := by linarith [h.nn_ge]

theorem Adm.rb_pos {s k : ℕ} (h : Adm s k) : 0 < rb s k := div_pos (by norm_num) h.nn_pos

theorem Adm.s_rb {s k : ℕ} (h : Adm s k) : (s : ℝ) * rb s k ≤ 606 / 1000 := by
  have h1 := h.s_le_nn
  have h2 := h.nn_pos
  unfold rb
  rw [← mul_div_assoc, div_le_iff₀ h2]
  linarith

theorem Adm.aa_sub {s k : ℕ} (h : Adm s k) : 394 / 1000 ≤ aa s k - rb s k := by
  have := h.s_rb
  unfold aa
  linarith

theorem Adm.aa_pos {s k : ℕ} (h : Adm s k) : 0 < aa s k := by linarith [h.aa_sub, h.rb_pos]

theorem Adm.k_ge {s k : ℕ} (h : Adm s k) : (6 : ℝ) ≤ k := by exact_mod_cast h.six

theorem Adm.MM_ge {s k : ℕ} (h : Adm s k) : 16 ≤ MM s k := by
  have := h.nn_ge
  have := h.k_ge
  unfold MM
  nlinarith

theorem Adm.dl_pos {s k : ℕ} (h : Adm s k) : 0 < dl s k :=
  div_pos one_pos (by linarith [h.MM_ge])

theorem Adm.dl_le {s k : ℕ} (h : Adm s k) : dl s k ≤ 1 / 16 :=
  one_div_le_one_div_of_le (by norm_num) h.MM_ge

theorem Adm.dl'_pos {s k : ℕ} (h : Adm s k) : 0 < dl' s k :=
  mul_pos h.dl_pos (by linarith [h.dl_le])

/-! ### Present colours -/

/-- `log v ≤ (1 + x)(v - 1) / (1 + x v)` for `0 < v ≤ 1 / x²`. -/
theorem log_le_moebius {x v : ℝ} (hx : 0 < x) (hx1 : x < 1) (hv : 0 < v) (hvx : x ^ 2 * v ≤ 1) :
    log v ≤ (1 + x) * (v - 1) / (1 + x * v) := by
  set φ : ℝ → ℝ := fun v => (1 + x) * (v - 1) / (1 + x * v) - log v with hφ
  have hd : ∀ w, 0 < w → HasDerivAt φ ((w - 1) * (1 - x ^ 2 * w) / ((1 + x * w) ^ 2 * w)) w := by
    intro w hw
    have h1 : (1 + x * w) ≠ 0 := by positivity
    have h2 : HasDerivAt (fun v : ℝ => (1 + x) * (v - 1)) (1 + x) w := by
      simpa using ((hasDerivAt_id w).sub_const 1).const_mul (1 + x)
    have h3 : HasDerivAt (fun v : ℝ => 1 + x * v) x w := by
      simpa using ((hasDerivAt_id w).const_mul x).const_add 1
    convert (h2.div h3 h1).sub (Real.hasDerivAt_log hw.ne') using 1
    field_simp
    ring
  have h1 : φ 1 = 0 := by simp [hφ]
  suffices 0 ≤ φ v by simp only [hφ] at this; linarith
  rcases le_total v 1 with hv1 | hv1
  · rw [← h1]
    refine (antitoneOn_of_deriv_nonpos (convex_Icc v 1) (fun w hw => ?_) (fun w hw => ?_)
      (fun w hw => ?_)) (Set.left_mem_Icc.mpr hv1) (Set.right_mem_Icc.mpr hv1) hv1
    · exact (hd w (hv.trans_le hw.1)).continuousAt.continuousWithinAt
    · rw [interior_Icc] at hw
      exact (hd w (hv.trans hw.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hw
      have hw0 := hv.trans hw.1
      rw [(hd w hw0).deriv]
      refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith [hw.2]) ?_)
        (by positivity)
      nlinarith [hw.2]
  · rw [← h1]
    refine (monotoneOn_of_deriv_nonneg (convex_Icc 1 v) (fun w hw => ?_) (fun w hw => ?_)
      (fun w hw => ?_)) (Set.left_mem_Icc.mpr hv1) (Set.right_mem_Icc.mpr hv1) hv1
    · exact (hd w (one_pos.trans_le hw.1)).continuousAt.continuousWithinAt
    · rw [interior_Icc] at hw
      exact (hd w (one_pos.trans hw.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hw
      have hw0 := one_pos.trans hw.1
      rw [(hd w hw0).deriv]
      refine div_nonneg (mul_nonneg (by linarith [hw.1]) ?_) (by positivity)
      nlinarith [hw.2, sq_nonneg x, mul_le_mul_of_nonneg_left hw.2.le (sq_nonneg x)]

theorem ff_nonneg {s k : ℕ} (h : Adm s k) {p : ℝ} (hp : 0 < p) (hpr : p ≤ rb s k) :
    0 ≤ ff s k p := by
  have hn := h.nn_pos
  have hs : (1 : ℝ) ≤ s := by exact_mod_cast h.s_pos
  have hsn := h.s_le_nn
  set n := nn s k with hn'
  have hk : (k : ℝ) = n + s := by rw [hn', nn]; ring
  set x := (s : ℝ) / n with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 3 / 5 := by rw [hx, div_le_iff₀ hn]; exact hsn
  have hsx : (s : ℝ) = x * n := by rw [hx]; field_simp
  have hnp : n * p ≤ 101 / 100 := by
    have : n * p ≤ n * rb s k := mul_le_mul_of_nonneg_left hpr hn.le
    rw [rb, ← hn', mul_div_cancel₀ _ hn.ne'] at this
    exact this
  have hsp : 0 < 1 - s * p := by rw [hsx]; nlinarith
  set v := n * p / (1 - s * p) with hv
  have hv0 : 0 < v := by positivity
  have hvx : x ^ 2 * v ≤ 1 := by
    rw [hv, ← mul_div_assoc, div_le_one hsp, hsx]
    have h1 : 0 ≤ n * p := by positivity
    nlinarith [mul_nonneg h1 hx0.le, mul_nonneg h1 (sub_nonneg.mpr hx1),
      mul_nonneg (mul_nonneg h1 hx0.le) (sub_nonneg.mpr hx1)]
  have key := log_le_moebius hx0 (by linarith) hv0 hvx
  have h2 : (1 + x) * (v - 1) / (1 + x * v) = lam s k * p - k / n := by
    have h3 : (1 : ℝ) + x * v = 1 / (1 - s * p) := by
      rw [hv, hsx]; rw [hsx] at hsp; field_simp; ring
    rw [h3, hv, lam, ← hn', hk, hx]
    field_simp
    ring
  have h4 : log v = log n + log p - log (1 - s * p) := by
    rw [hv, log_div (by positivity) hsp.ne', log_mul hn.ne' hp.ne']
  rw [h2, h4] at key
  unfold ff gg
  rw [← hn']
  linarith

/-! ### Missing colours -/

/-- The least value of `gg`. -/
noncomputable def Gs (s k : ℕ) : ℝ := 2 * log (k / nn s k) - s / nn s k

theorem gg_eq {s k : ℕ} (h : Adm s k) {p : ℝ} (hp : 0 < p) :
    gg s k p = (lam s k * p - 1 - log (lam s k * p)) + Gs s k := by
  have hn := h.nn_pos
  have hk : (0 : ℝ) < k := by linarith [h.k_ge]
  have hl : 0 < lam s k := by unfold lam; positivity
  have h1 : (k : ℝ) / nn s k = 1 + s / nn s k := by
    have h0 : (k : ℝ) = nn s k + s := by unfold nn; ring
    rw [div_eq_iff hn.ne', add_mul, div_mul_cancel₀ _ hn.ne', one_mul]
    exact h0
  unfold gg Gs
  rw [log_mul hl.ne' hp.ne', h1]
  have h2 : log (lam s k) = 2 * log k - log (nn s k) := by
    rw [lam, log_div (by positivity) hn.ne', log_pow]; norm_num
  rw [← h1, h2, log_div hk.ne' hn.ne', h1]
  ring

theorem lam_pos {s k : ℕ} (h : Adm s k) : 0 < lam s k := by
  have hn := h.nn_pos
  have hk : (0 : ℝ) < k := by linarith [h.k_ge]
  unfold lam; positivity

/-- `log (1 + x) ≥ 2 x / (x + 2)` with `x = s / n`. -/
theorem Gs_ge {s k : ℕ} (h : Adm s k) : 4 * s / (2 * nn s k + s) - s / nn s k ≤ Gs s k := by
  have hn := h.nn_pos
  have hs : (1 : ℝ) ≤ s := by exact_mod_cast h.s_pos
  have h1 : (k : ℝ) / nn s k = 1 + s / nn s k := by
    have h0 : (k : ℝ) = nn s k + s := by unfold nn; ring
    rw [div_eq_iff hn.ne', add_mul, div_mul_cancel₀ _ hn.ne', one_mul]
    exact h0
  have h2 := Real.le_log_one_add_of_nonneg (x := s / nn s k) (by positivity)
  unfold Gs
  rw [h1]
  have h3 : 4 * (s : ℝ) / (2 * nn s k + s) = 2 * (2 * (s / nn s k) / (s / nn s k + 2)) := by
    field_simp
    ring
  linarith

theorem Gs_nonneg {s k : ℕ} (h : Adm s k) : 0 ≤ Gs s k := by
  refine le_trans ?_ (Gs_ge h)
  have hn := h.nn_pos
  have hs : (1 : ℝ) ≤ s := by exact_mod_cast h.s_pos
  have := h.s_le_nn
  rw [sub_nonneg, div_le_div_iff₀ hn (by positivity)]
  nlinarith

theorem sub_one_sub_log_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ u - 1 - log u := by
  linarith [Real.log_le_sub_one_of_pos hu]

theorem gg_nonneg {s k : ℕ} (h : Adm s k) {p : ℝ} (hp : 0 < p) : 0 ≤ gg s k p := by
  rw [gg_eq h hp]
  linarith [Gs_nonneg h, sub_one_sub_log_nonneg (mul_pos (lam_pos h) hp)]

theorem mul_log_one_sub_dl {s k : ℕ} (h : Adm s k) :
    -(MM s k / (MM s k - 1)) ≤ MM s k * log (1 - dl s k) := by
  have hM := h.MM_ge
  have h1 : 1 - dl s k = ((MM s k) / (MM s k - 1))⁻¹ := by
    unfold dl
    have : MM s k - 1 ≠ 0 := by linarith
    have : MM s k ≠ 0 := by linarith
    field_simp
  rw [h1, Real.log_inv]
  have h2 := Real.log_le_sub_one_of_pos (x := MM s k / (MM s k - 1))
    (div_pos (by linarith) (by linarith))
  have h3 : MM s k / (MM s k - 1) - 1 = 1 / (MM s k - 1) := by
    have : MM s k - 1 ≠ 0 := by linarith
    field_simp; ring
  rw [h3] at h2
  have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ MM s k)
  rw [mul_one_div] at h4
  linarith

/-- The reduction of the inequality for a missing colour to one about constants. -/
theorem missing_of {s k : ℕ} (h : Adm s k) {A s1 T Q : ℝ} (hA : A * (s * (s - 1)) = MM s k)
    (hs : 2 ≤ s) (hs1 : 1 ≤ s1 * (lam s k * (aa s k - rb s k)))
    (hT : ∀ u : ℝ, 0 < u → T ≤ A * (u - 1 - log u) - log u - s1 * u)
    (hQ0 : 0 < Q) (hQ : Q = lam s k * (dl' s k * aa s k * eta s k * (kp k - 2)))
    (hfin : 0 ≤ A * Gs s k + MM s k * log (1 - dl s k) + log Q + T)
    {p : ℝ} (hp : 0 < p) (hpr : p ≤ rb s k) :
    log p - log (dl' s k * aa s k * eta s k * (kp k - 2)) - log (1 - p / aa s k)
      ≤ MM s k * (gg s k p / (s * (s - 1)) + log (1 - dl s k)) := by
  have hl := lam_pos h
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hse : (0 : ℝ) < s * (s - 1) := mul_pos (by linarith) (by linarith)
  have hs1ne : (s : ℝ) - 1 ≠ 0 := by linarith
  have ha := h.aa_pos
  have hab := h.aa_sub
  have hap : 0 < aa s k - p := by linarith
  have h1 : -log (1 - p / aa s k) ≤ s1 * (lam s k * p) := by
    have h2 : 1 - p / aa s k = ((aa s k) / (aa s k - p))⁻¹ := by field_simp
    rw [h2, Real.log_inv, neg_neg]
    refine (Real.log_le_sub_one_of_pos (div_pos ha hap)).trans ?_
    have h3 : aa s k / (aa s k - p) - 1 = p / (aa s k - p) := by field_simp; ring
    rw [h3, div_le_iff₀ hap]
    have hs1' : 0 < s1 := by
      by_contra hc
      have : s1 * (lam s k * (aa s k - rb s k)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) (mul_nonneg hl.le (by linarith))
      linarith
    have h4 : s1 * (lam s k * (aa s k - rb s k)) ≤ s1 * (lam s k * (aa s k - p)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hl.le) hs1'.le
    nlinarith
  have hR : 0 < dl' s k * aa s k * eta s k * (kp k - 2) := by
    rw [hQ] at hQ0; exact (mul_pos_iff_of_pos_left hl).mp hQ0
  have h5 : log Q = log (lam s k) + log (dl' s k * aa s k * eta s k * (kp k - 2)) := by
    rw [hQ, log_mul hl.ne' hR.ne']
  have h6 : log p = log (lam s k * p) - log (lam s k) := by rw [log_mul hl.ne' hp.ne']; ring
  have h7 : MM s k * (gg s k p / (s * (s - 1))) = A * gg s k p := by
    rw [← hA]; field_simp
  have h8 := hT _ (mul_pos hl hp)
  rw [mul_add, h7, gg_eq h hp]
  linarith

/-- The first condition for a missing colour. -/
theorem share_nonneg_of {s k : ℕ} (h : Adm s k) {A : ℝ} (hA : A * (s * (s - 1)) = MM s k)
    (hs : 2 ≤ s) (hfin : 0 ≤ A * Gs s k + MM s k * log (1 - dl s k)) {p : ℝ} (hp : 0 < p) :
    0 ≤ gg s k p / (s * (s - 1)) + log (1 - dl s k) := by
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hse : (0 : ℝ) < s * (s - 1) := mul_pos (by linarith) (by linarith)
  have hs1ne : (s : ℝ) - 1 ≠ 0 := by linarith
  have hM : 0 < MM s k := by linarith [h.MM_ge]
  have hA0 : 0 < A := by rw [← hA] at hM; exact (mul_pos_iff_of_pos_right hse).mp hM
  have h7 : MM s k * (gg s k p / (s * (s - 1))) = A * gg s k p := by
    rw [← hA]; field_simp
  have h8 : A * Gs s k ≤ A * gg s k p := by
    refine mul_le_mul_of_nonneg_left ?_ hA0.le
    rw [gg_eq h hp]
    linarith [sub_one_sub_log_nonneg (mul_pos (lam_pos h) hp)]
  refine nonneg_of_mul_nonneg_right (a := MM s k) ?_ hM
  rw [mul_add, h7]; linarith

theorem tail_bound {A s1 u : ℝ} (hs1 : 0 ≤ s1) (hA : s1 < A) (hu : 0 < u) :
    -((1 + 2 * s1 + A * s1) / (A - s1)) ≤ A * (u - 1 - log u) - log u - s1 * u := by
  have hA0 : 0 < A := by linarith
  have hA1 : 0 < A - s1 := by linarith
  set u0 := (A + 1) / (A - s1) with hu0
  have hu0p : 0 < u0 := by positivity
  have h1 : log u ≤ u / u0 - 1 + (u0 - 1) := by
    have h2 := Real.log_le_sub_one_of_pos (div_pos hu hu0p)
    rw [log_div hu.ne' hu0p.ne'] at h2
    linarith [Real.log_le_sub_one_of_pos hu0p]
  have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ A + 1)
  have h4 : (A + 1) * (u / u0 - 1 + (u0 - 1)) = (A - s1) * u + (A + 1) ^ 2 / (A - s1) - 2 * (A + 1) := by
    rw [hu0]; field_simp; ring
  have h5 : (A + 1) ^ 2 / (A - s1) - 2 * (A + 1) + A = (1 + 2 * s1 + A * s1) / (A - s1) := by
    field_simp; ring
  rw [h4] at h3
  linarith

/-! ### The constants -/

theorem const_two {k : ℕ} (hk : 6 ≤ k) :
    53 / 100 ≤ lam 2 k * (dl' 2 k * aa 2 k * eta 2 k * (kp k - 2)) := by
  obtain ⟨m, hm, hkm⟩ : ∃ m : ℝ, 0 ≤ m ∧ (k : ℝ) = m + 6 :=
    ⟨k - 6, by have : ((6 : ℕ) : ℝ) ≤ k := Nat.cast_le.mpr hk
               push_cast at this; linarith, by ring⟩
  have h : lam 2 k * (dl' 2 k * aa 2 k * eta 2 k * (kp k - 2))
      = ((m + 6) ^ 2 * (2 * (m + 4) ^ 2 - 1) * (m + 299 / 100) * (m + 98 / 100) * (m + 399 / 100))
        / (2 * (m + 4) ^ 6 * (m + 298 / 100)) := by
    have h2 : 1 - rb 2 k / aa 2 k = (m + 198 / 100) / (m + 299 / 100) := by
      unfold aa rb nn; rw [hkm]; push_cast
      have : (m + 6 - 2 : ℝ) ≠ 0 := by linarith
      have : (1 - (2 - 1) * (101 / 100 / (m + 6 - 2)) : ℝ) = (m + 299 / 100) / (m + 6 - 2) := by
        field_simp; ring
      rw [this]; field_simp; ring
    have h3 : eta 2 k = (m + 98 / 100) / (m + 298 / 100) := by
      unfold eta kp; rw [h2, hkm]; field_simp; ring_nf; field_simp; ring
    rw [h3]
    unfold lam dl' dl MM aa rb kp nn; rw [hkm]; push_cast
    have : (m + 6 - 2 : ℝ) = m + 4 := by ring
    rw [this]; field_simp; ring
  rw [h, div_le_div_iff₀ (by norm_num) (by positivity), ← sub_nonneg]
  ring_nf
  positivity

theorem const_three {k : ℕ} (hk : 8 ≤ k) :
    4 / 5 ≤ lam 3 k * (dl' 3 k * aa 3 k * eta 3 k * (kp k - 2)) := by
  obtain ⟨m, hm, hkm⟩ : ∃ m : ℝ, 0 ≤ m ∧ (k : ℝ) = m + 8 :=
    ⟨k - 8, by have : ((8 : ℕ) : ℝ) ≤ k := Nat.cast_le.mpr hk
               push_cast at this; linarith, by ring⟩
  have h : lam 3 k * (dl' 3 k * aa 3 k * eta 3 k * (kp k - 2))
      = ((m + 8) ^ 2 * (2 * (m + 5) * (m + 6) - 1) * (m + 298 / 100) *
          ((m + 499 / 100) * (m + 197 / 100) - (m + 298 / 100)) * (m + 599 / 100))
        / (2 * (m + 5) ^ 4 * (m + 6) ^ 2 *
          ((m + 499 / 100) * (m + 197 / 100) + (m + 298 / 100))) := by
    have h2 : 1 - rb 3 k / aa 3 k = (m + 197 / 100) / (m + 298 / 100) := by
      unfold aa rb nn; rw [hkm]; push_cast
      have : (m + 8 - 3 : ℝ) ≠ 0 := by linarith
      have : (1 - (3 - 1) * (101 / 100 / (m + 8 - 3)) : ℝ) = (m + 298 / 100) / (m + 8 - 3) := by
        field_simp; ring
      rw [this]; field_simp; ring
    have h3 : eta 3 k = ((m + 499 / 100) * (m + 197 / 100) - (m + 298 / 100)) /
        ((m + 499 / 100) * (m + 197 / 100) + (m + 298 / 100)) := by
      have e : (m + 8 - 1 / 100 - 3 : ℝ) = m + 499 / 100 := by ring
      unfold eta kp; rw [h2, hkm, e]; field_simp; ring
    rw [h3]
    unfold lam dl' dl MM aa rb kp nn; rw [hkm]; push_cast
    have : (m + 8 - 3 : ℝ) = m + 5 := by ring
    have h' : (m + 8 - 2 : ℝ) = m + 6 := by ring
    rw [this, h']; field_simp; ring
  rw [h, div_le_div_iff₀ (by norm_num) (by positivity), ← sub_nonneg]
  ring_nf
  positivity

theorem log_ge_one_sub_inv {x c : ℝ} (hc : 0 < c) (hx : c ≤ x) : 1 - 1 / c ≤ log x := by
  have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hc)
  rw [Real.log_inv] at h1
  have h2 := Real.log_le_log hc hx
  rw [one_div]; linarith

theorem Adm.eta_pos {s k : ℕ} (h : Adm s k) (hs : 2 ≤ s) : 0 < eta s k := by
  have hk := h.k_ge
  have h2 : 0 < lam s k * (dl' s k * aa s k * eta s k * (kp k - 2)) := by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · omega
    · linarith [const_two h]
    · linarith [const_three h]
  have h3 := (mul_pos_iff_of_pos_left (lam_pos h)).mp h2
  have h4 := (mul_pos_iff_of_pos_right (by unfold kp; linarith)).mp h3
  exact (mul_pos_iff_of_pos_left (mul_pos h.dl'_pos h.aa_pos)).mp h4

/-- **The two conditions for a missing colour.** -/
theorem missing {s k : ℕ} (h : Adm s k) (hs : 2 ≤ s) {p : ℝ} (hp : 0 < p) (hpr : p ≤ rb s k) :
    0 ≤ gg s k p / (s * (s - 1)) + log (1 - dl s k) ∧
    log p - log (dl' s k * aa s k * eta s k * (kp k - 2)) - log (1 - p / aa s k)
      ≤ MM s k * (gg s k p / (s * (s - 1)) + log (1 - dl s k)) := by
  have hM := h.MM_ge
  have hlog := mul_log_one_sub_dl h
  have hG := Gs_ge h
  have hG0 := Gs_nonneg h
  have hMd : MM s k / (MM s k - 1) = 1 + 1 / (MM s k - 1) := by
    have : MM s k - 1 ≠ 0 := by linarith
    field_simp; ring
  rcases h with ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩
  · omega
  · -- degree two
    have h : Adm 2 k := Or.inr (Or.inl ⟨rfl, hk⟩)
    have hn := h.nn_ge
    have hkn : (k : ℝ) = nn 2 k + 2 := by unfold nn; push_cast; ring
    have hMn : MM 2 k = nn 2 k * nn 2 k := by unfold MM nn; push_cast; ring
    have hA : MM 2 k / 2 * (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1)) = MM 2 k := by push_cast; ring
    have h1 : 12 / 5 ≤ MM 2 k / 2 * Gs 2 k := by
      have e : 12 / 5 ≤ MM 2 k / 2 * (4 * ((2 : ℕ) : ℝ) / (2 * nn 2 k + ((2 : ℕ) : ℝ))
          - ((2 : ℕ) : ℝ) / nn 2 k) := by
        rw [hMn]; push_cast
        have : nn 2 k * nn 2 k / 2 * (4 * 2 / (2 * nn 2 k + 2) - 2 / nn 2 k)
            = nn 2 k * (nn 2 k - 1) / (nn 2 k + 1) := by field_simp; ring
        rw [this, div_le_div_iff₀ (by norm_num) (by linarith)]
        nlinarith
      exact e.trans (mul_le_mul_of_nonneg_left hG (by linarith))
    have h2 : MM 2 k / (MM 2 k - 1) ≤ 16 / 15 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hQ := const_two hk
    have hlQ := log_ge_one_sub_inv (by norm_num) hQ
    have hs1 : 1 ≤ 9 / 40 * (lam 2 k * (aa 2 k - rb 2 k)) := by
      have : lam 2 k * (aa 2 k - rb 2 k) = (nn 2 k + 2) ^ 2 * (nn 2 k - 202 / 100) / nn 2 k ^ 2 := by
        unfold lam aa rb; rw [hkn]; push_cast; field_simp; ring
      rw [this, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (nn 2 k - 4), mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg (nn 2 k))]
    refine ⟨share_nonneg_of h hA le_rfl (by linarith) hp,
      missing_of h (T := -(42 / 100)) hA le_rfl hs1 (fun u hu => ?_) (by linarith) rfl ?_ hp hpr⟩
    · refine le_trans ?_ (tail_bound (by norm_num) (by linarith) hu)
      rw [neg_le_neg_iff, div_le_iff₀ (by linarith)]
      linarith
    · norm_num at hlQ ⊢
      linarith
  · -- degree three
    have h : Adm 3 k := Or.inr (Or.inr ⟨rfl, hk⟩)
    have hn : 5 ≤ nn 3 k := by
      have : ((8 : ℕ) : ℝ) ≤ k := Nat.cast_le.mpr hk
      unfold nn; push_cast at this ⊢; linarith
    have hkn : (k : ℝ) = nn 3 k + 3 := by unfold nn; push_cast; ring
    have hMn : MM 3 k = nn 3 k * (nn 3 k + 1) := by unfold MM nn; push_cast; ring
    have hA : MM 3 k / 6 * (((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) - 1)) = MM 3 k := by push_cast; ring
    have hM30 : 30 ≤ MM 3 k := by rw [hMn]; nlinarith
    have h2 : MM 3 k / (MM 3 k - 1) ≤ 30 / 29 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have e : MM 3 k / 6 * (4 * ((3 : ℕ) : ℝ) / (2 * nn 3 k + ((3 : ℕ) : ℝ))
          - ((3 : ℕ) : ℝ) / nn 3 k)
        = (nn 3 k + 1) * (2 * nn 3 k - 3) / (2 * (2 * nn 3 k + 3)) := by
      rw [hMn]; push_cast; field_simp; ring
    have h0 := mul_le_mul_of_nonneg_left hG (by linarith : 0 ≤ MM 3 k / 6)
    rw [e] at h0
    have h1 : 21 / 13 ≤ MM 3 k / 6 * Gs 3 k := by
      refine le_trans ?_ h0
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      nlinarith
    have hQ := const_three hk
    have hs1 : 1 ≤ 1 / 5 * (lam 3 k * (aa 3 k - rb 3 k)) := by
      have : lam 3 k * (aa 3 k - rb 3 k) = (nn 3 k + 3) ^ 2 * (nn 3 k - 303 / 100) / nn 3 k ^ 2 := by
        unfold lam aa rb; rw [hkn]; push_cast; field_simp; ring
      rw [this, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (nn 3 k - 5), mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg (nn 3 k))]
    refine ⟨share_nonneg_of h hA (by norm_num) (by linarith) hp, ?_⟩
    rcases Nat.eq_or_lt_of_le hk with hk8 | hk9
    · -- eight colours
      subst hk8
      have hn5 : nn 3 8 = 5 := by unfold nn; norm_num
      have hM' : MM 3 8 = 30 := by rw [hMn, hn5]; norm_num
      have l1 : log (5 / 4 : ℝ) ≤ 2296 / 10000 := by
        have : log (5 / 4 : ℝ) ≤ log ((10574 / 10000 : ℝ) ^ 4) :=
          Real.log_le_log (by norm_num) (by norm_num)
        rw [Real.log_pow] at this
        have h3 := Real.log_le_sub_one_of_pos (x := 10574 / 10000) (by norm_num)
        push_cast at this; linarith
      have l2 : 469 / 1000 ≤ log (8 / 5 : ℝ) := by
        have : log ((1 + 1246 / 10000 : ℝ) ^ 4) ≤ log (8 / 5 : ℝ) :=
          Real.log_le_log (by norm_num) (by norm_num)
        rw [Real.log_pow] at this
        have h3 := Real.le_log_one_add_of_nonneg (x := 1246 / 10000) (by norm_num)
        norm_num at this h3 ⊢; linarith
      have hGs : Gs 3 8 = 2 * log (8 / 5) - 3 / 5 := by unfold Gs; rw [hn5]; norm_num
      have hlQ : -(2296 / 10000) ≤ log (lam 3 8 * (dl' 3 8 * aa 3 8 * eta 3 8 * (kp 8 - 2))) := by
        have := Real.log_le_log (by norm_num) hQ
        have h4 : log (4 / 5 : ℝ) = -log (5 / 4) := by rw [← Real.log_inv]; norm_num
        linarith
      refine missing_of h (T := 1 - 6 * log (5 / 4)) hA (by norm_num) hs1 (fun u hu => ?_)
        (by linarith) rfl ?_ hp hpr
      · have h3 := Real.log_le_sub_one_of_pos (div_pos hu (by norm_num : (0 : ℝ) < 5 / 4))
        rw [log_div hu.ne' (by norm_num)] at h3
        rw [hM']; linarith
      · rw [hM'] at hlog ⊢
        rw [hGs]
        norm_num at hlog ⊢
        linarith
    · have hn6 : 6 ≤ nn 3 k := by
        have : ((9 : ℕ) : ℝ) ≤ k := Nat.cast_le.mpr hk9
        unfold nn; push_cast at this ⊢; linarith
      have h1' : 21 / 10 ≤ MM 3 k / 6 * Gs 3 k := by
        refine le_trans ?_ h0
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]
        nlinarith
      have hM42 : 42 ≤ MM 3 k := by rw [hMn]; nlinarith
      have hlQ := log_ge_one_sub_inv (by norm_num) hQ
      refine missing_of h (T := -(42 / 100)) hA (by norm_num) hs1 (fun u hu => ?_)
        (by linarith) rfl ?_ hp hpr
      · refine le_trans ?_ (tail_bound (by norm_num) (by linarith) hu)
        rw [neg_le_neg_iff, div_le_iff₀ (by linarith)]
        linarith
      · norm_num at hlQ ⊢
        linarith

end Outerplanar.Wecc.VertexRemoval
