/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Proj
import Outerplanar.Wecc.Dichotomy.Top.Walks
import Outerplanar.Wecc.Dichotomy.Top.Weights

/-!
# Pair bounds for the quadratic ECC threshold

This file checks the passage from the local moment estimates in
`Outerplanar/Wecc/QuadraticTopological.md` to the pair recurrence and the uniform
bounds used by the density argument. The local finite-difference estimates are
hypotheses here. They are proved in `Site.lean`, and `State.lean` and `Main.lean`
combine the two.

## Provenance

Argument and formalization by Codex.
-/

namespace Outerplanar.Wecc.Dichotomy.Quadratic

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {t q k : ℕ} {m : List V} {i j u : V}

noncomputable def rate (k : ℕ) : ℝ := 48 / k

noncomputable def step (k : ℕ) : ℝ := 33 * rate k

theorem step_eq (k : ℕ) : step k = 1584 / k := by unfold step rate; ring

theorem rate_nonneg (k : ℕ) : 0 ≤ rate k := by unfold rate; positivity

theorem step_nonneg (k : ℕ) : 0 ≤ step k := mul_nonneg (by norm_num) (rate_nonneg k)

section Mixed

open scoped BigOperators
variable [NeZero k]

/-- Convert an average over two labels into a uniform difference bound,
paying only one factor of k by inserting an intermediate label. -/
theorem osc_le (g : Fin k → ℝ) (a b : Fin k) :
    |g a - g b| ≤ 2 * k * (𝔼 i, 𝔼 j, |g i - g j|) := by
  have hs (i : Fin k) : (𝔼 j, |g i - g j|) ≤ (k : ℝ) * (𝔼 l, 𝔼 j, |g l - g j|) := by
    have h := single_le_sum (f := fun l => 𝔼 j, |g l - g j|)
      (fun _ _ => expect_nonneg fun _ _ => abs_nonneg _) (mem_univ i)
    rwa [← Fintype.card_mul_expect, Fintype.card_fin] at h
  have h1 : |g a - g b| ≤ (𝔼 j, |g a - g j|) + (𝔼 j, |g b - g j|) := by
    rw [← expect_add_distrib, ← Fintype.expect_const (ι := Fin k) |g a - g b|]
    exact expect_le_expect fun j _ => by
      rw [abs_sub_comm (g b)]
      exact abs_sub_le _ _ _
  linarith [hs a, hs b]

omit [Fintype V] in
/-- Telescope over pins. The difference bound may be checked separately
at every fixed configuration of the spectator coordinates. -/
theorem osc_pins (g : (V → Fin k) → ℝ) (W : V → ℝ) (Q : Finset V)
    (hd : ∀ v ∈ Q, ∀ x, (𝔼 i, 𝔼 j, |g (Function.update x v i) - g (Function.update x v j)|)
      ≤ W v / 8) (x y : V → Fin k) (hxy : ∀ v ∉ Q, x v = y v) :
    |g x - g y| ≤ (k : ℝ) / 4 * ∑ v ∈ Q, W v := by
  induction Q using Finset.induction_on generalizing x with
  | empty =>
    have : x = y := funext fun v => hxy v (notMem_empty _)
    simp [this]
  | @insert v Q hv ih =>
    have hh := osc_le (fun i => g (Function.update x v i)) (x v) (y v)
    simp only [Function.update_eq_self] at hh
    have h1 := mul_le_mul_of_nonneg_left (hd v (mem_insert_self _ _) x)
      (show (0 : ℝ) ≤ 2 * k by positivity)
    have h2 := ih (fun w hw => hd w (mem_insert_of_mem hw)) (Function.update x v (y v)) (by
      intro w hw
      by_cases h : w = v
      · subst w; simp
      · rw [Function.update_of_ne h, hxy w (by simp [h, hw])])
    rw [sum_insert hv]
    linarith [abs_sub_le (g x) (g (Function.update x v (y v))) (g y)]

/-- Equation (5) with the site label separated from the pin assignment.
Here H is the doubly centred part of F. -/
theorem interaction_bound (F : Fin k → (V → Fin k) → ℝ) (W : V → ℝ) (Q : Finset V)
    (hdep : ∀ a, Dep Q (F a))
    (hd : ∀ a b v, v ∈ Q → ∀ x, (𝔼 i, 𝔼 j,
      |(F a (Function.update x v i) - F b (Function.update x v i)) -
       (F a (Function.update x v j) - F b (Function.update x v j))|) ≤ W v / 8)
    (a : Fin k) (x : V → Fin k) :
    |(F a x - 𝔼 b, F b x) - 𝔼 y, (F a y - 𝔼 b, F b y)| ≤
      (k : ℝ) / 4 * ∑ v ∈ Q, W v := by
  have hs (b : Fin k) (y : V → Fin k) :
      |(F a x - F b x) - (F a y - F b y)| ≤ (k : ℝ) / 4 * ∑ v ∈ Q, W v := by
    let z := Q.piecewise y x
    have hz (c : Fin k) : F c z = F c y :=
      hdep c z y fun v hv => piecewise_eq_of_mem _ _ _ hv
    have he := osc_pins (fun w => F a w - F b w) W Q (hd a b) x z
      (fun v hv => by simp [z, hv])
    simpa only [hz] using he
  have ht (y : V → Fin k) :
      |(F a x - 𝔼 b, F b x) - (F a y - 𝔼 b, F b y)| ≤ (k : ℝ) / 4 * ∑ v ∈ Q, W v := by
    have he := (Finset.abs_expect_le univ
      (fun b => (F a x - F b x) - (F a y - F b y))).trans
      (expect_le_expect fun b _ => hs b y)
    simpa only [expect_sub_distrib, Fintype.expect_const] using he
  have he := (Finset.abs_expect_le univ
    (fun y => (F a x - 𝔼 b, F b x) - (F a y - 𝔼 b, F b y))).trans
    (expect_le_expect fun y _ => ht y)
  simpa only [expect_sub_distrib, Fintype.expect_const] using he

end Mixed

/-- The bound used for the logarithm. A coefficient bound by the absolute
power series suffices. This is independent of the choice of seminorm. -/
theorem log_pair {ω : Finset V → ℝ} (hω : ∀ T, 0 ≤ ω T) (h0 : wt₀ ω ≤ 1 / 4)
    (i j : V) {L A B : ℝ}
    (hi : wt₁ ω i ≤ 4 * A) (hj : wt₁ ω j ≤ 4 * B)
    (hij : wt₂ ω i j ≤ 4 * (L + A * B)) :
    (∑' n : ℕ, wt₂ (pwW ω n) i j) ≤ 8 * L + 264 * A * B := by
  have hs := hasSum_half.mul_right (wt₂ ω i j + 8 * (wt₁ ω i * wt₁ ω j))
  have hn : ∀ n, 0 ≤ wt₂ (pwW ω n) i j := fun n => wt₂_nonneg (pwW_nonneg hω n) i j
  have hm := wt₂_pwW hω h0 i j
  have hsum := Summable.of_nonneg_of_le hn hm hs.summable
  have hab := mul_le_mul hi hj (wt₁_nonneg hω j) ((wt₁_nonneg hω i).trans hi)
  exact (hsum.tsum_le_tsum hm hs.summable).trans (hs.tsum_eq.le.trans (by linarith))

/-- One update. L is the weight of the differences marked at i, j and u.
Its coefficient in the new log is absorbed by deleting the old marks at u. -/
theorem pair_update {W W' L A B : ℝ} {ω : Finset V → ℝ}
    (hω : ∀ T, 0 ≤ ω T) (h0 : wt₀ ω ≤ 1 / 4)
    (hi : wt₁ ω i ≤ 4 * A) (hj : wt₁ ω j ≤ 4 * B)
    (hij : wt₂ ω i j ≤ 4 * (L + A * B))
    (hold : W ≤ rate k * (R G (step k) univ m i j - adjR G i j))
    (ha : A ≤ rate k * R G (step k) univ m i u)
    (hb : B ≤ rate k * R G (step k) univ m u j)
    (hnew : W' ≤ W - L + (∑' n : ℕ, wt₂ (pwW ω n) i j) / 8) :
    W' ≤ rate k * (R G (step k) univ (u :: m) i j - adjR G i j) := by
  have hlog := log_pair hω h0 i j hi hj hij
  have hB : 0 ≤ B := by linarith [wt₁_nonneg hω j]
  have hprod := mul_le_mul ha hb hB (mul_nonneg (rate_nonneg k) (R_nonneg (step_nonneg k) _ _ _ _))
  rw [R, ite_eq_left (mem_univ u)]
  have hstep : step k = 33 * rate k := rfl
  have heq (a b : ℝ) : rate k * (step k * a * b) = 33 * (rate k * a) * (rate k * b) := by
    rw [hstep]; ring
  linarith [heq (R G (step k) univ m i u) (R G (step k) univ m u j)]

/-- A sufficient range for the pair estimates, before applying the
weighted ECC reduction. -/
structure Large (k t q : ℕ) : Prop where
  tq : t + 1 ≤ q
  big : 10^8 * (q : ℝ)^2 ≤ k

namespace Large

variable (h : Large k t q)
include h

theorem one : (1 : ℝ) ≤ q := by
  exact_mod_cast (show 1 ≤ q by have := h.tq; omega)

theorem pos : (0 : ℝ) < k := by nlinarith [h.big, h.one]

theorem qk : 48 * (q : ℝ) ≤ k := by nlinarith [h.big, h.one]

theorem small : Small (step k) t q := by
  refine ⟨step_nonneg k, ?_, h.tq⟩
  rw [step_eq, ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ h.pos]
  nlinarith [h.big, h.one]

/-- The weight at the next vertex controls the sup norm of its interaction.
The factor k/4 comes from converting one averaged difference to a maximum. -/
theorem forward (hG : ¬ HasTopK2t G t) (hn : (u :: m).Nodup) (hc : CellList G q (u :: m))
    (W : V → ℝ) (hw : ∀ w ∈ rest (u :: m),
      W w ≤ rate k * (R G (step k) univ m u w - adjR G u w)) :
    (k : ℝ) / 4 * (∑ w ∈ rest (u :: m), W w) ≤ 1 / 128 ∧
    (∑ w ∈ rest (u :: m), W w) + rate k * q ≤ 1 / 128 := by
  have hsum := sum_le_sum hw
  rw [← mul_sum] at hsum
  have ha := hsum.trans (mul_le_mul_of_nonneg_left (fwd_le hG h.small hn hc).1 (rate_nonneg k))
  have hq : (t : ℝ) ≤ q := h.small.t_le
  have hlim : 12 * (8 * step k * q * (t + (q : ℝ))) ≤ 1 / 128 := by
    rw [step_eq]
    field_simp [h.pos]
    nlinarith [h.big, mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) q)]
  have hrate : (k : ℝ) / 4 * rate k = 12 := by
    unfold rate
    rw [← mul_div_assoc, div_eq_iff h.pos.ne']
    ring
  have hb := mul_le_mul_of_nonneg_left ha (show (0 : ℝ) ≤ k / 4 by positivity)
  rw [← mul_assoc, hrate] at hb
  have he := hb.trans hlim
  refine ⟨he, ?_⟩
  unfold rate
  rw [div_mul_eq_mul_div, ← le_sub_iff_add_le', div_le_iff₀ h.pos]
  nlinarith [h.big, h.one]

/-- The sharper bound needed at the last pair. -/
theorem last (hG : ¬ HasTopK2t G t) (hn : m.Nodup) (hc : CellList G q m)
    (hij : i ≠ j) (hi : i ∉ m) (hj : j ∉ m) {W : ℝ}
    (hw : W ≤ rate k * (R G (step k) univ m i j - adjR G i j)) :
    (k : ℝ) / 4 * W ≤ 152064 * t / k := by
  have hR := R_le hG h.small hn hc hij hi hj
  have ha := hw.trans (mul_le_mul_of_nonneg_left (show
      R G (step k) univ m i j - adjR G i j ≤ 8 * step k * t by linarith) (rate_nonneg k))
  refine (mul_le_mul_of_nonneg_left ha (show (0 : ℝ) ≤ k / 4 by positivity)).trans ?_
  rw [step_eq]
  unfold rate
  field_simp [h.pos]
  linarith

end Large

end Outerplanar.Wecc.Dichotomy.Quadratic

#print axioms Outerplanar.Wecc.Dichotomy.Quadratic.pair_update
#print axioms Outerplanar.Wecc.Dichotomy.Quadratic.Large.forward
#print axioms Outerplanar.Wecc.Dichotomy.Quadratic.Large.last
#print axioms Outerplanar.Wecc.Dichotomy.Quadratic.interaction_bound
