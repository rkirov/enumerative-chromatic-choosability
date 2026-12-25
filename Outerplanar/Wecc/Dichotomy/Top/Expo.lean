/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Outerplanar.Wecc.Dichotomy.Top.Diff

/-!
# Exponentials, matrices and logarithms

`Typ Λ R f a A L`: the weight `arr Λ R f` has total at most `exp a`, single weights at most
`exp a * A i` and pair weights at most `exp a * (L i j + A i * A j)`. Under products the
parameters `a`, `A`, `L` **add** (`Typ.mul`).

* `Typ.exp`: the exponential of a function whose weight has total `a`, single weights `A` and pair
  weights `L`, as the limit of `(1 + H / n) ^ n`;
* `Typ.mat`: a matrix `M (x u) (x j)`, for `R = {u}`;
* `wt₂_arr_log`: the pair weights of `log (1 + h)` are bounded by the sum of those of the powers.

## Provenance

`Outerplanar/Wecc/QuadraticTopological.md`, (11)–(14) (Codex). The additive form of the moment bounds,
which replaces the convolution exponential, is by Claude. Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset Filter Topology
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k] {Λ : ℕ}
  {R : Finset V} {f g : (V → Fin k) → ℝ} {a a' : ℝ} {A A' : V → ℝ} {L L' : V → V → ℝ}

/-- Moment bounds of exponential type. -/
structure Typ (Λ : ℕ) (R : Finset V) (f : (V → Fin k) → ℝ) (a : ℝ) (A : V → ℝ) (L : V → V → ℝ) : Prop where
  h0 : wt₀ (arr Λ R f) ≤ Real.exp a
  h1 : ∀ i, wt₁ (arr Λ R f) i ≤ Real.exp a * A i
  h2 : ∀ i j, i ≠ j → wt₂ (arr Λ R f) i j ≤ Real.exp a * (L i j + A i * A j)

theorem arr_const (c : ℝ) {B : Finset V} (hB : B ≠ ∅) : arr Λ R (fun _ : V → Fin k => c) B = 0 :=
  arr_eq_zero (dep_const ∅ c) fun h => hB (subset_empty.mp h)

theorem wt₁_arr_const (c : ℝ) (i : V) : wt₁ (arr Λ R fun _ : V → Fin k => c) i = 0 :=
  sum_eq_zero fun T _ => by
    rcases eq_or_ne T ∅ with rfl | h
    · simp [memb]
    · rw [arr_const c h, zero_mul]

theorem wt₂_arr_const (c : ℝ) (i j : V) : wt₂ (arr Λ R fun _ : V → Fin k => c) i j = 0 :=
  sum_eq_zero fun T _ => by
    rcases eq_or_ne T ∅ with rfl | h
    · simp [memb]
    · rw [arr_const c h, zero_mul]

theorem wt₀_arr_const {c : ℝ} (hc : 0 ≤ c) : wt₀ (arr Λ R fun _ : V → Fin k => c) ≤ c := by
  rw [wt₀, sum_eq_single ∅ (fun T _ h => arr_const c h) fun h => absurd (mem_univ _) h]
  exact arr_empty_le fun _ => (abs_of_nonneg hc).le

theorem wt₀_add (ω ω' : Finset V → ℝ) : wt₀ (fun T => ω T + ω' T) = wt₀ ω + wt₀ ω' :=
  sum_add_distrib

theorem wt₁_add (ω ω' : Finset V → ℝ) (i : V) :
    wt₁ (fun T => ω T + ω' T) i = wt₁ ω i + wt₁ ω' i := by
  simp only [wt₁, add_mul, sum_add_distrib]

theorem wt₂_add (ω ω' : Finset V → ℝ) (i j : V) :
    wt₂ (fun T => ω T + ω' T) i j = wt₂ ω i j + wt₂ ω' i j := by
  simp only [wt₂, add_mul, sum_add_distrib]

theorem wt₀_mul (c : ℝ) (ω : Finset V → ℝ) : wt₀ (fun T => c * ω T) = c * wt₀ ω :=
  (mul_sum _ _ _).symm

theorem wt₁_mul (c : ℝ) (ω : Finset V → ℝ) (i : V) : wt₁ (fun T => c * ω T) i = c * wt₁ ω i := by
  simp only [wt₁, mul_sum, mul_assoc]

theorem wt₂_mul (c : ℝ) (ω : Finset V → ℝ) (i j : V) :
    wt₂ (fun T => c * ω T) i j = c * wt₂ ω i j := by
  simp only [wt₂, mul_sum, mul_assoc]

namespace Typ

theorem mul (hR : R.card ≤ 1) (H : Typ Λ R f a A L) (H' : Typ Λ R g a' A' L') :
    Typ Λ R (fun x => f x * g x) (a + a') (fun i => A i + A' i) fun i j => L i j + L' i j := by
  have hf := arr_nonneg (Λ := Λ) R f
  have hg := arr_nonneg (Λ := Λ) R g
  have e : 0 < Real.exp a := Real.exp_pos _
  have e' : 0 < Real.exp a' := Real.exp_pos _
  have c0 := wt₀_nonneg hf
  have c0' := wt₀_nonneg hg
  have p1 : ∀ i, 0 ≤ Real.exp a * A i := fun i => (wt₁_nonneg hf i).trans (H.h1 i)
  have p1' : ∀ i, 0 ≤ Real.exp a' * A' i := fun i => (wt₁_nonneg hg i).trans (H'.h1 i)
  refine ⟨?_, fun i => ?_, fun i j hij => ?_⟩ <;> rw [Real.exp_add]
  · refine (wt₀_mono (arr_mul hR f g)).trans ?_
    rw [wt₀_convW]
    exact mul_le_mul H.h0 H'.h0 c0' e.le
  · refine (wt₁_mono (arr_mul hR f g) i).trans ((wt₁_convW hf hg i).trans ?_)
    have h1 := mul_le_mul (H.h1 i) H'.h0 c0' (p1 i)
    have h2 := mul_le_mul H.h0 (H'.h1 i) (wt₁_nonneg hg i) e.le
    linarith
  · refine (wt₂_mono (arr_mul hR f g) i j).trans ((wt₂_convW hf hg i j).trans ?_)
    have h1 := mul_le_mul (H.h2 i j hij) H'.h0 c0' ((wt₂_nonneg hf i j).trans (H.h2 i j hij))
    have h2 := mul_le_mul H.h0 (H'.h2 i j hij) (wt₂_nonneg hg i j) e.le
    have h3 := mul_le_mul (H.h1 i) (H'.h1 j) (wt₁_nonneg hg j) (p1 i)
    have h4 := mul_le_mul (H.h1 j) (H'.h1 i) (wt₁_nonneg hg i) (p1 j)
    linarith

theorem one : Typ Λ R (fun _ : V → Fin k => 1) 0 (fun _ => 0) fun _ _ => 0 where
  h0 := (wt₀_arr_const zero_le_one).trans (by simp)
  h1 i := by rw [wt₁_arr_const]; simp
  h2 i j _ := by rw [wt₂_arr_const]; simp

theorem prod (hR : R.card ≤ 1) {ι : Type} [DecidableEq ι] (s : Finset ι)
    {F : ι → (V → Fin k) → ℝ} {a : ι → ℝ} {A : ι → V → ℝ} {L : ι → V → V → ℝ}
    (H : ∀ i ∈ s, Typ Λ R (F i) (a i) (A i) (L i)) :
    Typ Λ R (fun x => ∏ i ∈ s, F i x) (∑ i ∈ s, a i) (fun v => ∑ i ∈ s, A i v)
      fun v w => ∑ i ∈ s, L i v w := by
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert i s hi ih =>
    simp only [prod_insert hi, sum_insert hi]
    exact (H i (mem_insert_self _ _)).mul hR (ih fun j hj => H j (mem_insert_of_mem hj))

theorem pow (hR : R.card ≤ 1) (H : Typ Λ R f a A L) (n : ℕ) :
    Typ Λ R (fun x => f x ^ n) (n * a) (fun i => n * A i) fun i j => n * L i j := by
  have := prod hR (range n) (F := fun _ => f) (a := fun _ => a) (A := fun _ => A) (L := fun _ => L)
    fun _ _ => H
  simpa only [prod_const, sum_const, card_range, nsmul_eq_mul] using this

theorem lim {F : ℕ → (V → Fin k) → ℝ} (h : ∀ᶠ n in atTop, Typ Λ R (F n) a A L)
    (hl : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) : Typ Λ R f a A L := by
  have hl' : Tendsto F atTop (𝓝 f) := tendsto_pi_nhds.mpr hl
  have hc : ∀ B, Tendsto (fun n => arr Λ R (F n) B) atTop (𝓝 (arr Λ R f B)) := fun B =>
    ((continuous_arr R B).tendsto f).comp hl'
  refine ⟨?_, fun i => ?_, fun i j hij => ?_⟩
  · exact le_of_tendsto (tendsto_finsetSum _ fun B _ => hc B) (h.mono fun n hn => hn.h0)
  · exact le_of_tendsto (tendsto_finsetSum _ fun B _ => (hc B).mul_const _)
      (h.mono fun n hn => hn.h1 i)
  · exact le_of_tendsto (tendsto_finsetSum _ fun B _ => (hc B).mul_const _)
      (h.mono fun n hn => hn.h2 i j hij)

/-- **The exponential.** -/
theorem exp (hR : R.card ≤ 1) {H : (V → Fin k) → ℝ} (h0 : wt₀ (arr Λ R H) ≤ a)
    (h1 : ∀ i, wt₁ (arr Λ R H) i ≤ A i) (h2 : ∀ i j, i ≠ j → wt₂ (arr Λ R H) i j ≤ L i j) :
    Typ Λ R (fun x => Real.exp (H x)) a A L := by
  have ha : 0 ≤ a := (wt₀_nonneg (arr_nonneg R H)).trans h0
  have hA : ∀ i, 0 ≤ A i := fun i => (wt₁_nonneg (arr_nonneg R H) i).trans (h1 i)
  have hL : ∀ i j, i ≠ j → 0 ≤ L i j := fun i j hij =>
    (wt₂_nonneg (arr_nonneg R H) i j).trans (h2 i j hij)
  refine lim (F := fun n x => (1 + H x / n) ^ n) ?_ fun x => Real.tendsto_one_add_div_pow_exp (H x)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hi : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  have hb : ∀ B, arr Λ R (fun x => 1 + H x / n) B
      ≤ arr Λ R (fun _ : V → Fin k => (1 : ℝ)) B + (n : ℝ)⁻¹ * arr Λ R H B := fun B => by
    refine (arr_add _ _ B).trans (add_le_add_right ?_ _)
    have := arr_const_mul (Λ := Λ) (R := R) (n : ℝ)⁻¹ H B
    rw [abs_of_nonneg hi] at this
    simpa only [div_eq_inv_mul] using this
  have he : 1 ≤ Real.exp ((n : ℝ)⁻¹ * a) := Real.one_le_exp (by positivity)
  have key : Typ Λ R (fun x => 1 + H x / n) ((n : ℝ)⁻¹ * a) (fun i => (n : ℝ)⁻¹ * A i)
      fun i j => (n : ℝ)⁻¹ * L i j := by
    refine ⟨?_, fun i => ?_, fun i j hij => ?_⟩
    · refine (wt₀_mono hb).trans ?_
      rw [wt₀_add, wt₀_mul]
      have := mul_le_mul_of_nonneg_left h0 hi
      have := wt₀_arr_const (Λ := Λ) (R := R) (V := V) (k := k) zero_le_one
      have := Real.add_one_le_exp ((n : ℝ)⁻¹ * a)
      linarith
    · refine (wt₁_mono hb i).trans ?_
      rw [wt₁_add, wt₁_mul, wt₁_arr_const, zero_add]
      exact (mul_le_mul_of_nonneg_left (h1 i) hi).trans
        (le_mul_of_one_le_left (mul_nonneg hi (hA i)) he)
    · refine (wt₂_mono hb i j).trans ?_
      rw [wt₂_add, wt₂_mul, wt₂_arr_const, zero_add]
      have e1 := mul_nonneg (mul_nonneg hi (hA i)) (mul_nonneg hi (hA j))
      have e2 := mul_nonneg hi (hL i j hij)
      exact (mul_le_mul_of_nonneg_left (h2 i j hij) hi).trans
        ((le_add_of_nonneg_right e1).trans (le_mul_of_one_le_left (add_nonneg e2 e1) he))
  have := key.pow hR n
  simpa only [mul_inv_cancel_left₀ hn'.ne'] using this

/-- **A matrix at the vertex `u`.** -/
theorem mat_scale {M : Fin k → Fin k → ℝ} (hM : Adm k M) {u j : V} (huj : u ≠ j) :
    Typ Λ {u} (fun x : V → Fin k => M (x u) (x j)) (4 / k + 6 * Λ / k)
      (fun i => if i = j then 6 * Λ / k else 0) fun _ _ => 0 := by
  have hk : (0 : ℝ) < k := k_pos
  have hd : Dep {u, j} fun x : V → Fin k => M (x u) (x j) := fun x y h => by
    simp only [h u (by simp), h j (by simp)]
  have h1 : nm {u} {j} (fun x : V → Fin k => M (x u) (x j)) ≤ 3 / k + 3 / k := by
    refine nm_le fun o w => ?_
    have hb : ∀ w, mx {u} {j} (fun x : V → Fin k => M (x u) (x j)) w
        ≤ |M (w (u, false)) (w (j, false)) - 1| + |M (w (u, false)) (w (j, true)) - 1| := by
      refine fun w => mx_le fun x y hx hy => ?_
      have e := dif_insert (notMem_empty j) (fun x : V → Fin k => M (x u) (x j)) x y
      rw [insert_empty_eq, dif_empty, dif_empty] at e
      rw [e, Function.update_self, Function.update_of_ne huj, hx u (by simp), hx j (by simp),
        hy j (by simp)]
      rw [show ∀ p q : ℝ, p - q = (p - 1) - (q - 1) from fun p q => by ring]
      exact abs_sub _ _
    refine (condE_mono hb w).trans ?_
    rw [condE_add]
    have hS : ∀ b b' : Bool, ¬ ((u, b) ∈ blk o ∧ (j, b') ∈ blk o) := fun b b' h => by
      have e1 := mem_blk.mp h.1
      have e2 := mem_blk.mp h.2
      exact huj (Option.some.inj (e1.symm.trans e2))
    exact add_le_add
      (condE_dev (e := ((u, false), (j, false))) (fun e => huj (congrArg Prod.fst e)) (hS _ _) hM w)
      (condE_dev (e := ((u, false), (j, true))) (fun e => huj (congrArg Prod.fst e)) (hS _ _) hM w)
  have h2 : ∀ B, arr Λ {u} (fun x : V → Fin k => M (x u) (x j)) B
      ≤ (if B = ∅ then (1 + 4 / k : ℝ) else 0) + if B = {j} then (6 * Λ / k : ℝ) else 0 := by
    intro B
    have p1 : (0 : ℝ) ≤ if B = ∅ then (1 + 4 / k : ℝ) else 0 := by split_ifs <;> positivity
    have p2 : (0 : ℝ) ≤ if B = {j} then (6 * Λ / k : ℝ) else 0 := by split_ifs <;> positivity
    by_cases hB : Disjoint B {u}
    swap
    · rw [arr_of_not_disjoint hB]; positivity
    by_cases hB2 : B ⊆ {u, j}
    swap
    · rw [arr_eq_zero hd hB2]; positivity
    have hB3 : B ⊆ {j} := fun v hv => by
      rcases mem_insert.mp (hB2 hv) with rfl | h
      · exact absurd hv (disjoint_singleton_right.mp hB)
      · exact h
    rcases subset_singleton_iff.mp hB3 with rfl | rfl
    · rw [ite_eq_left rfl]
      refine le_add_of_le_of_nonneg (arr_empty_le fun x => ?_) p2
      rw [abs_of_nonneg (hM.nonneg _ _)]
      exact hM.le _ _
    · rw [ite_eq_left (c := ({j} : Finset V) = {j}) rfl]
      refine le_add_of_nonneg_of_le p1 ?_
      rw [arr_of_disjoint hB, card_singleton, pow_one]
      calc (Λ : ℝ) * _ ≤ Λ * (3 / k + 3 / k) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 6 * Λ / k := by ring
  have he : (1 : ℝ) ≤ Real.exp (4 / k + 6 * Λ / k) := Real.one_le_exp (by positivity)
  refine ⟨(wt₀_mono h2).trans ?_, fun i => (wt₁_mono h2 i).trans ?_,
    fun i i' hii => (wt₂_mono h2 i i').trans ?_⟩
  · rw [wt₀_add]
    simp only [wt₀, sum_ite_eq', mem_univ, ite_true]
    linarith [Real.add_one_le_exp (4 / k + 6 * Λ / k : ℝ)]
  · rw [wt₁_add]
    simp only [wt₁, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, memb, notMem_empty,
      ite_false, mul_zero, zero_add, mem_singleton]
    split_ifs
    · rw [mul_one]; exact le_mul_of_one_le_left (by positivity) he
    · simp
  · rw [wt₂_add]
    simp only [wt₂, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, memb, notMem_empty,
      ite_false, mul_zero, zero_add, mem_singleton]
    by_cases h1 : i = j
    · have : i' ≠ j := fun h => hii (h1.trans h.symm)
      simp [this]
    · simp [h1]

/-- The same for the scale `8`. -/
theorem mat {M : Fin k → Fin k → ℝ} (hM : Adm k M) {u j : V} (huj : u ≠ j) :
    Typ 8 {u} (fun x : V → Fin k => M (x u) (x j)) (4 / k + 48 / k)
      (fun i => if i = j then 48 / k else 0) fun _ _ => 0 := by
  have h := mat_scale (V := V) (Λ := 8) hM huj
  have e : (6 : ℝ) * ((8 : ℕ) : ℝ) = 48 := by norm_num
  rwa [e] at h

end Typ

/-! ### The logarithm -/

theorem arr_pow_le (h : (V → Fin k) → ℝ) (n : ℕ) (T : Finset V) :
    arr Λ ∅ (fun x => h x ^ (n + 1)) T ≤ pwW (arr Λ ∅ h) n T := by
  induction n generalizing T with
  | zero => simp [pwW]
  | succ n ih =>
    have e : (fun x => h x ^ (n + 1 + 1)) = fun x => h x * h x ^ (n + 1) := by
      funext x; rw [pow_succ' _ (n + 1)]
    rw [e, pwW]
    exact (arr_mul (by simp) _ _ T).trans (convW_mono (arr_nonneg ∅ h) ih T)

/-- **The pair weights of a logarithm.** -/
theorem wt₂_arr_log {h : (V → Fin k) → ℝ} (h4 : wt₀ (arr Λ ∅ h) ≤ 1 / 4) (i j : V) :
    wt₂ (arr Λ ∅ fun x => Real.log (1 + h x)) i j ≤ ∑' n : ℕ, wt₂ (pwW (arr Λ ∅ h) n) i j := by
  have hω := arr_nonneg (Λ := Λ) ∅ h
  have hx : ∀ x, |h x| ≤ 1 / 4 := fun x => by
    refine (abs_le_nm x).trans (le_trans ?_ h4)
    refine le_trans (le_of_eq ?_) (single_le_sum (fun T _ => hω T) (mem_univ ∅))
    rw [arr_empty_left, card_empty, pow_zero, one_mul]
  have hs : Summable fun n => wt₂ (pwW (arr Λ ∅ h) n) i j :=
    Summable.of_nonneg_of_le (fun n => wt₂_nonneg (pwW_nonneg hω n) i j) (wt₂_pwW hω h4 i j)
      (hasSum_half.mul_right _).summable
  let c : ℕ → ℝ := fun n => (-1) ^ n / ((n : ℝ) + 1)
  have hc : ∀ n, |c n| ≤ 1 := fun n => by
    have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    change |(-1 : ℝ) ^ n / ((n : ℝ) + 1)| ≤ 1
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos this, div_le_one this]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let F : ℕ → (V → Fin k) → ℝ := fun m x => ∑ n ∈ range m, c n * h x ^ (n + 1)
  have hF : ∀ m, wt₂ (arr Λ ∅ (F m)) i j ≤ ∑ n ∈ range m, wt₂ (pwW (arr Λ ∅ h) n) i j := by
    intro m
    induction m with
    | zero =>
      have : F 0 = fun _ => 0 := by funext x; simp [F]
      rw [this, wt₂_arr_const, range_zero, sum_empty]
    | succ m ih =>
      have : F (m + 1) = fun x => F m x + c m * h x ^ (m + 1) := by
        funext x; exact sum_range_succ _ _
      rw [this, sum_range_succ]
      refine (wt₂_mono (arr_add _ _) i j).trans ?_
      rw [wt₂_add]
      refine add_le_add ih (wt₂_mono (fun T => ?_) i j)
      exact (arr_const_mul _ _ T).trans ((mul_le_of_le_one_left (arr_nonneg _ _ _) (hc m)).trans
        (arr_pow_le h m T))
  have hl : Tendsto F atTop (𝓝 fun x => Real.log (1 + h x)) := by
    refine tendsto_pi_nhds.mpr fun x => ?_
    have h1 := (Real.hasSum_pow_div_log_of_abs_lt_one (x := -h x)
      (by rw [abs_neg]; linarith [hx x])).neg
    rw [neg_neg, sub_neg_eq_add] at h1
    refine (h1.congr_fun fun n => ?_).tendsto_sum_nat
    change (-1) ^ n / ((n : ℝ) + 1) * h x ^ (n + 1) = _
    rw [neg_pow (h x) (n + 1), pow_succ (-1 : ℝ) n]
    ring
  have hlim : Tendsto (fun m => wt₂ (arr Λ ∅ (F m)) i j) atTop
      (𝓝 (wt₂ (arr Λ ∅ fun x => Real.log (1 + h x)) i j)) :=
    tendsto_finsetSum _ fun B _ => (((continuous_arr ∅ B).tendsto _).comp hl).mul_const _
  exact le_of_tendsto' hlim fun m => (hF m).trans
    (hs.sum_le_tsum _ fun n _ => wt₂_nonneg (pwW_nonneg hω n) i j)

end Outerplanar.Wecc.Dichotomy
