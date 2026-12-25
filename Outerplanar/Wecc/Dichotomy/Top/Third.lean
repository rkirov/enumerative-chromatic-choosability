/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Top.Mult
import Outerplanar.Wecc.Dichotomy.Top.State

/-!
# Weights of triples

`wt₃ ω i j l` is the weight of the sets containing three given vertices. `third_update` estimates the weights
of triples after a vertex `u` is averaged out: the weight at `a b c` grows at most by

  `1700 * (κ a * L b c + κ b * L a c + κ c * L a b + κ a * κ b * κ c)`,

where `κ` are the pair weights at `u` and `L` the weights of the triples containing `u`. The weight of the
sets containing all four vertices cancels.

## Provenance

Part of the proof in `Outerplanar/Wecc/LinearThreshold.md`. By Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset Filter Topology
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k]
  {ω ω' : Finset V → ℝ} {R : Finset V} {f g F : (V → Fin k) → ℝ} {a a' : ℝ} {A A' : V → ℝ}
  {L L' : V → V → ℝ} {K K' : V → V → V → ℝ} {i j l u : V}

/-- Weight of the scopes containing `i`, `j` and `l`. -/
noncomputable def wt₃ (ω : Finset V → ℝ) (i j l : V) : ℝ :=
  ∑ T, ω T * (memb i T * (memb j T * memb l T))

theorem memb₃_nonneg (i j l : V) (T : Finset V) : 0 ≤ memb i T * (memb j T * memb l T) :=
  mul_nonneg (memb_nonneg _ _) (mul_nonneg (memb_nonneg _ _) (memb_nonneg _ _))

theorem wt₃_nonneg (hω : ∀ T, 0 ≤ ω T) (i j l : V) : 0 ≤ wt₃ ω i j l :=
  sum_nonneg fun T _ => mul_nonneg (hω T) (memb₃_nonneg _ _ _ _)

theorem wt₃_mono (h : ∀ T, ω T ≤ ω' T) (i j l : V) : wt₃ ω i j l ≤ wt₃ ω' i j l :=
  sum_le_sum fun T _ => mul_le_mul_of_nonneg_right (h T) (memb₃_nonneg _ _ _ _)

theorem wt₃_add (ω ω' : Finset V → ℝ) (i j l : V) :
    wt₃ (fun T => ω T + ω' T) i j l = wt₃ ω i j l + wt₃ ω' i j l := by
  simp only [wt₃, add_mul, sum_add_distrib]

theorem wt₃_mul (c : ℝ) (ω : Finset V → ℝ) (i j l : V) :
    wt₃ (fun T => c * ω T) i j l = c * wt₃ ω i j l := by
  simp only [wt₃, mul_sum, mul_assoc]

theorem wt₃_convW (hω : ∀ T, 0 ≤ ω T) (hω' : ∀ T, 0 ≤ ω' T) (i j l : V) :
    wt₃ (convW ω ω') i j l ≤ wt₃ ω i j l * wt₀ ω' + wt₀ ω * wt₃ ω' i j l
      + (wt₂ ω i j * wt₁ ω' l + wt₂ ω i l * wt₁ ω' j + wt₂ ω j l * wt₁ ω' i)
      + (wt₁ ω i * wt₂ ω' j l + wt₁ ω j * wt₂ ω' i l + wt₁ ω l * wt₂ ω' i j) := by
  rw [wt₃, sum_convW]
  simp only [wt₃, wt₂, wt₁, wt₀, sum_mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun T₁ _ => sum_le_sum fun T₂ _ => ?_
  have h1 := mul_le_mul (memb_union j T₁ T₂) (memb_union l T₁ T₂) (memb_nonneg _ _)
    (add_nonneg (memb_nonneg _ _) (memb_nonneg _ _))
  have h2 := mul_le_mul (memb_union i T₁ T₂) h1 (mul_nonneg (memb_nonneg _ _) (memb_nonneg _ _))
    (add_nonneg (memb_nonneg _ _) (memb_nonneg _ _))
  have := mul_le_mul_of_nonneg_left h2 (mul_nonneg (hω T₁) (hω' T₂))
  linarith

theorem wt₃_arr_const (c : ℝ) (i j l : V) : wt₃ (arr 8 R fun _ : V → Fin k => c) i j l = 0 :=
  sum_eq_zero fun T _ => by
    rcases eq_or_ne T ∅ with rfl | h
    · simp [memb]
    · rw [arr_const c h, zero_mul]

theorem wt₃_pwW (hω : ∀ T, 0 ≤ ω T) (h4 : wt₀ ω ≤ 1 / 4) (i j l : V) (n : ℕ) :
    wt₃ (pwW ω n) i j l ≤ (1 / 2) ^ n * (wt₃ ω i j l
      + 8 * (wt₂ ω i j * wt₁ ω l + wt₂ ω i l * wt₁ ω j + wt₂ ω j l * wt₁ ω i)
      + 96 * (wt₁ ω i * wt₁ ω j * wt₁ ω l)) := by
  have hi := wt₁_nonneg hω i
  have hj := wt₁_nonneg hω j
  have hl := wt₁_nonneg hω l
  have hij := wt₂_nonneg hω i j
  have hil := wt₂_nonneg hω i l
  have hjl := wt₂_nonneg hω j l
  have h3 := wt₃_nonneg hω i j l
  have s1 := mul_nonneg hij hl
  have s2 := mul_nonneg hil hj
  have s3 := mul_nonneg hjl hi
  have s4 := mul_nonneg (mul_nonneg hi hj) hl
  induction n with
  | zero => simp only [pwW, pow_zero, one_mul]; linarith
  | succ n ih =>
    have h1 := wt₃_convW hω (pwW_nonneg hω n) i j l
    set P : ℝ := (1 / 2) ^ n
    have hP : 0 ≤ P := by positivity
    have e1 := mul_le_mul_of_nonneg_left ((wt₀_pwW hω h4 n).trans (quarter_pow_le n)) h3
    have e2 := mul_le_mul h4 ih (wt₃_nonneg (pwW_nonneg hω n) i j l) (by norm_num)
    have e3 := mul_le_mul_of_nonneg_left (wt₁_pwW hω h4 l n) hij
    have e4 := mul_le_mul_of_nonneg_left (wt₁_pwW hω h4 j n) hil
    have e5 := mul_le_mul_of_nonneg_left (wt₁_pwW hω h4 i n) hjl
    have e6 := mul_le_mul_of_nonneg_left (wt₂_pwW hω h4 j l n) hi
    have e7 := mul_le_mul_of_nonneg_left (wt₂_pwW hω h4 i l n) hj
    have e8 := mul_le_mul_of_nonneg_left (wt₂_pwW hω h4 i j n) hl
    have p0 := mul_nonneg hP h3
    rw [pwW, pow_succ]
    refine h1.trans ?_
    linarith

/-- A functional of the weights of a logarithm. -/
theorem sum_arr_log {h : (V → Fin k) → ℝ} (h4 : wt₀ (arr 8 ∅ h) ≤ 1 / 4) {φ : Finset V → ℝ}
    (hφ : ∀ T, 0 ≤ φ T) {c : ℝ} (hc : ∀ n, ∑ T, pwW (arr 8 ∅ h) n T * φ T ≤ (1 / 2) ^ n * c) :
    ∑ T, arr 8 ∅ (fun x => Real.log (1 + h x)) T * φ T ≤ 2 * c := by
  have hω := arr_nonneg (Λ := 8) ∅ h
  have hx : ∀ x, |h x| ≤ 1 / 4 := fun x => by
    refine (abs_le_nm x).trans (le_trans ?_ h4)
    refine le_trans (le_of_eq ?_) (single_le_sum (fun T _ => hω T) (mem_univ ∅))
    rw [arr_empty_left, card_empty, pow_zero, one_mul]
  have hc0 : 0 ≤ c := by
    have := (sum_nonneg fun T (_ : T ∈ univ) => mul_nonneg (pwW_nonneg hω 0 T) (hφ T)).trans (hc 0)
    simpa using this
  let s : ℕ → ℝ := fun n => (-1) ^ n / ((n : ℝ) + 1)
  have hs : ∀ n, |s n| ≤ 1 := fun n => by
    have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    change |(-1 : ℝ) ^ n / ((n : ℝ) + 1)| ≤ 1
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos this, div_le_one this]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let Φ : ℕ → (V → Fin k) → ℝ := fun m x => ∑ n ∈ range m, s n * h x ^ (n + 1)
  have hΦ : ∀ m, ∑ T, arr 8 ∅ (Φ m) T * φ T ≤ ∑ n ∈ range m, (1 / 2) ^ n * c := by
    intro m
    calc _ ≤ ∑ T, (∑ n ∈ range m, pwW (arr 8 ∅ h) n T) * φ T := by
          refine sum_le_sum fun T _ => mul_le_mul_of_nonneg_right ?_ (hφ T)
          refine (arr_sum _ _ T).trans (sum_le_sum fun n _ => ?_)
          exact (arr_const_mul _ _ T).trans ((mul_le_of_le_one_left (arr_nonneg _ _ _) (hs n)).trans
            (arr_pow_le h n T))
      _ = ∑ n ∈ range m, ∑ T, pwW (arr 8 ∅ h) n T * φ T := by
          simp only [sum_mul]; exact sum_comm
      _ ≤ _ := sum_le_sum fun n _ => hc n
  have hl : Tendsto Φ atTop (𝓝 fun x => Real.log (1 + h x)) := by
    refine tendsto_pi_nhds.mpr fun x => ?_
    have h1 := (Real.hasSum_pow_div_log_of_abs_lt_one (x := -h x)
      (by rw [abs_neg]; linarith [hx x])).neg
    rw [neg_neg, sub_neg_eq_add] at h1
    refine (h1.congr_fun fun n => ?_).tendsto_sum_nat
    change (-1) ^ n / ((n : ℝ) + 1) * h x ^ (n + 1) = _
    rw [neg_pow (h x) (n + 1), pow_succ (-1 : ℝ) n]
    ring
  have hlim : Tendsto (fun m => ∑ T, arr 8 ∅ (Φ m) T * φ T) atTop
      (𝓝 (∑ T, arr 8 ∅ (fun x => Real.log (1 + h x)) T * φ T)) :=
    tendsto_finsetSum _ fun B _ => (((continuous_arr ∅ B).tendsto _).comp hl).mul_const _
  exact le_of_tendsto' hlim fun m => (hΦ m).trans
    (sum_le_hasSum _ (fun n _ => by positivity) (hasSum_half.mul_right c))

/-! ### Moment bounds of order three -/

/-- `Typ` with the weights of triples. -/
structure Tri (R : Finset V) (f : (V → Fin k) → ℝ) (a : ℝ) (A : V → ℝ) (L : V → V → ℝ)
    (K : V → V → V → ℝ) : Prop where
  typ : Typ 8 R f a A L
  h3 : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → wt₃ (arr 8 R f) i j l ≤ Real.exp a * (K i j l
    + (L i j * A l + L i l * A j + L j l * A i) + A i * A j * A l)

namespace Tri

theorem mul (hR : R.card ≤ 1) (H : Tri R f a A L K) (H' : Tri R g a' A' L' K') :
    Tri R (fun x => f x * g x) (a + a') (fun i => A i + A' i) (fun i j => L i j + L' i j)
      fun i j l => K i j l + K' i j l := by
  refine ⟨H.typ.mul hR H'.typ, fun i j l hij hil hjl => ?_⟩
  have hf := arr_nonneg (Λ := 8) R f
  have hg := arr_nonneg (Λ := 8) R g
  have T := H.typ
  have T' := H'.typ
  refine (wt₃_mono (arr_mul hR f g) i j l).trans ((wt₃_convW hf hg i j l).trans ?_)
  have p1 : ∀ i, 0 ≤ Real.exp a * A i := fun i => (wt₁_nonneg hf i).trans (T.h1 i)
  have p2 : ∀ i j, i ≠ j → 0 ≤ Real.exp a * (L i j + A i * A j) := fun i j h =>
    (wt₂_nonneg hf i j).trans (T.h2 i j h)
  have e1 := mul_le_mul (H.h3 i j l hij hil hjl) T'.h0 (wt₀_nonneg hg)
    ((wt₃_nonneg hf i j l).trans (H.h3 i j l hij hil hjl))
  have e2 := mul_le_mul T.h0 (H'.h3 i j l hij hil hjl) (wt₃_nonneg hg i j l) (Real.exp_pos a).le
  have e3 := mul_le_mul (T.h2 i j hij) (T'.h1 l) (wt₁_nonneg hg l) (p2 i j hij)
  have e4 := mul_le_mul (T.h2 i l hil) (T'.h1 j) (wt₁_nonneg hg j) (p2 i l hil)
  have e5 := mul_le_mul (T.h2 j l hjl) (T'.h1 i) (wt₁_nonneg hg i) (p2 j l hjl)
  have e6 := mul_le_mul (T.h1 i) (T'.h2 j l hjl) (wt₂_nonneg hg j l) (p1 i)
  have e7 := mul_le_mul (T.h1 j) (T'.h2 i l hil) (wt₂_nonneg hg i l) (p1 j)
  have e8 := mul_le_mul (T.h1 l) (T'.h2 i j hij) (wt₂_nonneg hg i j) (p1 l)
  rw [Real.exp_add]
  linarith

theorem one : Tri R (fun _ : V → Fin k => 1) 0 (fun _ => 0) (fun _ _ => 0) fun _ _ _ => 0 :=
  ⟨Typ.one, fun i j l _ _ _ => by rw [wt₃_arr_const]; simp⟩

theorem pow (hR : R.card ≤ 1) (H : Tri R f a A L K) (n : ℕ) :
    Tri R (fun x => f x ^ n) (n * a) (fun i => n * A i) (fun i j => n * L i j)
      fun i j l => n * K i j l := by
  induction n with
  | zero => simpa using one
  | succ n ih =>
    have := ih.mul hR H
    simp only [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact this

theorem prod (hR : R.card ≤ 1) {ι : Type} [DecidableEq ι] (s : Finset ι)
    {F : ι → (V → Fin k) → ℝ} {a : ι → ℝ} {A : ι → V → ℝ} {L : ι → V → V → ℝ}
    {K : ι → V → V → V → ℝ} (H : ∀ i ∈ s, Tri R (F i) (a i) (A i) (L i) (K i)) :
    Tri R (fun x => ∏ i ∈ s, F i x) (∑ i ∈ s, a i) (fun v => ∑ i ∈ s, A i v)
      (fun v w => ∑ i ∈ s, L i v w) fun v w t => ∑ i ∈ s, K i v w t := by
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert i s hi ih =>
    simp only [prod_insert hi, sum_insert hi]
    exact (H i (mem_insert_self _ _)).mul hR (ih fun j hj => H j (mem_insert_of_mem hj))

theorem exp (hR : R.card ≤ 1) {H : (V → Fin k) → ℝ} (h0 : wt₀ (arr 8 R H) ≤ a)
    (h1 : ∀ i, wt₁ (arr 8 R H) i ≤ A i) (h2 : ∀ i j, i ≠ j → wt₂ (arr 8 R H) i j ≤ L i j)
    (h3 : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → wt₃ (arr 8 R H) i j l ≤ K i j l) :
    Tri R (fun x => Real.exp (H x)) a A L K := by
  have ha : 0 ≤ a := (wt₀_nonneg (arr_nonneg (Λ := 8) R H)).trans h0
  have hA : ∀ i, 0 ≤ A i := fun i => (wt₁_nonneg (arr_nonneg (Λ := 8) R H) i).trans (h1 i)
  have hL : ∀ i j, i ≠ j → 0 ≤ L i j := fun i j hij =>
    (wt₂_nonneg (arr_nonneg R H) i j).trans (h2 i j hij)
  refine ⟨Typ.exp hR h0 h1 h2, fun i j l hij hil hjl => ?_⟩
  have hK := (wt₃_nonneg (arr_nonneg (Λ := 8) R H) i j l).trans (h3 i j l hij hil hjl)
  have key : ∀ᶠ n : ℕ in atTop, wt₃ (arr 8 R fun x => (1 + H x / n) ^ n) i j l ≤ Real.exp a * (K i j l
      + (L i j * A l + L i l * A j + L j l * A i) + A i * A j * A l) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hi : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
    have hb : ∀ B, arr 8 R (fun x => 1 + H x / n) B
        ≤ arr 8 R (fun _ : V → Fin k => (1 : ℝ)) B + (n : ℝ)⁻¹ * arr 8 R H B := fun B => by
      refine (arr_add _ _ B).trans (add_le_add_right ?_ _)
      have := arr_const_mul (Λ := 8) (R := R) (n : ℝ)⁻¹ H B
      rw [abs_of_nonneg hi] at this
      simpa only [div_eq_inv_mul] using this
    have he : 1 ≤ Real.exp ((n : ℝ)⁻¹ * a) := Real.one_le_exp (by positivity)
    have step : Tri R (fun x => 1 + H x / n) ((n : ℝ)⁻¹ * a) (fun i => (n : ℝ)⁻¹ * A i)
        (fun i j => (n : ℝ)⁻¹ * L i j) fun i j l => (n : ℝ)⁻¹ * wt₃ (arr 8 R H) i j l := by
      refine ⟨Typ.one_add_div h0 h1 h2 hn, fun i j l hij hil hjl => ?_⟩
      refine (wt₃_mono hb i j l).trans ?_
      rw [wt₃_add, wt₃_mul, wt₃_arr_const, zero_add]
      have q : ∀ i, 0 ≤ (n : ℝ)⁻¹ * A i := fun i => mul_nonneg hi (hA i)
      have q2 : ∀ i j, i ≠ j → 0 ≤ (n : ℝ)⁻¹ * L i j := fun i j h => mul_nonneg hi (hL i j h)
      have e0 := mul_nonneg hi (wt₃_nonneg (arr_nonneg (Λ := 8) R H) i j l)
      have e1 := mul_nonneg (q2 i j hij) (q l)
      have e2 := mul_nonneg (q2 i l hil) (q j)
      have e3 := mul_nonneg (q2 j l hjl) (q i)
      have e4 := mul_nonneg (mul_nonneg (q i) (q j)) (q l)
      refine le_trans ?_ (le_mul_of_one_le_left (by linarith) he)
      linarith
    have h5 := (step.pow hR n).h3 i j l hij hil hjl
    simp only [mul_inv_cancel_left₀ hn'.ne'] at h5
    refine h5.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    linarith [h3 i j l hij hil hjl]
  have hl : Tendsto (fun (n : ℕ) x => (1 + H x / n) ^ n) atTop (𝓝 fun x => Real.exp (H x)) :=
    tendsto_pi_nhds.mpr fun x => Real.tendsto_one_add_div_pow_exp (H x)
  exact le_of_tendsto (tendsto_finsetSum _ fun B _ =>
    (((continuous_arr R B).tendsto _).comp hl).mul_const _) key

theorem mat {M : Fin k → Fin k → ℝ} (hM : Adm k M) {u j : V} (huj : u ≠ j) :
    Tri {u} (fun x : V → Fin k => M (x u) (x j)) (4 / k + 48 / k)
      (fun i => if i = j then 48 / k else 0) (fun _ _ => 0) fun _ _ _ => 0 := by
  refine ⟨Typ.mat hM huj, fun a b c hab hac hbc => ?_⟩
  have hd : Dep {u, j} fun x : V → Fin k => M (x u) (x j) := fun x y h => by
    simp only [h u (by simp), h j (by simp)]
  have : wt₃ (arr 8 {u} fun x : V → Fin k => M (x u) (x j)) a b c = 0 := by
    refine sum_eq_zero fun B _ => ?_
    by_cases hB : B ⊆ {u, j}
    · have : ¬ (a ∈ B ∧ b ∈ B ∧ c ∈ B) := by
        rintro ⟨h1, h2, h3⟩
        have h1 := hB h1; have h2 := hB h2; have h3 := hB h3
        simp only [mem_insert, mem_singleton] at h1 h2 h3
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
          simp_all
      unfold memb
      by_cases h1 : a ∈ B <;> by_cases h2 : b ∈ B <;> by_cases h3 : c ∈ B <;> simp_all
    · rw [arr_eq_zero hd hB, zero_mul]
  rw [this]
  refine mul_nonneg (Real.exp_pos _).le ?_
  have : ∀ i, (0 : ℝ) ≤ if i = j then (48 / k : ℝ) else 0 := fun i => by split_ifs <;> positivity
  have := mul_nonneg (mul_nonneg (this a) (this b)) (this c)
  simpa using this

end Tri

/-! ### The update -/

/-- The weight of the sets containing `u` and three further vertices. -/
noncomputable def pw₄ (u : V) (F : (V → Fin k) → ℝ) (i j l : V) : ℝ :=
  (∑ B, arr 8 ∅ F B * (memb u B * (memb i B * (memb j B * memb l B)))) / 8

theorem pw₄_nonneg (u : V) (F : (V → Fin k) → ℝ) (i j l : V) : 0 ≤ pw₄ u F i j l :=
  div_nonneg (sum_nonneg fun _ _ => mul_nonneg (arr_nonneg _ _ _) (mul_nonneg (memb_nonneg _ _)
    (memb₃_nonneg _ _ _ _))) (by norm_num)

theorem pw₃_eq (i : V) (F : (V → Fin k) → ℝ) (j l : V) : pw₃ 8 i F j l = wt₃ (arr 8 ∅ F) i j l / 8 := rfl

theorem pw₃_perm (i : V) (F : (V → Fin k) → ℝ) (j l : V) : pw₃ 8 i F j l = pw₃ 8 j F i l := by
  unfold pw₃; congr 1; exact sum_congr rfl fun B _ => by ring

theorem pw₃_comm (i : V) (F : (V → Fin k) → ℝ) (j l : V) : pw₃ 8 i F j l = pw₃ 8 i F l j := by
  unfold pw₃; congr 1; exact sum_congr rfl fun B _ => by ring

theorem wt₃_inter (i j l : V) : wt₃ (arr 8 {u} (inter u F)) i j l ≤ pw₄ u F i j l :=
  sum_inter_le (φ := fun B => memb i B * (memb j B * memb l B)) (by simp [memb])
    (memb₃_nonneg i j l) fun B => mul_le_mul (memb_insert i u B)
      (mul_le_mul (memb_insert j u B) (memb_insert l u B) (memb_nonneg _ _) (memb_nonneg _ _))
      (mul_nonneg (memb_nonneg _ _) (memb_nonneg _ _)) (memb_nonneg _ _)

theorem pw₃_eu (i j l : V) : pw₃ 8 i (eu u F) j l ≤ pw₃ 8 i F j l - pw₄ u F i j l := by
  unfold pw₃ pw₄
  push_cast
  rw [← sub_div, ← sum_sub_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun B _ => ?_) (by norm_num)
  have := mul_le_mul_of_nonneg_right (arr_eu (Λ := 8) (F := F) (u := u) B) (memb₃_nonneg i j l B)
  linarith

/-- **The weights of triples after averaging out `u`.** -/
theorem third_update {M : V → Fin k → Fin k → ℝ} {N : Finset V} {s : Fin k → ℝ} {q : ℕ} {b : ℝ}
    (H : Site u F M N s q b) (c : ℝ) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    pw₃ 8 i (fun x => eu u F x + (c + Real.log (site u s (fac u F M N) x))) j l ≤ pw₃ 8 i F j l
      + 1700 * (((pwu 8 u F i + if i ∈ N then (48 / k : ℝ) else 0) * pw₃ 8 u F j l
        + (pwu 8 u F j + if j ∈ N then (48 / k : ℝ) else 0) * pw₃ 8 u F i l
        + (pwu 8 u F l + if l ∈ N then (48 / k : ℝ) else 0) * pw₃ 8 u F i j)
        + (pwu 8 u F i + if i ∈ N then (48 / k : ℝ) else 0)
          * (pwu 8 u F j + if j ∈ N then (48 / k : ℝ) else 0)
          * (pwu 8 u F l + if l ∈ N then (48 / k : ℝ) else 0)) := by
  have hR : ({u} : Finset V).card ≤ 1 := by simp
  set κ : V → ℝ := fun i => pwu 8 u F i + if i ∈ N then (48 / k : ℝ) else 0 with hκ
  have hκ0 : ∀ i, 0 ≤ κ i := fun i => add_nonneg (pwu_nonneg i) (by split_ifs <;> positivity)
  have hL0 := pw₃_nonneg (Λ := 8) u F
  -- the factors
  have t1 : Tri {u} (fun x => Real.exp (inter u F x)) (b + ∑ i, pwu 8 u F i) (pwu 8 u F) (pw₃ 8 u F)
      (pw₄ u F) := Tri.exp hR H.wt₀_inter_le wt₁_inter (fun i j _ => wt₂_inter i j)
    fun i j l _ _ _ => wt₃_inter i j l
  have t2 := Tri.prod (R := {u}) hR N fun j hj =>
    Tri.mat (V := V) (H.adm j hj) (u := u) (j := j) fun e => H.notMem (e ▸ hj)
  have hA : (fun i => ∑ j ∈ N, if i = j then (48 / k : ℝ) else 0)
      = fun i => if i ∈ N then (48 / k : ℝ) else 0 := by
    funext i; rw [sum_ite_eq]
  simp only [sum_const_zero, hA] at t2
  have t3 := (t1.mul hR t2).h3 i j l hij hil hjl
  simp only [add_zero] at t3
  change wt₃ (arr 8 {u} (fac u F M N)) i j l ≤ _ * (pw₄ u F i j l + (pw₃ 8 u F i j * κ l
    + pw₃ 8 u F i l * κ j + pw₃ 8 u F j l * κ i) + κ i * κ j * κ l) at t3
  have he : Real.exp (b + ∑ i, pwu 8 u F i + ∑ _j ∈ N, (4 / k + 48 / k : ℝ)) ≤ 2 :=
    (Real.exp_le_exp.mpr H.total_le).trans H.exp_le
  -- the average
  set h : (V → Fin k) → ℝ := fun x => site u s (fac u F M N) x + -1 with hh
  have hω := arr_nonneg (Λ := 8) ∅ h
  have s0 : wt₀ (arr 8 ∅ h) ≤ 1 / 4 := H.wt₀_le
  have s1 : ∀ i, wt₁ (arr 8 ∅ h) i ≤ 4 * κ i := H.wt₁_le
  have s2 : ∀ i j, i ≠ j → wt₂ (arr 8 ∅ h) i j ≤ 4 * (pw₃ 8 u F i j + κ i * κ j) := fun i j hij =>
    H.wt₂_le hij
  have b0 := pw₄_nonneg u F i j l
  have b1 := mul_nonneg (hL0 i j) (hκ0 l)
  have b2 := mul_nonneg (hL0 i l) (hκ0 j)
  have b3 := mul_nonneg (hL0 j l) (hκ0 i)
  have b4 := mul_nonneg (mul_nonneg (hκ0 i) (hκ0 j)) (hκ0 l)
  have s3 : wt₃ (arr 8 ∅ h) i j l ≤ 4 * (pw₄ u F i j l + (pw₃ 8 u F i j * κ l
      + pw₃ 8 u F i l * κ j + pw₃ 8 u F j l * κ i) + κ i * κ j * κ l) := by
    have h1 : wt₃ (arr 8 ∅ h) i j l ≤ wt₃ (fun B => 2 * arr 8 {u} (fac u F M N) B) i j l := by
      refine sum_le_sum fun B _ => ?_
      rcases eq_or_ne B ∅ with rfl | hB
      · simp [memb]
      · exact mul_le_mul_of_nonneg_right (H.arr_le hB) (memb₃_nonneg _ _ _ _)
    rw [wt₃_mul] at h1
    have := mul_le_mul_of_nonneg_right he (show 0 ≤ pw₄ u F i j l + (pw₃ 8 u F i j * κ l
      + pw₃ 8 u F i l * κ j + pw₃ 8 u F j l * κ i) + κ i * κ j * κ l by linarith)
    linarith
  have hlog := sum_arr_log s0 (memb₃_nonneg i j l) fun n => wt₃_pwW hω s0 i j l n
  have e1 : ∀ x, 1 + h x = site u s (fac u F M N) x := fun x => by simp only [hh]; ring
  simp only [e1] at hlog
  -- products
  have p1 : ∀ i j l, i ≠ j → wt₂ (arr 8 ∅ h) i j * wt₁ (arr 8 ∅ h) l
      ≤ 16 * (pw₃ 8 u F i j * κ l + κ i * κ j * κ l) := fun i j l hij => by
    have := mul_le_mul (s2 i j hij) (s1 l) (wt₁_nonneg hω l) ((wt₂_nonneg hω i j).trans (s2 i j hij))
    linarith
  have p2 : wt₁ (arr 8 ∅ h) i * wt₁ (arr 8 ∅ h) j * wt₁ (arr 8 ∅ h) l ≤ 64 * (κ i * κ j * κ l) := by
    have h1 := mul_le_mul (s1 i) (s1 j) (wt₁_nonneg hω j) ((wt₁_nonneg hω i).trans (s1 i))
    have := mul_le_mul h1 (s1 l) (wt₁_nonneg hω l)
      (mul_nonneg ((wt₁_nonneg hω i).trans (s1 i)) ((wt₁_nonneg hω j).trans (s1 j)))
    linarith
  have h1 : wt₃ (arr 8 ∅ fun x => eu u F x + (c + Real.log (site u s (fac u F M N) x))) i j l
      ≤ wt₃ (arr 8 ∅ (eu u F)) i j l
        + (0 + wt₃ (arr 8 ∅ fun x => Real.log (site u s (fac u F M N) x)) i j l) := by
    rw [← wt₃_arr_const (R := ∅) (V := V) (k := k) c i j l, ← wt₃_add, ← wt₃_add]
    exact wt₃_mono (fun T => (arr_add _ _ T).trans (add_le_add_right (arr_add _ _ T) _)) i j l
  have h2 := pw₃_eu (F := F) (u := u) i j l
  rw [pw₃_eq, pw₃_eq] at h2
  rw [pw₃_eq, pw₃_eq]
  change wt₃ _ i j l / 8 ≤ _ + 1700 * ((κ i * pw₃ 8 u F j l + κ j * pw₃ 8 u F i l + κ l * pw₃ 8 u F i j)
    + κ i * κ j * κ l)
  have h3 : wt₃ (arr 8 ∅ fun x => Real.log (site u s (fac u F M N) x)) i j l ≤ _ := hlog
  have q1 := p1 i j l hij
  have q2 := p1 i l j hil
  have q3 := p1 j l i hjl
  linarith

end Outerplanar.Wecc.Dichotomy
