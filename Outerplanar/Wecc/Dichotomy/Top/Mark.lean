/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Top.Site

/-!
# Changing many labels at once

`dl T τ₀ τ₁ F` is the difference of `F` between two assignments `τ₀`, `τ₁` of **all** coordinates in `T`, as
a function of the other coordinates. Its single weight `wt₁ (arr 8 ∅ (dl T τ₀ τ₁ F)) i / 8` controls the
rectangular differences of `F` between a label change at `i` and an arbitrary change in `T`.

`mark_update`: averaging out a vertex `u ∉ T` adds to the single weight at `i` at most
`33 * A i * (e + Y)`. Here `A i` is the total of the pair weight at `u i` and the matrix at `u i`, `Y` is
the single weight at `u`, and `e ≥ 1` if a matrix joins `u` to `T`. The size of `T` does not enter.

`Dyp` is the analogue of `Typ` for a pair of functions: the parameters add under products.

## Provenance

`Outerplanar/Wecc/ConnectedBoundary.md`, §§3–4 (Codex). The products of pairs, which replace the
differentiation along a segment, are by Claude. Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset Filter Topology
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k]
  {R B T : Finset V} {f g f' g' F : (V → Fin k) → ℝ} {τ τ₀ τ₁ : V → Fin k} {u i : V}

/-! ### Fixing the labels in a set -/

/-- The labels in `T` are replaced by those of `τ`. -/
def pin (T : Finset V) (τ x : V → Fin k) : V → Fin k := T.piecewise τ x

theorem pin_of_notMem {v : V} (hv : v ∉ T) (x : V → Fin k) : pin T τ x v = x v :=
  piecewise_eq_of_notMem _ _ _ hv

theorem pin_update (hu : u ∉ T) (x : V → Fin k) (c : Fin k) :
    pin T τ (Function.update x u c) = Function.update (pin T τ x) u c :=
  piecewise_update hu x τ c

theorem dep_pin (f : (V → Fin k) → ℝ) : Dep Tᶜ fun x => f (pin T τ x) := fun x y h => by
  refine congrArg f (funext fun v => ?_)
  by_cases hv : v ∈ T
  · simp [pin, hv]
  · rw [pin_of_notMem hv, pin_of_notMem hv, h v (mem_compl.mpr hv)]

theorem dif_pin (hB : Disjoint B T) (x y : V → Fin k) :
    dif B (fun z => f (pin T τ z)) x y = dif B f (pin T τ x) y := by
  refine sum_congr rfl fun A hA => ?_
  refine congrArg (fun z => (-1) ^ A.card * f z) (funext fun v => ?_)
  by_cases hv : v ∈ T
  · have hA : v ∉ A := fun h => disjoint_right.mp hB hv (mem_powerset.mp hA h)
    simp [pin, hv, hA]
  · rw [pin_of_notMem hv]
    by_cases hA : v ∈ A
    · simp [hA]
    · simp [hA, pin_of_notMem hv]

theorem arr_pin (hR : Disjoint R T) (f : (V → Fin k) → ℝ) (B : Finset V) :
    arr 8 R (fun x => f (pin T τ x)) B ≤ arr 8 R f B := by
  by_cases hB : Disjoint B T
  · unfold arr
    split_ifs
    · refine mul_le_mul_of_nonneg_left (nm_mono_of fun w => mx_le fun x y hx hy => ?_) (by positivity)
      rw [dif_pin hB]
      refine abs_dif_le_mx (fun v hv => ?_) hy
      rw [pin_of_notMem fun h => disjoint_right.mp (disjoint_union_left.mpr ⟨hB, hR⟩) h hv]
      exact hx v hv
    · exact le_rfl
  · obtain ⟨v, hv, hvT⟩ := not_disjoint_iff.mp hB
    rw [arr_eq_zero (dep_pin f) fun h => mem_compl.mp (h hv) hvT]
    exact arr_nonneg _ _ _

/-- The difference between two assignments of the coordinates in `T`. -/
def dl (T : Finset V) (τ₀ τ₁ : V → Fin k) (F : (V → Fin k) → ℝ) (x : V → Fin k) : ℝ :=
  F (pin T τ₁ x) - F (pin T τ₀ x)

theorem dep_dl {S : Finset V} (hF : Dep S F) : Dep S (dl T τ₀ τ₁ F) := by
  have h : ∀ τ : V → Fin k, Dep S fun x => F (pin T τ x) := fun τ x y h => hF _ _ fun v hv => by
    by_cases hT : v ∈ T
    · simp [pin, hT]
    · rw [pin_of_notMem hT, pin_of_notMem hT, h v hv]
  exact (h τ₁).sub (h τ₀)

theorem eu_pin (hu : u ∉ T) (F : (V → Fin k) → ℝ) (x : V → Fin k) :
    eu u F (pin T τ x) = eu u (fun x => F (pin T τ x)) x := by
  refine expect_congr rfl fun c _ => ?_
  change _ = F (pin T τ (Function.update x u c))
  rw [pin_update hu]

theorem dl_eu (hu : u ∉ T) (x : V → Fin k) : dl T τ₀ τ₁ (eu u F) x = eu u (dl T τ₀ τ₁ F) x := by
  rw [dl, eu_pin hu, eu_pin hu]
  exact (expect_sub_distrib _ _ _).symm

/-! ### Pairs of functions -/

/-- Moment bounds for two functions and their difference. -/
structure Dyp (R : Finset V) (f g : (V → Fin k) → ℝ) (a : ℝ) (A : V → ℝ) (Y : ℝ) (L : V → ℝ) :
    Prop where
  f0 : wt₀ (arr 8 R f) ≤ Real.exp a
  g0 : wt₀ (arr 8 R g) ≤ Real.exp a
  f1 : ∀ i, wt₁ (arr 8 R f) i ≤ Real.exp a * A i
  g1 : ∀ i, wt₁ (arr 8 R g) i ≤ Real.exp a * A i
  d0 : wt₀ (arr 8 R fun x => g x - f x) ≤ Real.exp a * Y
  d1 : ∀ i, wt₁ (arr 8 R fun x => g x - f x) i ≤ Real.exp a * (L i + A i * Y)

variable {a a' Y Y' : ℝ} {A A' L L' : V → ℝ}

theorem Typ.dyp {L : V → V → ℝ} (h : Typ 8 R f a A L) : Dyp R f f a A 0 fun _ => 0 := by
  have e : (fun x => f x - f x) = fun _ => (0 : ℝ) := funext fun x => sub_self _
  refine ⟨h.h0, h.h0, h.h1, h.h1, ?_, fun i => ?_⟩
  · rw [e, mul_zero]; exact wt₀_arr_const le_rfl
  · rw [e, wt₁_arr_const]; simp

namespace Dyp

theorem mul (hR : R.card ≤ 1) (H : Dyp R f g a A Y L) (H' : Dyp R f' g' a' A' Y' L') :
    Dyp R (fun x => f x * f' x) (fun x => g x * g' x) (a + a') (fun i => A i + A' i) (Y + Y')
      fun i => L i + L' i := by
  have n := fun f : (V → Fin k) → ℝ => arr_nonneg (Λ := 8) R f
  have e : 0 < Real.exp a := Real.exp_pos _
  have w0 : ∀ f f' : (V → Fin k) → ℝ, wt₀ (arr 8 R fun x => f x * f' x)
      ≤ wt₀ (arr 8 R f) * wt₀ (arr 8 R f') := fun f f' =>
    (wt₀_mono (arr_mul hR f f')).trans (le_of_eq wt₀_convW)
  have w1 : ∀ (f f' : (V → Fin k) → ℝ) i, wt₁ (arr 8 R fun x => f x * f' x) i
      ≤ wt₁ (arr 8 R f) i * wt₀ (arr 8 R f') + wt₀ (arr 8 R f) * wt₁ (arr 8 R f') i := fun f f' i =>
    (wt₁_mono (arr_mul hR f f') i).trans (wt₁_convW (n f) (n f') i)
  have hd : (fun x => g x * g' x - f x * f' x)
      = fun x => (g x - f x) * g' x + f x * (g' x - f' x) := by funext x; ring
  have p1 : ∀ i, 0 ≤ Real.exp a * A i := fun i => (wt₁_nonneg (n f) i).trans (H.f1 i)
  have p2 : 0 ≤ Real.exp a * Y := (wt₀_nonneg (n _)).trans H.d0
  have p3 : ∀ i, 0 ≤ Real.exp a * (L i + A i * Y) := fun i => (wt₁_nonneg (n _) i).trans (H.d1 i)
  have one : ∀ {f f' : (V → Fin k) → ℝ}, wt₀ (arr 8 R f) ≤ Real.exp a → wt₀ (arr 8 R f') ≤ Real.exp a' →
      (∀ i, wt₁ (arr 8 R f) i ≤ Real.exp a * A i) → (∀ i, wt₁ (arr 8 R f') i ≤ Real.exp a' * A' i) →
      ∀ i, wt₁ (arr 8 R fun x => f x * f' x) i ≤ Real.exp a * Real.exp a' * (A i + A' i) := by
    intro f f' h0 h0' h1 h1' i
    have e1 := mul_le_mul (h1 i) h0' (wt₀_nonneg (n _)) (p1 i)
    have e2 := mul_le_mul h0 (h1' i) (wt₁_nonneg (n _) i) e.le
    linarith [w1 f f' i]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun i => ?_⟩ <;> rw [Real.exp_add]
  · exact (w0 f f').trans (mul_le_mul H.f0 H'.f0 (wt₀_nonneg (n _)) e.le)
  · exact (w0 g g').trans (mul_le_mul H.g0 H'.g0 (wt₀_nonneg (n _)) e.le)
  · exact one H.f0 H'.f0 H.f1 H'.f1
  · exact one H.g0 H'.g0 H.g1 H'.g1
  · rw [hd]
    refine (wt₀_mono (arr_add _ _)).trans ?_
    rw [wt₀_add]
    have e1 := (w0 (fun x => g x - f x) g').trans (mul_le_mul H.d0 H'.g0 (wt₀_nonneg (n _)) p2)
    have e2 := (w0 f fun x => g' x - f' x).trans (mul_le_mul H.f0 H'.d0 (wt₀_nonneg (n _)) e.le)
    linarith
  · rw [hd]
    refine (wt₁_mono (arr_add _ _) i).trans ?_
    rw [wt₁_add]
    have e1 := w1 (fun x => g x - f x) g' i
    have e2 := w1 f (fun x => g' x - f' x) i
    have e3 := mul_le_mul (H.d1 i) H'.g0 (wt₀_nonneg (n _)) (p3 i)
    have e4 := mul_le_mul H.d0 (H'.g1 i) (wt₁_nonneg (n _) i) p2
    have e5 := mul_le_mul (H.f1 i) H'.d0 (wt₀_nonneg (n _)) (p1 i)
    have e6 := mul_le_mul H.f0 (H'.d1 i) (wt₁_nonneg (n _) i) e.le
    linarith

theorem pow (hR : R.card ≤ 1) (H : Dyp R f g a A Y L) (n : ℕ) :
    Dyp R (fun x => f x ^ n) (fun x => g x ^ n) (n * a) (fun i => n * A i) (n * Y)
      fun i => n * L i := by
  induction n with
  | zero => simpa using (Typ.one (V := V) (k := k) (R := R)).dyp
  | succ n ih =>
    have := ih.mul hR H
    simp only [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact this

theorem lim {f' g' : ℕ → (V → Fin k) → ℝ} (h : ∀ᶠ n in atTop, Dyp R (f' n) (g' n) a A Y L)
    (hf : ∀ x, Tendsto (fun n => f' n x) atTop (𝓝 (f x)))
    (hg : ∀ x, Tendsto (fun n => g' n x) atTop (𝓝 (g x))) : Dyp R f g a A Y L := by
  have hc : ∀ {φ : ℕ → (V → Fin k) → ℝ} {ψ : (V → Fin k) → ℝ},
      (∀ x, Tendsto (fun n => φ n x) atTop (𝓝 (ψ x))) → ∀ B,
      Tendsto (fun n => arr 8 R (φ n) B) atTop (𝓝 (arr 8 R ψ B)) := fun hl B =>
    ((continuous_arr R B).tendsto _).comp (tendsto_pi_nhds.mpr hl)
  have hd : ∀ x, Tendsto (fun n => g' n x - f' n x) atTop (𝓝 (g x - f x)) := fun x =>
    (hg x).sub (hf x)
  refine ⟨?_, ?_, fun i => ?_, fun i => ?_, ?_, fun i => ?_⟩
  · exact le_of_tendsto (tendsto_finsetSum _ fun B _ => hc hf B) (h.mono fun n hn => hn.f0)
  · exact le_of_tendsto (tendsto_finsetSum _ fun B _ => hc hg B) (h.mono fun n hn => hn.g0)
  · exact le_of_tendsto (tendsto_finsetSum _ fun B _ => (hc hf B).mul_const _)
      (h.mono fun n hn => hn.f1 i)
  · exact le_of_tendsto (tendsto_finsetSum _ fun B _ => (hc hg B).mul_const _)
      (h.mono fun n hn => hn.g1 i)
  · exact le_of_tendsto (tendsto_finsetSum _ fun B _ => hc hd B) (h.mono fun n hn => hn.d0)
  · exact le_of_tendsto (tendsto_finsetSum _ fun B _ => (hc hd B).mul_const _)
      (h.mono fun n hn => hn.d1 i)

/-- **The exponential of a pair.** -/
theorem exp (hR : R.card ≤ 1) {H H' : (V → Fin k) → ℝ} (h0 : wt₀ (arr 8 R H) ≤ a)
    (h0' : wt₀ (arr 8 R H') ≤ a) (h1 : ∀ i, wt₁ (arr 8 R H) i ≤ A i) (h1' : ∀ i, wt₁ (arr 8 R H') i ≤ A i)
    (d0 : wt₀ (arr 8 R fun x => H' x - H x) ≤ Y) (d1 : ∀ i, wt₁ (arr 8 R fun x => H' x - H x) i ≤ L i) :
    Dyp R (fun x => Real.exp (H x)) (fun x => Real.exp (H' x)) a A Y L := by
  have ha : 0 ≤ a := (wt₀_nonneg (arr_nonneg (Λ := 8) R H)).trans h0
  have hA : ∀ i, 0 ≤ A i := fun i => (wt₁_nonneg (arr_nonneg (Λ := 8) R H) i).trans (h1 i)
  have hY : 0 ≤ Y := (wt₀_nonneg (arr_nonneg (Λ := 8) R _)).trans d0
  have hL : ∀ i, 0 ≤ L i := fun i => (wt₁_nonneg (arr_nonneg (Λ := 8) R _) i).trans (d1 i)
  refine lim (f' := fun n x => (1 + H x / n) ^ n) (g' := fun n x => (1 + H' x / n) ^ n) ?_
    (fun x => Real.tendsto_one_add_div_pow_exp (H x)) fun x => Real.tendsto_one_add_div_pow_exp (H' x)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hi : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  have hs : ∀ (H : (V → Fin k) → ℝ) B, arr 8 R (fun x => H x / n) B ≤ (n : ℝ)⁻¹ * arr 8 R H B := by
    intro H B
    have := arr_const_mul (Λ := 8) (R := R) (n : ℝ)⁻¹ H B
    rw [abs_of_nonneg hi] at this
    simpa only [div_eq_inv_mul] using this
  have hb : ∀ (H : (V → Fin k) → ℝ) B, arr 8 R (fun x => 1 + H x / n) B
      ≤ arr 8 R (fun _ : V → Fin k => (1 : ℝ)) B + (n : ℝ)⁻¹ * arr 8 R H B := fun H B =>
    (arr_add _ _ B).trans (add_le_add_right (hs H B) _)
  have he : 1 ≤ Real.exp ((n : ℝ)⁻¹ * a) := Real.one_le_exp (by positivity)
  have q0 : ∀ {H : (V → Fin k) → ℝ}, wt₀ (arr 8 R H) ≤ a →
      wt₀ (arr 8 R fun x => 1 + H x / n) ≤ Real.exp ((n : ℝ)⁻¹ * a) := by
    intro H h0
    refine (wt₀_mono (hb H)).trans ?_
    rw [wt₀_add, wt₀_mul]
    have := mul_le_mul_of_nonneg_left h0 hi
    have := wt₀_arr_const (Λ := 8) (R := R) (V := V) (k := k) zero_le_one
    have := Real.add_one_le_exp ((n : ℝ)⁻¹ * a)
    linarith
  have q1 : ∀ {H : (V → Fin k) → ℝ}, (∀ i, wt₁ (arr 8 R H) i ≤ A i) → ∀ i,
      wt₁ (arr 8 R fun x => 1 + H x / n) i ≤ Real.exp ((n : ℝ)⁻¹ * a) * ((n : ℝ)⁻¹ * A i) := by
    intro H h1 i
    refine (wt₁_mono (hb H) i).trans ?_
    rw [wt₁_add, wt₁_mul, wt₁_arr_const, zero_add]
    exact (mul_le_mul_of_nonneg_left (h1 i) hi).trans
      (le_mul_of_one_le_left (mul_nonneg hi (hA i)) he)
  have hd : (fun x => 1 + H' x / n - (1 + H x / n)) = fun x => (H' x - H x) / n := by
    funext x; ring
  have key : Dyp R (fun x => 1 + H x / n) (fun x => 1 + H' x / n) ((n : ℝ)⁻¹ * a)
      (fun i => (n : ℝ)⁻¹ * A i) ((n : ℝ)⁻¹ * Y) fun i => (n : ℝ)⁻¹ * L i := by
    refine ⟨q0 h0, q0 h0', q1 h1, q1 h1', ?_, fun i => ?_⟩
    · rw [hd]
      refine (wt₀_mono (hs _)).trans ?_
      rw [wt₀_mul]
      exact (mul_le_mul_of_nonneg_left d0 hi).trans
        (le_mul_of_one_le_left (mul_nonneg hi hY) he)
    · rw [hd]
      refine (wt₁_mono (hs _) i).trans ?_
      rw [wt₁_mul]
      have e1 := mul_nonneg (mul_nonneg hi (hA i)) (mul_nonneg hi hY)
      have e2 := mul_nonneg hi (hL i)
      exact (mul_le_mul_of_nonneg_left (d1 i) hi).trans
        ((le_add_of_nonneg_right e1).trans (le_mul_of_one_le_left (add_nonneg e2 e1) he))
  have := key.pow hR n
  simpa only [mul_inv_cancel_left₀ hn'.ne'] using this

end Dyp

/-! ### The difference of two logarithms -/

/-- **The single weights of the difference of two logarithms.** -/
theorem wt₁_arr_log_sub {h h' : (V → Fin k) → ℝ} {c y l : ℝ} (h4 : wt₀ (arr 8 ∅ h) ≤ 1 / 4)
    (h4' : wt₀ (arr 8 ∅ h') ≤ 1 / 4) (hc : wt₁ (arr 8 ∅ h) i ≤ c) (hc' : wt₁ (arr 8 ∅ h') i ≤ c)
    (hy : wt₀ (arr 8 ∅ fun x => h' x - h x) ≤ y) (hl : wt₁ (arr 8 ∅ fun x => h' x - h x) i ≤ l) :
    wt₁ (arr 8 ∅ fun x => Real.log (1 + h' x) - Real.log (1 + h x)) i ≤ 2 * (l + 8 * (c * y)) := by
  have n := fun f : (V → Fin k) → ℝ => arr_nonneg (Λ := 8) ∅ f
  have hc0 : 0 ≤ c := (wt₁_nonneg (n h) i).trans hc
  have hy0 : 0 ≤ y := (wt₀_nonneg (n _)).trans hy
  have hl0 : 0 ≤ l := (wt₁_nonneg (n _) i).trans hl
  have hcy := mul_nonneg hc0 hy0
  have hx : ∀ {h : (V → Fin k) → ℝ}, wt₀ (arr 8 ∅ h) ≤ 1 / 4 → ∀ x, |h x| ≤ 1 / 4 := fun {h} h4 x => by
    refine (abs_le_nm x).trans (le_trans ?_ h4)
    refine le_trans (le_of_eq ?_) (single_le_sum (fun T _ => n h T) (mem_univ ∅))
    rw [arr_empty_left, card_empty, pow_zero, one_mul]
  -- the powers
  have key : ∀ m : ℕ, wt₀ (arr 8 ∅ fun x => h' x ^ (m + 1) - h x ^ (m + 1)) ≤ (1 / 2) ^ m * y ∧
      wt₁ (arr 8 ∅ fun x => h' x ^ (m + 1) - h x ^ (m + 1)) i ≤ (1 / 2) ^ m * (l + 8 * (c * y)) := by
    intro m
    induction m with
    | zero => simp only [zero_add, pow_one, pow_zero, one_mul]; exact ⟨hy, by linarith⟩
    | succ m ih =>
      obtain ⟨i0, i1⟩ := ih
      set p : ℝ := (1 / 2) ^ m with hp
      have hp0 : 0 ≤ p := by positivity
      have e : (fun x => h' x ^ (m + 1 + 1) - h x ^ (m + 1 + 1))
          = fun x => (h' x - h x) * h' x ^ (m + 1) + h x * (h' x ^ (m + 1) - h x ^ (m + 1)) := by
        funext x; ring
      have r0 : wt₀ (arr 8 ∅ fun x => h' x ^ (m + 1)) ≤ 1 / 4 * p :=
        (wt₀_mono (arr_pow_le h' m)).trans ((wt₀_pwW (n h') h4' m).trans (quarter_pow_le m))
      have r1 : wt₁ (arr 8 ∅ fun x => h' x ^ (m + 1)) i ≤ p * c :=
        (wt₁_mono (arr_pow_le h' m) i).trans ((wt₁_pwW (n h') h4' i m).trans
          (mul_le_mul_of_nonneg_left hc' hp0))
      have w0 : ∀ f f' : (V → Fin k) → ℝ, wt₀ (arr 8 ∅ fun x => f x * f' x)
          ≤ wt₀ (arr 8 ∅ f) * wt₀ (arr 8 ∅ f') := fun f f' =>
        (wt₀_mono (arr_mul (by simp) f f')).trans (le_of_eq wt₀_convW)
      have w1 : ∀ (f f' : (V → Fin k) → ℝ), wt₁ (arr 8 ∅ fun x => f x * f' x) i
          ≤ wt₁ (arr 8 ∅ f) i * wt₀ (arr 8 ∅ f') + wt₀ (arr 8 ∅ f) * wt₁ (arr 8 ∅ f') i := fun f f' =>
        (wt₁_mono (arr_mul (by simp) f f') i).trans (wt₁_convW (n f) (n f') i)
      rw [pow_succ, ← hp, e]
      constructor
      · refine (wt₀_mono (arr_add _ _)).trans ?_
        rw [wt₀_add]
        have e1 := (w0 (fun x => h' x - h x) fun x => h' x ^ (m + 1)).trans
          (mul_le_mul hy r0 (wt₀_nonneg (n _)) hy0)
        have e2 := (w0 h fun x => h' x ^ (m + 1) - h x ^ (m + 1)).trans
          (mul_le_mul h4 i0 (wt₀_nonneg (n _)) (by norm_num))
        linarith
      · refine (wt₁_mono (arr_add _ _) i).trans ?_
        rw [wt₁_add]
        have e1 := w1 (fun x => h' x - h x) fun x => h' x ^ (m + 1)
        have e2 := w1 h fun x => h' x ^ (m + 1) - h x ^ (m + 1)
        have e3 := mul_le_mul hl r0 (wt₀_nonneg (n _)) hl0
        have e4 := mul_le_mul hy r1 (wt₁_nonneg (n _) i) hy0
        have e5 := mul_le_mul hc i0 (wt₀_nonneg (n _)) hc0
        have e6 := mul_le_mul h4 i1 (wt₁_nonneg (n _) i) (by norm_num)
        have e7 := mul_nonneg hp0 hl0
        linarith
  let s : ℕ → ℝ := fun n => (-1) ^ n / ((n : ℝ) + 1)
  have hs : ∀ n, |s n| ≤ 1 := fun n => by
    have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    change |(-1 : ℝ) ^ n / ((n : ℝ) + 1)| ≤ 1
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos this, div_le_one this]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let Φ : ℕ → (V → Fin k) → ℝ := fun m x => ∑ n ∈ range m, s n * (h' x ^ (n + 1) - h x ^ (n + 1))
  have hΦ : ∀ m, wt₁ (arr 8 ∅ (Φ m)) i ≤ ∑ n ∈ range m, (1 / 2) ^ n * (l + 8 * (c * y)) := by
    intro m
    induction m with
    | zero =>
      have : Φ 0 = fun _ => 0 := by funext x; simp [Φ]
      rw [this, wt₁_arr_const, range_zero, sum_empty]
    | succ m ih =>
      have : Φ (m + 1) = fun x => Φ m x + s m * (h' x ^ (m + 1) - h x ^ (m + 1)) := by
        funext x; exact sum_range_succ _ _
      rw [this, sum_range_succ]
      refine (wt₁_mono (arr_add _ _) i).trans ?_
      rw [wt₁_add]
      refine add_le_add ih ((wt₁_mono (fun T => ?_) i).trans (key m).2)
      exact (arr_const_mul _ _ T).trans (mul_le_of_le_one_left (arr_nonneg _ _ _) (hs m))
  have hlog : ∀ {h : (V → Fin k) → ℝ}, (∀ x, |h x| ≤ 1 / 4) → ∀ x,
      HasSum (fun n => s n * h x ^ (n + 1)) (Real.log (1 + h x)) := by
    intro h hx x
    have h1 := (Real.hasSum_pow_div_log_of_abs_lt_one (x := -h x)
      (by rw [abs_neg]; linarith [hx x])).neg
    rw [neg_neg, sub_neg_eq_add] at h1
    refine h1.congr_fun fun n => ?_
    change (-1) ^ n / ((n : ℝ) + 1) * h x ^ (n + 1) = _
    rw [neg_pow (h x) (n + 1), pow_succ (-1 : ℝ) n]
    ring
  have ht : Tendsto Φ atTop (𝓝 fun x => Real.log (1 + h' x) - Real.log (1 + h x)) := by
    refine tendsto_pi_nhds.mpr fun x => ?_
    refine (((hlog (hx h4') x).sub (hlog (hx h4) x)).congr_fun fun n => ?_).tendsto_sum_nat
    ring
  have hlim : Tendsto (fun m => wt₁ (arr 8 ∅ (Φ m)) i) atTop
      (𝓝 (wt₁ (arr 8 ∅ fun x => Real.log (1 + h' x) - Real.log (1 + h x)) i)) :=
    tendsto_finsetSum _ fun B _ => (((continuous_arr ∅ B).tendsto _).comp ht).mul_const _
  have hsum := hasSum_half.mul_right (l + 8 * (c * y))
  exact le_of_tendsto' hlim fun m => (hΦ m).trans
    (sum_le_hasSum _ (fun n _ => by positivity) hsum)

/-! ### One elimination step -/

/-- **The marked update.** -/
theorem mark_update {M : V → Fin k → Fin k → ℝ} {N : Finset V} {s : Fin k → ℝ} {q : ℕ} {b e : ℝ}
    (H : Site u F M N s q b) (hu : u ∉ T) (he0 : 0 ≤ e) (he : ∀ j ∈ N, j ∈ T → 1 ≤ e)
    (c : ℝ) :
    wt₁ (arr 8 ∅ (dl T τ₀ τ₁ fun x => eu u F x + (c + Real.log (site u s (fac u F M N) x)))) i / 8
      ≤ wt₁ (arr 8 ∅ (dl T τ₀ τ₁ F)) i / 8 + 33 * (pwu 8 u F i + if i ∈ N then (48 / k : ℝ) else 0)
        * (e + wt₁ (arr 8 ∅ (dl T τ₀ τ₁ F)) u / 8) := by
  set g := dl T τ₀ τ₁ F with hg
  set Ai := pwu 8 u F i + if i ∈ N then (48 / k : ℝ) else 0 with hAi
  set Yu := wt₁ (arr 8 ∅ g) u / 8 with hYu
  set I := site u s (fac u F M N) with hI
  set Q := ∑ B, arr 8 ∅ g B * (memb u B * memb i B) with hQ
  have hA0 : 0 ≤ Ai := add_nonneg (pwu_nonneg i) (by split_ifs <;> positivity)
  have hY0 : 0 ≤ Yu := div_nonneg (wt₁_nonneg (arr_nonneg _ _) u) (by norm_num)
  have hQ0 : 0 ≤ Q := sum_nonneg fun _ _ => mul_nonneg (arr_nonneg _ _ _)
    (mul_nonneg (memb_nonneg _ _) (memb_nonneg _ _))
  have hAY := mul_nonneg hA0 hY0
  have hAe := mul_nonneg hA0 he0
  let h : (V → Fin k) → (V → Fin k) → ℝ := fun τ x => I (pin T τ x) + -1
  have e1 : ∀ τ x, 1 + h τ x = I (pin T τ x) := fun τ x => by change 1 + (_ + -1) = _; ring
  -- the two parts of the update
  have hsplit : dl T τ₀ τ₁ (fun x => eu u F x + (c + Real.log (I x)))
      = fun x => eu u g x + (Real.log (1 + h τ₁ x) - Real.log (1 + h τ₀ x)) := by
    funext x
    rw [e1, e1, ← dl_eu hu]
    simp only [dl]; ring
  have h1 : wt₁ (arr 8 ∅ (eu u g)) i ≤ wt₁ (arr 8 ∅ g) i - Q := by
    rw [wt₁, wt₁, hQ, ← sum_sub_distrib]
    refine sum_le_sum fun B _ => ?_
    have := mul_le_mul_of_nonneg_right (arr_eu (Λ := 8) (F := g) (u := u) B) (memb_nonneg i B)
    linarith
  have hdj : Disjoint (∅ : Finset V) T := disjoint_empty_left _
  have hr : ∀ τ B, arr 8 ∅ (h τ) B ≤ arr 8 ∅ (fun x => I x + -1) B := fun τ B =>
    arr_pin (τ := τ) hdj (fun x => I x + -1) B
  have hw0 : ∀ τ, wt₀ (arr 8 ∅ (h τ)) ≤ 1 / 4 := fun τ => (wt₀_mono (hr τ)).trans H.wt₀_le
  have hw1 : ∀ τ, wt₁ (arr 8 ∅ (h τ)) i ≤ 4 * Ai := fun τ => (wt₁_mono (hr τ) i).trans (H.wt₁_le i)
  -- it is enough to bound the logarithms
  suffices hlog : wt₁ (arr 8 ∅ fun x => Real.log (1 + h τ₁ x) - Real.log (1 + h τ₀ x)) i
      ≤ Q + 264 * (Ai * (e + Yu)) by
    rw [hsplit]
    have h2 := wt₁_mono (arr_add (Λ := 8) (R := ∅) (eu u g)
      fun x => Real.log (1 + h τ₁ x) - Real.log (1 + h τ₀ x)) i
    rw [wt₁_add] at h2
    linarith
  by_cases hN : ∃ j ∈ N, j ∈ T
  · obtain ⟨j, hj, hjT⟩ := hN
    have h1e := he j hj hjT
    have es : (fun x => h τ₁ x - h τ₀ x) = fun x => h τ₁ x + -1 * h τ₀ x := by funext x; ring
    have hneg : ∀ B, arr 8 ∅ (fun x => h τ₁ x - h τ₀ x) B ≤ arr 8 ∅ (h τ₁) B + arr 8 ∅ (h τ₀) B := by
      intro B
      rw [es]
      refine (arr_add _ _ B).trans (add_le_add_right ?_ _)
      simpa using arr_const_mul (Λ := 8) (R := ∅) (-1) (h τ₀) B
    have d0 : wt₀ (arr 8 ∅ fun x => h τ₁ x - h τ₀ x) ≤ 1 / 2 := by
      refine (wt₀_mono hneg).trans ?_
      rw [wt₀_add]; linarith [hw0 τ₀, hw0 τ₁]
    have d1 : wt₁ (arr 8 ∅ fun x => h τ₁ x - h τ₀ x) i ≤ 8 * Ai := by
      refine (wt₁_mono hneg i).trans ?_
      rw [wt₁_add]; linarith [hw1 τ₀, hw1 τ₁]
    refine (wt₁_arr_log_sub (hw0 _) (hw0 _) (hw1 _) (hw1 _) d0 d1).trans ?_
    have := le_mul_of_one_le_right hA0 h1e
    linarith
  · push Not at hN
    have hRT : Disjoint ({u} : Finset V) T := disjoint_singleton_left.mpr hu
    have hR : ({u} : Finset V).card ≤ 1 := by simp
    let J : (V → Fin k) → (V → Fin k) → ℝ := fun τ x => Real.exp (inter u F (pin T τ x))
    let Pr : (V → Fin k) → ℝ := fun x => ∏ j ∈ N, M j (x u) (x j)
    have hfac : ∀ τ x, fac u F M N (pin T τ x) = J τ x * Pr x := by
      intro τ x
      change Real.exp _ * _ = Real.exp _ * _
      congr 1
      exact prod_congr rfl fun j hj => by rw [pin_of_notMem hu, pin_of_notMem (hN j hj)]
    have hdH : (fun x => inter u F (pin T τ₁ x) - inter u F (pin T τ₀ x)) = cen u g := by
      funext x
      rw [cen, ← dl_eu hu, hg]
      simp only [inter, dl, pin_of_notMem hu]
      ring
    have p0 : ∀ τ, wt₀ (arr 8 {u} fun x => inter u F (pin T τ x)) ≤ b + ∑ i, pwu 8 u F i := fun τ =>
      (wt₀_mono (arr_pin hRT _)).trans H.wt₀_inter_le
    have p1 : ∀ τ i, wt₁ (arr 8 {u} fun x => inter u F (pin T τ x)) i ≤ pwu 8 u F i := fun τ i =>
      (wt₁_mono (arr_pin hRT _) i).trans (wt₁_inter i)
    have hexp : Dyp {u} (J τ₀) (J τ₁) (b + ∑ i, pwu 8 u F i) (pwu 8 u F) Yu
        fun i => (∑ B, arr 8 ∅ g B * (memb u B * memb i B)) / 8 := by
      refine Dyp.exp hR (p0 _) (p0 _) (p1 _) (p1 _) ?_ fun i => ?_
      · rw [hdH]
        have := sum_cen_le (Λ := 8) (F := g) (u := u) (φ := fun _ => 1) (fun _ => zero_le_one) fun _ => le_rfl
        simp only [mul_one] at this
        exact this
      · rw [hdH]
        exact sum_cen_le (memb_nonneg i) (memb_insert i u)
    have hall := hexp.mul hR H.typ_prod.dyp
    simp only [add_zero] at hall
    have he2 : Real.exp (b + ∑ i, pwu 8 u F i + ∑ _j ∈ N, (4 / k + 48 / k : ℝ)) ≤ 2 :=
      (Real.exp_le_exp.mpr H.total_le).trans H.exp_le
    have hsite : ∀ B, arr 8 ∅ (fun x => h τ₁ x - h τ₀ x) B
        ≤ 2 * arr 8 {u} (fun x => J τ₁ x * Pr x - J τ₀ x * Pr x) B := by
      intro B
      have : (fun x => h τ₁ x - h τ₀ x) = site u s fun x => J τ₁ x * Pr x - J τ₀ x * Pr x := by
        funext x
        change I (pin T τ₁ x) + -1 - (I (pin T τ₀ x) + -1) = _
        rw [add_sub_add_right_eq_sub, hI, site, site, site, ← expect_sub_distrib]
        refine expect_congr rfl fun c _ => ?_
        rw [← hfac, ← hfac, pin_update hu, pin_update hu]; ring
      rw [this]
      exact arr_site H.s_nonneg H.s_le _ B
    have d0 : wt₀ (arr 8 ∅ fun x => h τ₁ x - h τ₀ x) ≤ 4 * Yu := by
      refine (wt₀_mono hsite).trans ?_
      rw [wt₀_mul]
      linarith [hall.d0, mul_le_mul_of_nonneg_right he2 hY0]
    have d1 : wt₁ (arr 8 ∅ fun x => h τ₁ x - h τ₀ x) i ≤ 4 * (Q / 8 + Ai * Yu) := by
      refine (wt₁_mono hsite i).trans ?_
      rw [wt₁_mul]
      linarith [hall.d1 i, mul_le_mul_of_nonneg_right he2 (add_nonneg (div_nonneg hQ0
        (show (0 : ℝ) ≤ 8 by norm_num)) hAY)]
    refine (wt₁_arr_log_sub (hw0 _) (hw0 _) (hw1 _) (hw1 _) d0 d1).trans ?_
    linarith

end Outerplanar.Wecc.Dichotomy
