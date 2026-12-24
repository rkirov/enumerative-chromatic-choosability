/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Proj

/-!
# The density of one vertex in a balanced law

`density_bounds`: suppose the law with density `s (x v) * exp (h x) * ∏ j ∈ N, M j (x v) (x j) * r x`
has uniform marginals at `v` and at its neighbours `N`. Here `s` has average one, `r` does not
depend on `x v`, `|h| ≤ b` and the matrices are admissible. Then `s` is close to one everywhere, with
an error depending only on `b` and `|N| / k`.

There is no circularity, although the marginals of the law without `v` are not known in advance:
the upper bound for the factors gives a lower bound for `s`; this bounds the weight of every
configuration from below, hence the marginals of `r` at the neighbours from above; and this gives
the upper bound for `s`.

## Provenance

Replaces the constrained minimisation in §7 of `Outerplanar/Wecc/TopologicalDichotomy.md`, whose
estimate (8) it adapts. Argument and formalization by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k]

theorem one_sub_sum_le_prod {ι : Type} (s : Finset ι) (p : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) :
    1 - ∑ i ∈ s, |p i - 1| ≤ ∏ i ∈ s, p i := by
  classical
  suffices H : 1 - ∑ i ∈ s, |p i - 1| ≤ ∏ i ∈ s, p i ∧ 0 ≤ ∏ i ∈ s, p i from H.1
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hp i (mem_insert_of_mem hi)
    have h3 := hp a (mem_insert_self _ _)
    rw [sum_insert ha, prod_insert ha]
    refine ⟨?_, mul_nonneg h3 h2⟩
    set A := ∏ i ∈ s, p i
    set B := ∑ i ∈ s, |p i - 1|
    have hB : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
    rcases le_total 1 (p a) with h | h
    · nlinarith [abs_nonneg (p a - 1)]
    · rw [abs_of_nonpos (by linarith)]
      rcases le_total A 1 with h' | h' <;> nlinarith

/-- Averaging one coordinate first. -/
theorem expect_update (v : V) (f : (V → Fin k) → ℝ) :
    𝔼 x, f x = 𝔼 x, 𝔼 i, f (Function.update x v i) := by
  rw [← expect_condE (univ.erase v) f]
  exact expect_congr rfl fun x _ => condE_erase v f x

/-- The factors at `v`. -/
noncomputable def ker (h : (V → Fin k) → ℝ) (M : V → Fin k → Fin k → ℝ) (N : Finset V)
    (v : V) (i : Fin k) (x : V → Fin k) : ℝ :=
  Real.exp (h (Function.update x v i)) * ∏ j ∈ N, M j i (x j)

variable {h r : (V → Fin k) → ℝ} {M : V → Fin k → Fin k → ℝ} {N : Finset V} {v : V}
  {s : Fin k → ℝ} {b Z : ℝ} {q : ℕ}

theorem ker_le (hh : ∀ x, |h x| ≤ b) (hM : ∀ j ∈ N, Adm k (M j)) (hN : N.card ≤ q) (i : Fin k)
    (x : V → Fin k) : ker h M N v i x ≤ Real.exp (b + 4 * q / k) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  rw [Real.exp_add]
  refine mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans (hh _))) ?_
    (prod_nonneg fun j hj => (hM j hj).nonneg _ _) (Real.exp_pos _).le
  calc ∏ j ∈ N, M j i (x j) ≤ ∏ _j ∈ N, Real.exp (4 / k) :=
        prod_le_prod₀ (fun j hj => (hM j hj).nonneg _ _) fun j hj =>
          ((hM j hj).le _ _).trans (by rw [add_comm]; exact Real.add_one_le_exp _)
    _ = Real.exp (N.card * (4 / k)) := by rw [prod_const, Real.exp_nat_mul]
    _ ≤ Real.exp (4 * q / k) := by
        apply Real.exp_le_exp.mpr
        rw [mul_div_assoc']
        have : (N.card : ℝ) ≤ q := by exact_mod_cast hN
        exact div_le_div_of_nonneg_right (by linarith) hk.le

theorem le_ker (hh : ∀ x, |h x| ≤ b) (hM : ∀ j ∈ N, Adm k (M j)) (i : Fin k)
    (x : V → Fin k) :
    Real.exp (-b) * (1 - ∑ j ∈ N, |M j i (x j) - 1|) ≤ ker h M N v i x := by
  have h1 := one_sub_sum_le_prod N (fun j => M j i (x j)) fun j hj => (hM j hj).nonneg _ _
  have h2 : 0 ≤ ∏ j ∈ N, M j i (x j) := prod_nonneg fun j hj => (hM j hj).nonneg _ _
  calc _ ≤ Real.exp (-b) * ∏ j ∈ N, M j i (x j) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (neg_le_of_abs_le (hh _))) h2

theorem Adm.expect_dev_row {M : Fin k → Fin k → ℝ} (hM : Adm k M) (i : Fin k) :
    𝔼 j, |M i j - 1| ≤ 3 / k := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  exact div_le_div_of_nonneg_right (hM.row_dev i) (Nat.cast_nonneg k)

theorem Adm.expect_dev_col {M : Fin k → Fin k → ℝ} (hM : Adm k M) (j : Fin k) :
    𝔼 i, |M i j - 1| ≤ 3 / k := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  exact div_le_div_of_nonneg_right (hM.col_dev j) (Nat.cast_nonneg k)

theorem expect_ker_ge (hh : ∀ x, |h x| ≤ b) (hM : ∀ j ∈ N, Adm k (M j)) (hN : N.card ≤ q)
    (x : V → Fin k) : Real.exp (-b) * (1 - 3 * q / k) ≤ 𝔼 i, ker h M N v i x := by
  refine le_trans ?_ (expect_le_expect fun i _ => le_ker (v := v) hh hM i x)
  rw [← mul_expect, expect_sub_distrib, expect_sum_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have h1 : ∑ j ∈ N, 𝔼 i, |M j i (x j) - 1| ≤ ∑ _j ∈ N, (3 / k : ℝ) :=
    sum_le_sum fun j hj => (hM j hj).expect_dev_col _
  rw [sum_const, nsmul_eq_mul] at h1
  have h2 : (N.card : ℝ) * (3 / k) ≤ q * (3 / k) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (by positivity)
  rw [Fintype.expect_const]
  have : (3 : ℝ) * q / k = q * (3 / k) := by ring
  linarith

/-- **The density at one vertex.** -/
theorem density_bounds (hr : ∀ x, 0 < r x) (hrd : Dep (univ.erase v) r) (hs : ∀ i, 0 < s i)
    (hs1 : 𝔼 i, s i = 1) (hh : ∀ x, |h x| ≤ b) (hM : ∀ j ∈ N, Adm k (M j)) (hvN : v ∉ N)
    (hN : N.card ≤ q) (hZ : 0 < Z) (hb : b ≤ 1 / 8) (hq : 48 * (q : ℝ) ≤ k)
    (hv : ∀ φ : Fin k → ℝ, 𝔼 x, s (x v) * (Real.exp (h x) * ∏ j ∈ N, M j (x v) (x j)) * r x * φ (x v)
      = Z * 𝔼 i, φ i)
    (hn : ∀ j ∈ N, ∀ φ : Fin k → ℝ,
      𝔼 x, s (x v) * (Real.exp (h x) * ∏ j ∈ N, M j (x v) (x j)) * r x * φ (x j) = Z * 𝔼 i, φ i)
    (i : Fin k) : |Real.log (s i)| ≤ 2 * b + 16 * q / k := by
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hqk : (q : ℝ) / k ≤ 1 / 48 := by rw [div_le_iff₀ hk]; linarith
  have hqk0 : 0 ≤ (q : ℝ) / k := by positivity
  have hru : ∀ x i, r (Function.update x v i) = r x := fun x i =>
    hrd _ _ fun w hw => Function.update_of_ne (ne_of_mem_erase hw) _ _
  have hker : ∀ x i, Real.exp (h (Function.update x v i))
      * ∏ j ∈ N, M j i (Function.update x v i j) = ker h M N v i x := by
    intro x i
    rw [ker]
    congr 1
    refine prod_congr rfl fun j hj => ?_
    have hne : j ≠ v := by rintro rfl; exact hvN hj
    rw [Function.update_of_ne hne]
  have hrpos : ∀ x, 0 ≤ r x := fun x => (hr x).le
  set M₀ := 𝔼 x, r x with hM₀
  have hM₀p : 0 < M₀ := expect_pos (fun x _ => hr x) univ_nonempty
  set U := Real.exp (b + 4 * q / k) with hU
  have hUp : 0 < U := Real.exp_pos _
  set K : Fin k → ℝ := fun i => 𝔼 x, ker h M N v i x * r x with hK
  have hkn : ∀ i x, 0 ≤ ker h M N v i x := fun i x =>
    mul_nonneg (Real.exp_pos _).le (prod_nonneg fun j hj => (hM j hj).nonneg _ _)
  -- (A)
  have hA : ∀ i, s i * K i = Z := by
    intro i
    have h1 := hv (Pi.single i 1)
    rw [expect_update v] at h1
    simp only [Function.update_self, hker, hru] at h1
    have h2 : ∀ x, 𝔼 l, s l * ker h M N v l x * r x * (Pi.single i 1 : Fin k → ℝ) l
        = (s i * (ker h M N v i x * r x)) * 𝔼 l, (Pi.single i 1 : Fin k → ℝ) l := by
      intro x
      rw [mul_expect]
      refine expect_congr rfl fun l _ => ?_
      by_cases hl : l = i
      · subst hl; ring
      · rw [Pi.single_eq_of_ne hl]; ring
    simp only [h2] at h1
    rw [← expect_mul, ← mul_expect] at h1
    have h3 : (𝔼 l, (Pi.single i 1 : Fin k → ℝ) l) ≠ 0 := by
      rw [Fintype.expect_eq_sum_div_card, sum_pi_single']
      simp [NeZero.ne k]
    exact mul_right_cancel₀ h3 h1
  have hKU : ∀ i, K i ≤ U * M₀ := by
    intro i
    rw [hM₀, mul_expect]
    exact expect_le_expect fun x _ => mul_le_mul_of_nonneg_right (ker_le hh hM hN i x) (hrpos x)
  have hUM : 0 < U * M₀ := mul_pos hUp hM₀p
  have hsl : ∀ i, Z / (U * M₀) ≤ s i := by
    intro i
    rw [div_le_iff₀ hUM, ← hA i]
    exact mul_le_mul_of_nonneg_left (hKU i) (hs i).le
  have hZU : Z ≤ U * M₀ := by
    have h1 : 𝔼 _i : Fin k, Z / (U * M₀) ≤ 𝔼 i, s i := expect_le_expect fun i _ => hsl i
    rwa [Fintype.expect_const, hs1, div_le_one hUM] at h1
  -- (B)
  have hnum : U * Real.exp b ≤ 2 * (1 - 3 * q / k) := by
    rw [hU, ← Real.exp_add]
    have h1 : b + 4 * q / k + b ≤ 1 / 3 := by
      have : 4 * (q : ℝ) / k = 4 * (q / k) := by ring
      linarith
    have h2 : Real.exp (1 / 3) ≤ 3 / 2 := by
      have := Real.exp_bound' (x := 1 / 3) (by norm_num) (by norm_num) (n := 3) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢
      linarith
    have h3 : 3 * (q : ℝ) / k = 3 * (q / k) := by ring
    linarith [Real.exp_le_exp.mpr h1]
  have hB : ∀ j ∈ N, ∀ ψ : Fin k → ℝ, (∀ c, 0 ≤ ψ c) →
      𝔼 x, r x * ψ (x j) ≤ 2 * M₀ * 𝔼 c, ψ c := by
    intro j hj ψ hψ
    have hjv : j ≠ v := by rintro rfl; exact hvN hj
    have h1 := hn j hj ψ
    rw [expect_update v] at h1
    simp only [Function.update_self, hker, hru, Function.update_of_ne hjv] at h1
    set I := 𝔼 x, r x * ψ (x j) with hI
    have hI0 : 0 ≤ I := expect_nonneg fun x _ => mul_nonneg (hrpos x) (hψ _)
    have h2 : Z / (U * M₀) * (Real.exp (-b) * (1 - 3 * q / k)) * I
        ≤ 𝔼 x, 𝔼 l, s l * ker h M N v l x * r x * ψ (x j) := by
      rw [hI, mul_expect]
      refine expect_le_expect fun x _ => ?_
      have h3 : Z / (U * M₀) * (Real.exp (-b) * (1 - 3 * q / k)) ≤ 𝔼 l, s l * ker h M N v l x := by
        refine (mul_le_mul_of_nonneg_left (expect_ker_ge (v := v) hh hM hN x)
          (by positivity)).trans ?_
        rw [mul_expect]
        exact expect_le_expect fun l _ => mul_le_mul_of_nonneg_right (hsl l) (hkn l x)
      have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg (hrpos x) (hψ (x j)))
      rw [expect_mul] at h4
      refine h4.trans (le_of_eq (expect_congr rfl fun l _ => by ring))
    rw [h1] at h2
    have h5 : (1 - 3 * q / k : ℝ) * I ≤ U * M₀ * Real.exp b * 𝔼 c, ψ c := by
      have e : Z / (U * M₀) * (Real.exp (-b) * (1 - 3 * q / k)) * I
          = Z * ((1 - 3 * q / k) * I / (U * M₀ * Real.exp b)) := by
        rw [Real.exp_neg]
        have := (Real.exp_pos b).ne'
        field_simp
      rw [e] at h2
      have h6 := le_of_mul_le_mul_left h2 hZ
      rw [div_le_iff₀ (mul_pos hUM (Real.exp_pos b))] at h6
      linarith
    have hψ0 : 0 ≤ 𝔼 c, ψ c := expect_nonneg fun c _ => hψ c
    have h7 : U * M₀ * Real.exp b * 𝔼 c, ψ c ≤ 2 * (1 - 3 * q / k) * (M₀ * 𝔼 c, ψ c) := by
      have := mul_le_mul_of_nonneg_right hnum (mul_nonneg hM₀p.le hψ0)
      linarith
    have h8 : (0 : ℝ) < 1 - 3 * q / k := by
      have : 3 * (q : ℝ) / k = 3 * (q / k) := by ring
      linarith
    have h9 : (1 - 3 * q / k : ℝ) * I ≤ (1 - 3 * q / k) * (2 * M₀ * 𝔼 c, ψ c) := by linarith
    exact le_of_mul_le_mul_left h9 h8
  -- (C)
  set Lo := Real.exp (-(b + 12 * q / k)) with hLo
  have hLop : 0 < Lo := Real.exp_pos _
  have hC : ∀ i, Lo * M₀ ≤ K i := by
    intro i
    have h1 : Real.exp (-b) * (M₀ - ∑ j ∈ N, 𝔼 x, r x * |M j i (x j) - 1|) ≤ K i := by
      rw [hM₀, ← expect_sum_comm, ← expect_sub_distrib, mul_expect]
      refine expect_le_expect fun x _ => ?_
      have := mul_le_mul_of_nonneg_right (le_ker (v := v) hh hM i x) (hrpos x)
      refine le_trans (le_of_eq ?_) this
      rw [← mul_sum]; ring
    have h2 : ∑ j ∈ N, 𝔼 x, r x * |M j i (x j) - 1| ≤ 6 * (q / k) * M₀ := by
      have h3 : ∑ j ∈ N, 𝔼 x, r x * |M j i (x j) - 1| ≤ ∑ _j ∈ N, 2 * M₀ * (3 / k) :=
        sum_le_sum fun j hj => (hB j hj (fun c => |M j i c - 1|) fun c => abs_nonneg _).trans
          (mul_le_mul_of_nonneg_left ((hM j hj).expect_dev_row i) (by positivity))
      rw [sum_const, nsmul_eq_mul] at h3
      have h4 : (N.card : ℝ) * (2 * M₀ * (3 / k)) ≤ q * (2 * M₀ * (3 / k)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (by positivity)
      have : (q : ℝ) * (2 * M₀ * (3 / k)) = 6 * (q / k) * M₀ := by ring
      linarith
    have h5 : Real.exp (-(12 * q / k)) ≤ 1 - 6 * (q / k) := by
      have h6 := Real.abs_exp_sub_one_sub_id_le (x := -(12 * q / k)) (by
        rw [abs_neg, abs_of_nonneg (by positivity)]
        have : 12 * (q : ℝ) / k = 12 * (q / k) := by ring
        linarith)
      have h7 := (abs_le.mp h6).2
      have : 12 * (q : ℝ) / k = 12 * (q / k) := by ring
      rw [this] at h7 ⊢
      nlinarith
    refine le_trans ?_ h1
    have h8 : Lo = Real.exp (-b) * Real.exp (-(12 * q / k)) := by
      rw [hLo, ← Real.exp_add]; congr 1; ring
    rw [h8, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have := mul_le_mul_of_nonneg_right h5 hM₀p.le
    linarith
  have hLM : 0 < Lo * M₀ := mul_pos hLop hM₀p
  have hsu : ∀ i, s i ≤ Z / (Lo * M₀) := by
    intro i
    rw [le_div_iff₀ hLM, ← hA i]
    exact mul_le_mul_of_nonneg_left (hC i) (hs i).le
  have hZL : Lo * M₀ ≤ Z := by
    have h1 : 𝔼 i, s i ≤ 𝔼 _i : Fin k, Z / (Lo * M₀) := expect_le_expect fun i _ => hsu i
    rwa [Fintype.expect_const, hs1, one_le_div hLM] at h1
  have e1 : U / Lo = Real.exp (2 * b + 16 * q / k) := by
    rw [hU, hLo, ← Real.exp_sub]; congr 1; ring
  have e2 : Lo / U = Real.exp (-(2 * b + 16 * q / k)) := by
    rw [hU, hLo, ← Real.exp_sub]; congr 1; ring
  rw [abs_le]
  constructor
  · rw [Real.le_log_iff_exp_le (hs i), ← e2]
    refine le_trans ?_ (hsl i)
    rw [div_le_div_iff₀ hUp hUM]
    nlinarith
  · rw [Real.log_le_iff_le_exp (hs i), ← e1]
    refine (hsu i).trans ?_
    rw [div_le_div_iff₀ hLM hLop]
    nlinarith

end Outerplanar.Wecc.Dichotomy
