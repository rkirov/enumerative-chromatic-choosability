/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Removing one vertex at seven colours: the scalar inequalities

* `nonneg_of_concave_deriv`: a function on `(0, R]` with a concave derivative is nonnegative if it
  passes tests at two nearby points and at `R`;
* `Cert`: the data of one such test for a combination of logarithms. `Cert.Ok` is a statement about
  rational numbers and is decided by the kernel;
* `Row`: the four sets of constants of the proof, with the inequalities they satisfy (`Row.Good`,
  `zero_present` and the following ones).

See `Outerplanar/Wecc/VertexRemovalSeven.md`, §§3–5. The inequalities and the interval argument are
by Codex, the rational logarithm bounds by Claude.
-/

namespace Outerplanar.Wecc.VertexRemoval.Seven

open Set

/-- Reduce nonnegativity on `(0,R]` to tests at `r`, `s` and `R`. The derivative may turn
negative again to the right of `s`. -/
theorem nonneg_of_concave_deriv {J g : ℝ → ℝ} {r s R : ℝ}
    (hJ : ∀ x ∈ Ioc 0 R, HasDerivAt J (g x) x)
    (hg : ConcaveOn ℝ (Ioc 0 R) g)
    (hr : 0 < r) (hrs : r < s) (hs : s ≤ R)
    (hgr : g r ≤ 0) (hgs : 0 ≤ g s)
    (hleft : 0 ≤ J r + g r * (s - r)) (hright : 0 ≤ J R)
    {x : ℝ} (hx : x ∈ Ioc 0 R) : 0 ≤ J x := by
  have rmem : r ∈ Ioc 0 R := ⟨hr, hrs.le.trans hs⟩
  have smem : s ∈ Ioc 0 R := ⟨hr.trans hrs, hs⟩
  have mvt : ∀ {a b : ℝ}, 0 < a → a < b → b ≤ R →
      ∃ c ∈ Ioo a b, g c * (b - a) = J b - J a := by
    intro a b ha hab hb
    have h : ∀ y ∈ Icc a b, HasDerivAt J (g y) y :=
      fun y hy => hJ y ⟨ha.trans_le hy.1, hy.2.trans hb⟩
    obtain ⟨c, hc, eq⟩ := exists_hasDerivAt_eq_slope J g hab
      (fun y hy => (h y hy).continuousAt.continuousWithinAt)
      (fun y hy => h y (Ioo_subset_Icc_self hy))
    exact ⟨c, hc, (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp eq⟩
  have hmid : ∀ y ∈ Icc r s, 0 ≤ J y := by
    intro y hy
    rcases hy.1.eq_or_lt with h | h
    · rw [← h]
      linarith [mul_nonpos_of_nonpos_of_nonneg hgr (sub_nonneg.mpr hrs.le)]
    obtain ⟨c, hc, eq⟩ := mvt hr h (hy.2.trans hs)
    have hgc : g r ≤ g c := by
      by_cases hcs : g c ≤ g s
      · exact hg.left_le_of_le_right'' rmem smem hc.1.le (hc.2.trans_le hy.2) hcs
      · exact hgr.trans (hgs.trans (le_of_not_ge hcs))
    linarith [mul_le_mul_of_nonneg_right hgc (sub_nonneg.mpr h.le),
      mul_le_mul_of_nonpos_left (sub_le_sub_right hy.2 r) hgr]
  rcases lt_or_ge x r with h | h
  · obtain ⟨c, hc, eq⟩ := mvt hx.1 h rmem.2
    have hgc := hg.left_le_of_le_right'' ⟨hx.1.trans hc.1, hc.2.le.trans rmem.2⟩
      smem hc.2.le hrs (hgr.trans hgs)
    linarith [hmid r ⟨le_rfl, hrs.le⟩,
      mul_nonpos_of_nonpos_of_nonneg (hgc.trans hgr) (sub_nonneg.mpr h.le)]
  rcases le_or_gt x s with hxs | hsx
  · exact hmid x ⟨h, hxs⟩
  rcases hx.2.eq_or_lt with hxr | hxr
  · exact hxr.symm ▸ hright
  obtain ⟨c, hc, eqc⟩ := mvt smem.1 hsx hx.2
  rcases le_or_gt 0 (g c) with hgc | hgc
  · linarith [hmid s ⟨hrs.le, le_rfl⟩,
      mul_nonneg hgc (sub_nonneg.mpr hsx.le)]
  obtain ⟨d, hd, eqd⟩ := mvt hx.1 hxr le_rfl
  have hgd := hg.right_le_of_le_left'' smem ⟨hx.1.trans hd.1, hd.2.le⟩
    hc.1 (hc.2.trans hd.1).le (hgc.le.trans hgs)
  linarith [mul_nonpos_of_nonpos_of_nonneg (hgd.trans hgc.le) (sub_nonneg.mpr hxr.le)]

theorem convex_ratio {R c : ℝ} {f : ℝ → ℝ} (hc : 0 ≤ c)
    (hp : ∀ x ∈ Ioc 0 R, 0 < f x)
    (haff : ∀ x y a b : ℝ, a + b = 1 → f (a * x + b * y) = a * f x + b * f y) :
    ConvexOn ℝ (Ioc 0 R) (fun x => c / f x) := by
  refine ⟨convex_Ioc 0 R, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := hp _ (convex_Ioc (𝕜 := ℝ) 0 R hx hy ha hb hab)
  simp only [smul_eq_mul, haff x y a b hab] at h ⊢
  have hx' := hp x hx
  have hy' := hp y hy
  field_simp
  have hsq : 0 ≤ a * b * c * (f x - f y) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg ha hb) hc) (sq_nonneg _)
  linear_combination hsq - (a + b + 1) * c * f x * f y * hab

open Real

/-! ### Rational bounds for logarithms -/

/-- The power used in the logarithm bounds. -/
def pw : ℕ := 1024

/-- A lower bound for `log (p / q)`. -/
def loN (p q : ℕ) : ℚ :=
  let n := Nat.log2 (q ^ pw / p ^ pw)
  (1 - ((q ^ pw * 10 ^ 9 / (p ^ pw * 2 ^ n) + 1 : ℕ) : ℚ) / 10 ^ 9 - n * 0.6931471808) / pw

/-- An upper bound for `log (p / q)`. -/
def hiN (p q : ℕ) : ℚ :=
  let n := Nat.log2 (q ^ pw / p ^ pw)
  (((p ^ pw * 2 ^ n * 10 ^ 9 / q ^ pw + 1 : ℕ) : ℚ) / 10 ^ 9 - 1 - n * 0.6931471803) / pw

theorem loN_le {p q : ℕ} (hp : 0 < p) (hq : 0 < q) : (loN p q : ℝ) ≤ log (p / q) := by
  unfold loN
  generalize Nat.log2 (q ^ pw / p ^ pw) = n
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hw : (0 : ℝ) < pw := by norm_num [pw]
  have h1 : ((q : ℝ) ^ pw) / (p ^ pw * 2 ^ n)
      ≤ ((q ^ pw * 10 ^ 9 / (p ^ pw * 2 ^ n) + 1 : ℕ) : ℝ) / 10 ^ 9 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (Nat.lt_div_mul_add (a := q ^ pw * 10 ^ 9) (b := p ^ pw * 2 ^ n)
      (by positivity)).le.trans (by rw [Nat.succ_mul])
  have h2 := one_sub_inv_le_log_of_pos (x := ((p : ℝ) / q) ^ pw * 2 ^ n) (by positivity)
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, div_pow,
    show ((p : ℝ) ^ pw / q ^ pw * 2 ^ n)⁻¹ = (q : ℝ) ^ pw / (p ^ pw * 2 ^ n) by field_simp] at h2
  have h3 := mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) n)
  push_cast at h1 ⊢
  rw [div_le_iff₀ hw]
  linarith

theorem le_hiN {p q : ℕ} (hp : 0 < p) (hq : 0 < q) : log (p / q) ≤ (hiN p q : ℝ) := by
  unfold hiN
  generalize Nat.log2 (q ^ pw / p ^ pw) = n
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hw : (0 : ℝ) < pw := by norm_num [pw]
  have h1 : ((p : ℝ) ^ pw * 2 ^ n) / q ^ pw
      ≤ ((p ^ pw * 2 ^ n * 10 ^ 9 / q ^ pw + 1 : ℕ) : ℝ) / 10 ^ 9 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (Nat.lt_div_mul_add (a := p ^ pw * 2 ^ n * 10 ^ 9) (b := q ^ pw)
      (by positivity)).le.trans (by rw [Nat.succ_mul])
  have h2 := log_le_sub_one_of_pos (x := ((p : ℝ) / q) ^ pw * 2 ^ n) (by positivity)
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, div_pow,
    show ((p : ℝ) ^ pw / q ^ pw * 2 ^ n) = (p : ℝ) ^ pw * 2 ^ n / q ^ pw by field_simp] at h2
  have h3 := mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) n)
  push_cast at h1 ⊢
  rw [le_div_iff₀ hw]
  linarith

/-- Bounds for the logarithm of a rational number. -/
def lo (x : ℚ) : ℚ := loN x.num.toNat x.den
def hi (x : ℚ) : ℚ := hiN x.num.toNat x.den

theorem cast_eq {x : ℚ} (hx : 0 < x) : (x : ℝ) = (x.num.toNat : ℝ) / x.den := by
  have h1 : ((x.num.toNat : ℤ) : ℚ) = x.num := by
    rw [Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx.le)]
  have h2 : x = (x.num.toNat : ℚ) / x.den := by
    rw [← Int.cast_natCast, h1]; exact (Rat.num_div_den x).symm
  have h3 := congrArg (Rat.cast (K := ℝ)) h2
  push_cast at h3
  exact h3

theorem num_pos' {x : ℚ} (hx : 0 < x) : 0 < x.num.toNat := by
  have := Rat.num_pos.mpr hx; omega

theorem lo_le {x : ℚ} (hx : 0 < x) : (lo x : ℝ) ≤ log x := by
  rw [cast_eq hx]; exact loN_le (num_pos' hx) x.den_pos

theorem le_hi {x : ℚ} (hx : 0 < x) : log x ≤ (hi x : ℝ) := by
  rw [cast_eq hx]; exact le_hiN (num_pos' hx) x.den_pos

/-! ### Certificates -/

/-- The data of one inequality on `(0, R]`; `r` is a test point near the minimum. -/
structure Cert where
  (A q h o w e u v r R : ℚ)

/-- The function that is claimed to be nonnegative. -/
noncomputable def Cert.J (c : Cert) (x : ℝ) : ℝ :=
  c.A * (x - 1 / 7) - log (4 * x) + c.q * log (1 - 3 * x) + c.h * log (1 - 2 * x) + c.o
    + c.w * log 0.95 + c.e * log ((c.u - c.v * x) / x)

/-- Its derivative. -/
def Cert.slope (c : Cert) (x : ℚ) : ℚ :=
  c.A - (1 + c.e) / x - 3 * c.q / (1 - 3 * x) - 2 * c.h / (1 - 2 * x) - c.e * c.v / (c.u - c.v * x)

/-- A rational lower bound for its values. -/
def Cert.low (c : Cert) (x : ℚ) : ℚ :=
  c.A * (x - 1 / 7) - hi (4 * x) + c.q * lo (1 - 3 * x) + c.h * lo (1 - 2 * x) + c.o
    + c.w * lo 0.95 + c.e * lo ((c.u - c.v * x) / x)

/-- The conditions apart from the test at `r`. -/
def Cert.Pre (c : Cert) : Prop :=
  0 ≤ c.q ∧ 0 ≤ c.h ∧ 0 ≤ c.w ∧ 0 ≤ c.e ∧ 0 ≤ c.v ∧ 3 * c.R < 1 ∧ c.v * c.R < c.u ∧ 0 < c.r ∧
    c.r + 1 / 1000 ≤ c.R ∧ c.slope c.r ≤ 0 ∧ 0 ≤ c.slope (c.r + 1 / 1000) ∧ 0 ≤ c.low c.R

instance (c : Cert) : Decidable c.Pre := by unfold Cert.Pre; infer_instance

def Cert.Ok (c : Cert) : Prop := c.Pre ∧ 0 ≤ c.low c.r + c.slope c.r / 1000

instance (c : Cert) : Decidable c.Ok := by unfold Cert.Ok; infer_instance

theorem Cert.low_le (c : Cert) (h : c.Pre) {x : ℚ} (hx : 0 < x) (hxR : x ≤ c.R) :
    (c.low x : ℝ) ≤ c.J x := by
  obtain ⟨hq, hh, hw, he, hv, hR, hu, -⟩ := h
  have p1 := le_hi (show 0 < 4 * x by positivity)
  have p2 := lo_le (show 0 < 1 - 3 * x by linarith)
  have p3 := lo_le (show 0 < 1 - 2 * x by linarith)
  have p4 := lo_le (show (0 : ℚ) < 0.95 by norm_num)
  have p5 := lo_le (show 0 < (c.u - c.v * x) / x from
    div_pos (by linarith [mul_le_mul_of_nonneg_left hxR hv]) hx)
  have hq' : (0 : ℝ) ≤ c.q := by exact_mod_cast hq
  have hh' : (0 : ℝ) ≤ c.h := by exact_mod_cast hh
  have hw' : (0 : ℝ) ≤ c.w := by exact_mod_cast hw
  have he' : (0 : ℝ) ≤ c.e := by exact_mod_cast he
  have a2 := mul_le_mul_of_nonneg_left p2 hq'
  have a3 := mul_le_mul_of_nonneg_left p3 hh'
  have a4 := mul_le_mul_of_nonneg_left p4 hw'
  have a5 := mul_le_mul_of_nonneg_left p5 he'
  unfold Cert.low Cert.J
  push_cast at p1 a2 a3 a4 a5 ⊢
  norm_num at p1 a2 a3 a4 a5 ⊢
  linarith

/-- The inequality from its tests; the value at `r` is a hypothesis here. -/
theorem Cert.nonneg_of (c : Cert) (h : c.Pre) (hr : 0 ≤ c.J c.r + c.slope c.r / 1000) {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) c.R) : 0 ≤ c.J x := by
  have hlow : (0 : ℝ) ≤ c.J c.R := by
    refine le_trans ?_ (c.low_le h ?_ le_rfl)
    · exact_mod_cast h.2.2.2.2.2.2.2.2.2.2.2
    · have := h.2.2.2.2.2.2.2.1; have := h.2.2.2.2.2.2.2.2.1; linarith
  obtain ⟨hq, hh, hw, he, hv, hR, hu, hr0, hrR, hs1, hs2, -⟩ := h
  have hq' : (0 : ℝ) ≤ c.q := by exact_mod_cast hq
  have hh' : (0 : ℝ) ≤ c.h := by exact_mod_cast hh
  have he' : (0 : ℝ) ≤ c.e := by exact_mod_cast he
  have hv' : (0 : ℝ) ≤ c.v := by exact_mod_cast hv
  have hR' : 3 * (c.R : ℝ) < 1 := by exact_mod_cast hR
  have hu' : (c.v : ℝ) * c.R < c.u := by exact_mod_cast hu
  have hrR' : (c.r : ℝ) + 1 / 1000 ≤ c.R := by
    have : ((c.r + 1 / 1000 : ℚ) : ℝ) ≤ c.R := by exact_mod_cast hrR
    push_cast at this
    exact this
  set g : ℝ → ℝ := fun x => c.A - (1 + c.e) / x - 3 * c.q / (1 - 3 * x) - 2 * c.h / (1 - 2 * x)
    - c.e * c.v / (c.u - c.v * x) with hg
  have eg : ∀ y : ℚ, ((c.slope y : ℚ) : ℝ) = g y := fun y => by
    rw [hg]; unfold Cert.slope; push_cast; ring
  have p3 : ∀ y ∈ Ioc (0 : ℝ) c.R, 0 < 1 - 3 * y := fun y hy => by linarith [hy.2]
  have p2 : ∀ y ∈ Ioc (0 : ℝ) c.R, 0 < 1 - 2 * y := fun y hy => by linarith [hy.2, hy.1]
  have pu : ∀ y ∈ Ioc (0 : ℝ) c.R, 0 < c.u - c.v * y := fun y hy => by
    linarith [mul_le_mul_of_nonneg_left hy.2 hv']
  refine nonneg_of_concave_deriv (J := c.J) (g := g) (r := c.r) (s := c.r + 1 / 1000) (R := c.R)
    ?_ ?_ (by exact_mod_cast hr0) (by linarith) hrR'
    (by rw [← eg]; exact_mod_cast hs1) ?_ ?_ hlow hx
  · intro y hy
    have hy0 := hy.1
    have dy := hasDerivAt_id' y
    have d0 := (dy.sub_const (1 / 7)).const_mul (c.A : ℝ)
    have d1 := (dy.const_mul 4).log (by positivity : (4 : ℝ) * y ≠ 0)
    have d3 := (((dy.const_mul 3).const_sub 1).log (p3 y hy).ne').const_mul (c.q : ℝ)
    have d2 := (((dy.const_mul 2).const_sub 1).log (p2 y hy).ne').const_mul (c.h : ℝ)
    have du := ((((dy.const_mul (c.v : ℝ)).const_sub (c.u : ℝ)).div dy hy0.ne').log
      (div_pos (pu y hy) hy0).ne').const_mul (c.e : ℝ)
    convert (((((d0.sub d1).add d3).add d2).add_const (c.o : ℝ)).add_const
      (c.w * log 0.95 : ℝ)).add du using 1
    · rfl
    have hu := (pu y hy).ne'
    have e1 : 4 * 1 / (4 * y) = 1 / y := by field_simp
    have e2 : (c.e : ℝ) * ((-(c.v * 1) * y - (c.u - c.v * y) * 1) / y ^ 2 / ((c.u - c.v * y) / y))
        = -(c.e / y) - c.e * c.v / (c.u - c.v * y) := by
      generalize hw : (c.u : ℝ) - c.v * y = W at hu ⊢
      have : (c.v : ℝ) * y = c.u - W := by linarith
      field_simp
      ring
    simp only [hg, Pi.div_apply]
    rw [e1, e2]
    ring
  · have h₁ := convex_ratio (f := fun x => x) (show (0 : ℝ) ≤ 1 + c.e by positivity) (R := c.R)
      (fun _ h => h.1) (fun _ _ _ _ _ => rfl)
    have h₃ := convex_ratio (show (0 : ℝ) ≤ 3 * c.q by positivity) p3
      (fun x y u v huv => by linear_combination -huv)
    have h₂ := convex_ratio (show (0 : ℝ) ≤ 2 * c.h by positivity) p2
      (fun x y u v huv => by linear_combination -huv)
    have h₄ := convex_ratio (show (0 : ℝ) ≤ c.e * c.v by positivity) pu
      (fun x y u v huv => by linear_combination -(c.u : ℝ) * huv)
    exact ((((concaveOn_const (c.A : ℝ) (convex_Ioc 0 (c.R : ℝ))).sub h₁).sub h₃).sub h₂).sub h₄
  · have := eg (c.r + 1 / 1000)
    push_cast at this
    rw [← this]; exact_mod_cast hs2
  · rw [← eg]; linarith

theorem Cert.nonneg (c : Cert) (h : c.Ok) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) c.R) : 0 ≤ c.J x := by
  refine c.nonneg_of h.1 ?_ hx
  have h1 := c.low_le h.1 h.1.2.2.2.2.2.2.2.1
    (by have := h.1.2.2.2.2.2.2.2.2.1; linarith : c.r ≤ c.R)
  have h2 : (0 : ℝ) ≤ c.low c.r + c.slope c.r / 1000 := by exact_mod_cast h.2
  linarith

/-! ### The inequalities of the proof -/

/-- The gain at a missing colour, per neighbour. -/
noncomputable def ell (x : ℝ) : ℝ := -(log (1 - 3 * x) / 3)

/-- The gain at a colour, for the slope `49 / 4 + b`. -/
noncomputable def F (b x : ℝ) : ℝ := log (1 - 3 * x) - log (4 * x) + (49 / 4 + b) * (x - 1 / 7)

/-- The loss of a pair at a missing colour. -/
noncomputable def M (a x : ℝ) : ℝ :=
  max 0 (max (-log (0.04873 * 2 * a / x)) (-log (0.04873 * 2.5 * (a - x) / x)))

/-- What a pair costs at a missing colour. -/
noncomputable def Q (t a x : ℝ) : ℝ := -log 0.95 + t / 20 * M a x

/-- The slack kept in the AM–GM step when the lists of two adjacent neighbours agree with that of
`z`. -/
noncomputable def Lx (x : ℝ) : ℝ := log (1 - 2 * x) - 2 / 3 * log (1 - 3 * x)

theorem M_nonneg (a x : ℝ) : 0 ≤ M a x := le_max_left _ _

theorem ell_nonneg {x : ℝ} (hx : 0 ≤ x) (hx' : 3 * x < 1) : 0 ≤ ell x := by
  have := log_nonpos (show 0 ≤ 1 - 3 * x by linarith) (by linarith)
  unfold ell; linarith

theorem Q_nonneg {t : ℝ} (ht : 0 ≤ t) (a x : ℝ) : 0 ≤ Q t a x := by
  have := log_nonpos (show (0 : ℝ) ≤ 0.95 by norm_num) (by norm_num)
  have := mul_nonneg (div_nonneg ht (by norm_num : (0 : ℝ) ≤ 20)) (M_nonneg a x)
  unfold Q; linarith

/-- The constants for one range of the number of omissions at two adjacent neighbours: the bound `R`
for the weights, the tangent parameter `t`, the correction `b` of the slope and the loss `d`. -/
structure Row where
  (R t b d : ℚ)

/-- The certificate for a branch of `M`. -/
def Row.cert (ρ : Row) (q h o : ℚ) (j : Fin 3) (r : ℚ) : Cert :=
  match j with
  | 0 => ⟨49 / 4 + ρ.b, q, h, o + ρ.d, 2, 0, 1, 0, r, ρ.R⟩
  | 1 => ⟨49 / 4 + ρ.b, q, h, o + ρ.d, 2, ρ.t / 10, 0.04873 * 2 * (1 - 2 * ρ.R), 0, r, ρ.R⟩
  | 2 => ⟨49 / 4 + ρ.b, q, h, o + ρ.d, 2, ρ.t / 10, 0.04873 * 2.5 * (1 - 2 * ρ.R), 0.04873 * 2.5, r,
      ρ.R⟩

/-- The three branches together. -/
theorem Row.nonneg (ρ : Row) {q h o : ℚ} {r : Fin 3 → ℚ} (H : ∀ j, (ρ.cert q h o j (r j)).Ok)
    {x : ℝ} (hx : 0 < x) (hxR : x ≤ ρ.R) :
    0 ≤ (49 / 4 + (ρ.b : ℝ)) * (x - 1 / 7) - log (4 * x) + q * log (1 - 3 * x) + h * log (1 - 2 * x)
      + o + ρ.d + 2 * log 0.95 - ρ.t / 10 * M (1 - 2 * ρ.R) x := by
  have h0 := (ρ.cert q h o 0 (r 0)).nonneg (H 0) ⟨hx, hxR⟩
  have h1 := (ρ.cert q h o 1 (r 1)).nonneg (H 1) ⟨hx, hxR⟩
  have h2 := (ρ.cert q h o 2 (r 2)).nonneg (H 2) ⟨hx, hxR⟩
  unfold Cert.J at h0 h1 h2
  simp only [Row.cert] at h0 h1 h2
  push_cast at h0 h1 h2
  have e1 : (0.04873 * 2 * (1 - 2 * (ρ.R : ℝ)) - 0 * x) / x = 0.04873 * 2 * (1 - 2 * ρ.R) / x := by
    ring
  have e2 : (0.04873 * 2.5 * (1 - 2 * (ρ.R : ℝ)) - 0.04873 * 2.5 * x) / x
      = 0.04873 * 2.5 * (1 - 2 * ρ.R - x) / x := by ring
  rw [e1] at h1
  rw [e2] at h2
  unfold M
  rcases max_choice (0 : ℝ) (max (-log (0.04873 * 2 * (1 - 2 * (ρ.R : ℝ)) / x))
    (-log (0.04873 * 2.5 * (1 - 2 * ρ.R - x) / x))) with h | h <;> rw [h]
  · linarith
  rcases max_choice (-log (0.04873 * 2 * (1 - 2 * (ρ.R : ℝ)) / x))
    (-log (0.04873 * 2.5 * (1 - 2 * ρ.R - x) / x)) with h | h <;> rw [h] <;> linarith

/-- The inequalities if at least one colour is omitted at the two adjacent neighbours. -/
structure Row.Good (ρ : Row) (e : ℕ) : Prop where
  R_pos : 0 < ρ.R
  R_lt : 3 * (ρ.R : ℝ) < 1
  t_pos : 0 < (ρ.t : ℝ)
  budget : 0.7 * (1 - ρ.t + ρ.t * log ρ.t) ≤ 0.06 * (e : ℝ) - 7 * ρ.d
  present : ∀ x : ℝ, 0 < x → x ≤ ρ.R → -(ρ.d : ℝ) ≤ F ρ.b x
  one : ∀ x : ℝ, 0 < x → x ≤ ρ.R → -(ρ.d : ℝ) ≤ F ρ.b x + ell x - 2 * Q ρ.t (1 - 2 * ρ.R) x
  two : ∀ x : ℝ, 0 < x → x ≤ ρ.R →
    0.12 - (ρ.d : ℝ) ≤ F ρ.b x + 2 * ell x - 2 * Q ρ.t (1 - 2 * ρ.R) x

theorem Row.good (ρ : Row) {e : ℕ} (ht : ρ.t = 0.65) (hR : 0 < ρ.R ∧ 3 * ρ.R < 1)
    (hb : 0.0494 ≤ 0.06 * (e : ℚ) - 7 * ρ.d) (r₀ : ℚ) (r r' : Fin 3 → ℚ)
    (h₀ : (⟨49 / 4 + ρ.b, 1, 0, ρ.d, 0, 0, 1, 0, r₀, ρ.R⟩ : Cert).Ok)
    (h₁ : ∀ j, (ρ.cert (2 / 3) 0 0 j (r j)).Ok) (h₂ : ∀ j, (ρ.cert (1 / 3) 0 (-0.12) j (r' j)).Ok) :
    ρ.Good e where
  R_pos := hR.1
  R_lt := by exact_mod_cast hR.2
  t_pos := by rw [ht]; norm_num
  budget := by
    have h1 := le_hi (x := 0.65) (by norm_num)
    have h2 : (hi 0.65 : ℝ) ≤ ((-0.43 : ℚ) : ℝ) :=
      Rat.cast_le.mpr (by decide +kernel : hi 0.65 ≤ -0.43)
    have h3 := (Rat.cast_le (K := ℝ)).mpr hb
    rw [ht]
    push_cast at h1 h2 h3 ⊢
    linarith
  present := fun x hx hxR => by
    have := Cert.nonneg _ h₀ ⟨hx, hxR⟩
    unfold Cert.J at this
    push_cast at this
    unfold F
    linarith
  one := fun x hx hxR => by
    have := ρ.nonneg h₁ hx hxR
    push_cast at this
    unfold F ell Q
    linarith
  two := fun x hx hxR => by
    have := ρ.nonneg h₂ hx hxR
    push_cast at this
    unfold F ell Q
    linarith

/-- One omission. -/
def row₁ : Row := ⟨0.219, 0.65, 0.065, 0.001⟩
/-- Two or three omissions. -/
def row₂ : Row := ⟨0.234, 0.65, 0.22, 0.0095⟩
/-- At least four omissions. -/
def row₄ : Row := ⟨0.2501, 0.65, 0.5, 0.025⟩

theorem row₁_good : row₁.Good 1 :=
  row₁.good rfl (by decide +kernel) (by decide +kernel) 0.140 ![0.106, 0.114, 0.117]
    ![0.091, 0.097, 0.099] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row₂_good {e : ℕ} (he : 2 ≤ e) : row₂.Good e :=
  row₂.good rfl (by decide +kernel)
    (by have : (2 : ℚ) ≤ e := by exact_mod_cast he
        norm_num [row₂]; linarith) 0.134 ![0.104, 0.112, 0.115]
    ![0.090, 0.096, 0.097] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row₄_good {e : ℕ} (he : 4 ≤ e) : row₄.Good e :=
  row₄.good rfl (by decide +kernel)
    (by have : (4 : ℚ) ≤ e := by exact_mod_cast he
        norm_num [row₄]; linarith) 0.126 ![0.101, 0.108, 0.111]
    ![0.087, 0.093, 0.095] (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- No omission. -/
def row₀ : Row := ⟨0.201, 1, 0, 0⟩

/-- Here the minimum `0` is attained at `1 / 7`. -/
theorem zero_present {x : ℝ} (hx : 0 < x) (hxR : x ≤ 0.201) : 0 ≤ F 0 x := by
  have := (⟨49 / 4, 1, 0, 0, 0, 0, 1, 0, 1 / 7, 0.201⟩ : Cert).nonneg_of (by decide +kernel)
    (by
      have : Cert.slope ⟨49 / 4, 1, 0, 0, 0, 0, 1, 0, 1 / 7, 0.201⟩ (1 / 7) = 0 := by decide +kernel
      simp only [this]
      unfold Cert.J
      norm_num) (x := x) ⟨hx, by push_cast; exact hxR⟩
  unfold Cert.J at this
  push_cast at this
  unfold F
  linarith

theorem zero_slack {x : ℝ} (hx : 0 < x) (hxR : x ≤ 0.201) : 0.022 ≤ F 0 x + Lx x := by
  have := (⟨49 / 4, 1 / 3, 1, -0.022, 0, 0, 1, 0, 0.125, 0.201⟩ : Cert).nonneg (by decide +kernel)
    (x := x) ⟨hx, by push_cast; exact hxR⟩
  unfold Cert.J at this
  push_cast at this
  unfold F Lx
  linarith

theorem zero_missing {x : ℝ} (hx : 0 < x) (hxR : x ≤ 0.201) :
    0 ≤ F 0 x + ell x - 2 * Q 1 0.598 x + 0.022 := by
  have := row₀.nonneg (q := 2 / 3) (h := 0) (o := 0.022) (r := ![0.107, 0.120, 0.124])
    (by decide +kernel) hx (by norm_num [row₀]; linarith)
  norm_num [row₀] at this
  unfold F ell Q
  norm_num at this ⊢
  linarith

theorem zero_missing_slack {x : ℝ} (hx : 0 < x) (hxR : x ≤ 0.201) :
    0 ≤ F 0 x + ell x - 2 * Q 1 0.598 x + Lx x := by
  have := row₀.nonneg (q := 0) (h := 1) (o := 0) (r := ![0.102, 0.113, 0.116])
    (by decide +kernel) hx (by norm_num [row₀]; linarith)
  norm_num [row₀] at this
  unfold F ell Q Lx
  norm_num at this ⊢
  linarith

end Outerplanar.Wecc.VertexRemoval.Seven
