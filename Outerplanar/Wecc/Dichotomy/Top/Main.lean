/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Top.Balanced
import Outerplanar.Wecc.Dichotomy.Top.State

/-!
# The topological dichotomy

* `edgeEstimate_of_not_top`: the edge estimate for graphs without a subdivision of `K₂,ₜ`, with
  the constant `topC t`, which is of the form `t ^ O(t)`.
* `wecc_of_not_top`: such graphs are weighted `k`-ECC for every `k ≥ (336 * topC t) ^ 2`.
* `topEdgeEstimate`: the hypothesis of `Topological.lean` holds.
* `top_uniform_tfae`, `top_uniform_iff`: a class of finite graphs which contains `K₂,ₜ` whenever it
  contains a graph with a subdivision of it is `k`-ECC for all large `k`, uniformly over the class,
  if and only if it excludes the subdivisions of some `K₂,ₜ`.

The vertices other than the ends `x`, `y` of the tested edge are averaged out one at a time along the
order of `Order.lean`. For positive matrices the balanced law then has explicit marginal at `x y`.
The bounds are uniform, and matrices with zeros are treated by a limit.

## Provenance

The statement and the first proof are in `Outerplanar/Wecc/TopologicalDichotomy.md` (Codex, with
drafts by Claude). The proof formalized here follows its main lines, the mixed averages and the
inequality for the pair weights, but uses a different order, one vertex at a time, and other
arguments for the bounds of the pair weights and for the balance. Argument and formalization by
Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset Filter Topology
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k] {G : SimpleGraph V} {t q : ℕ}
  {E : Finset (V × V)} {P : V × V → Fin k → Fin k → ℝ} {a : V → Fin k → ℝ} {z : ℝ}

/-- The hypotheses on the parameters. -/
structure Large' (k t q : ℕ) (z : ℝ) : Prop where
  num : Num k q z
  small : Small z t q
  load : 8 * z * q * (t + q) ≤ 1 / 32
  qk : 48 * (q : ℝ) ≤ k

theorem adj_sum (S : Finset V) (v : V) :
    ∑ w ∈ S.erase v, adjR G v w = (nbIn G S v).card := by
  classical
  simp only [adjR, nbIn, sum_boole]

/-- The lower bound for the constants. -/
noncomputable def gam : ℕ → ℝ
  | 0 => 1
  | n + 1 => gam n * Real.exp (-(2 * n : ℝ))

theorem abs_field_le {D : ℝ} {b : V → Fin k → ℝ} (ha0 : ∀ v, ∑ i, a v i = 0) {v : V}
    (hd : ∀ i, |b v i - a v i| ≤ D) (hl : ∀ i, |Real.log (State.den b v i)| ≤ 1 / 2) (i : Fin k) :
    |a v i| ≤ 1 + 2 * D := by
  have hA := State.mean_pos b v
  have h1 : ∀ i, Real.log (State.den b v i) = b v i - Real.log (𝔼 j, Real.exp (b v j)) := fun i => by
    rw [State.den, Real.log_div (Real.exp_pos _).ne' hA.ne', Real.log_exp]
  have h2 : ∀ j, |a v i - a v j| ≤ 1 + 2 * D := by
    intro j
    have e1 := abs_le.mp (hl i)
    have e2 := abs_le.mp (hl j)
    rw [h1] at e1 e2
    have e3 := abs_le.mp (hd i)
    have e4 := abs_le.mp (hd j)
    rw [abs_le]; constructor <;> linarith
  have h3 : a v i = 𝔼 j, (a v i - a v j) := by
    rw [expect_sub_distrib, Fintype.expect_const, expect_eq_zero_of_sum (ha0 v), sub_zero]
  rw [h3]
  refine (abs_expect_le _ _).trans ((expect_le_expect fun j _ => h2 j).trans (le_of_eq ?_))
  exact Fintype.expect_const _

/-- The elimination along a cell list. -/
theorem exists_state (hG : ¬ HasTopK2t G t) (h : Large' k t q z) (hO : Orients G E)
    (hP : ∀ e ∈ E, Adm k (P e)) (hP0 : ∀ e ∈ E, ∀ i j, 0 < P e i j) (ha : Balanced E P a) :
    ∀ m : List V, m.Nodup → CellList G q m →
      (∃ b g W c, State G E P a (3 / k) (rest m) (R G z univ m) b g W c (2 * m.length)
        (gam m.length)) ∧ ∀ v ∈ m, ∀ i, |a v i| ≤ 1 + 4 * m.length
  | [], _, _ => by
    refine ⟨⟨a, fun _ _ => 0, fun _ => 0, 1, ?_⟩, by simp⟩
    have h1 : rest ([] : List V) = univ := by ext v; simp [mem_rest]
    have h2 : R G z univ ([] : List V) = adjR G := by funext i j; rfl
    rw [h1, h2, List.length_nil, Nat.cast_zero, mul_zero]
    exact State.init (by positivity)
  | v :: m, hn, hc => by
    obtain ⟨hvm, hn'⟩ := List.nodup_cons.mp hn
    obtain ⟨⟨b, g, W, c, H⟩, hB⟩ := exists_state hG h hO hP hP0 ha m hn' hc.1
    have hv : v ∈ rest m := mem_rest.mpr hvm
    obtain ⟨f1, f2⟩ := fwd_le hG h.small hn hc
    rw [rest_cons] at f1 f2
    have hq : (nbIn G (rest m) v).card ≤ q := by
      rw [adj_sum] at f2; exact_mod_cast f2
    have hβ := f1.trans h.load
    have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
    have hqk : 16 * (q : ℝ) / k ≤ 1 / 3 := by
      rw [div_le_iff₀ hk]; linarith [h.qk]
    have hden : ∀ i, |Real.log (State.den b v i)| ≤ 1 / 2 := fun i =>
      (H.density hO hP hP0 ha hv hq h.qk hβ (by norm_num) i).trans (by linarith)
    have hs : ∀ i, State.den b v i ≤ 2 := fun i => by
      have h1 : 0 < State.den b v i := div_pos (Real.exp_pos _) (State.mean_pos b v)
      have h2 := (abs_le.mp (hden i)).2
      rw [Real.log_le_iff_le_exp h1] at h2
      have h3 := Real.abs_exp_sub_one_sub_id_le (x := 1 / 2) (by norm_num [abs_of_pos])
      have h4 := (abs_le.mp h3).2
      norm_num at h4 h2 ⊢
      linarith
    obtain ⟨b', g', W', c', H'⟩ := H.elim h.num hO hP ha.centred (fun i j => R_comm _ _ _ _) hv hq
      ((H.load hv).trans hβ) hs
    refine ⟨⟨b', g', W', c', ?_⟩, ?_⟩
    · have e1 : R G z univ (v :: m)
          = fun i j => R G z univ m i j + z * R G z univ m i v * R G z univ m v j := by
        funext i j; rw [R, ite_eq_left (mem_univ v)]
      have e2 : (2 * ((v :: m).length : ℕ) : ℝ) = 2 * m.length + 2 := by
        rw [List.length_cons]; push_cast; ring
      have e3 : gam (v :: m).length = gam m.length * Real.exp (-(2 * m.length : ℝ)) := rfl
      rw [rest_cons, e1, e2, e3]
      exact H'
    · intro w hw i
      have hlen : (((v :: m).length : ℕ) : ℝ) = m.length + 1 := by simp
      rw [hlen]
      rcases List.mem_cons.mp hw with rfl | hw
      · have := abs_field_le ha.centred (H.drift w) hden i
        linarith
      · linarith [hB w hw i]

/-- The constant of the edge estimate. -/
noncomputable def topC (t : ℕ) : ℝ := 10 ^ 6 * (2 * t + 2) ^ 2 * (32 * (2 * t + 2)) ^ (2 * t + 2)

theorem topC_ge (t : ℕ) : 10 ^ 6 * (2 * t + 2 : ℝ) ^ 2 ≤ topC t := by
  have : (1 : ℝ) ≤ (32 * (2 * t + 2)) ^ (2 * t + 2) :=
    one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) t; linarith)
  exact le_mul_of_one_le_right (by positivity) this

theorem one_le_topC (t : ℕ) : 1 ≤ topC t := by
  have := topC_ge t
  have h : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  nlinarith

/-- The parameter `z` of the recursion. -/
noncomputable def topz (k t : ℕ) : ℝ := 2064 * (3 / k * (32 * (2 * t + 2)) ^ (2 * t + 2))

theorem topz_le (hk : (336 * topC t) ^ 2 ≤ k) :
    160 * topz k t * (2 * t + 2) ^ 2 ≤ topC t / k ∧ topC t / k ≤ 1 / 10 ^ 5
      ∧ 10 ^ 6 * (2 * t + 2 : ℝ) ^ 2 / k ≤ topC t / k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have h1 := one_le_topC t
  refine ⟨?_, ?_, div_le_div_of_nonneg_right (topC_ge t) hk0.le⟩
  · have h2 : 160 * topz k t * (2 * t + 2) ^ 2
        = 990720 * (2 * t + 2) ^ 2 * (32 * (2 * t + 2)) ^ (2 * t + 2) / k := by
      unfold topz; field_simp; ring
    rw [h2]
    refine div_le_div_of_nonneg_right ?_ hk0.le
    unfold topC
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
      (by positivity)
  · rw [div_le_div_iff₀ hk0 (by norm_num)]
    nlinarith

theorem large'_of_le (hk : (336 * topC t) ^ 2 ≤ k) : Large' k t (2 * t + 2) (topz k t) := by
  obtain ⟨h1, h2, h3⟩ := topz_le hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hz : 0 ≤ topz k t := by unfold topz; positivity
  have h4 : 160 * topz k t * (2 * t + 2) ^ 2 ≤ 1 / 10 ^ 5 := h1.trans h2
  have hq : (((2 * t + 2 : ℕ)) : ℝ) = 2 * t + 2 := by push_cast; ring
  have h5 : 10 ^ 6 * (2 * t + 2 : ℝ) ^ 2 ≤ k := by
    have := h3.trans h2
    rw [div_le_iff₀ hk0] at this
    linarith
  have hqq : (2 * t + 2 : ℝ) ≤ (2 * t + 2) ^ 2 := by nlinarith
  have h6 : topz k t * (2 * t + 2) ≤ topz k t * (2 * t + 2) ^ 2 := mul_le_mul_of_nonneg_left hqq hz
  have h7 : topz k t * 1 ≤ topz k t * (2 * t + 2) ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) hz
  refine ⟨⟨?_, by omega, ?_, by linarith⟩, ⟨hz, ?_, by omega⟩, ?_, ?_⟩
  · have : (4 : ℝ) ≤ k := by nlinarith
    exact_mod_cast this
  · rw [hq]; rfl
  · rw [hq]; linarith
  · rw [hq]
    have : topz k t * (2 * t + 2) * (t + (2 * t + 2)) ≤ topz k t * (2 * t + 2) * (2 * (2 * t + 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  · rw [hq]; nlinarith

/-- **The estimate for positive matrices**, with bounds for the fields and the partition average
which do not depend on the matrices. -/
theorem cavity_of_pos (hG : ¬ HasTopK2t G t) (hk : (336 * topC t) ^ 2 ≤ k) (hO : Orients G E)
    {e : V × V} (he : e ∈ E) : ∃ B γ : ℝ, 0 < γ ∧ ∀ (P : V × V → Fin k → Fin k → ℝ)
      (a : V → Fin k → ℝ), (∀ e ∈ E, Adm k (P e)) → (∀ e ∈ E, ∀ i j, 0 < P e i j) →
      Balanced E P a → (∀ v i, |a v i| ≤ B) ∧ γ ≤ Zf E P a ∧ CavityBound E P a e (topC t / k) := by
  obtain ⟨x, y⟩ := e
  have hxy : x ≠ y := hO.ne he
  obtain ⟨z1, z2, z3⟩ := topz_le hk
  have hL := large'_of_le hk
  set z := topz k t
  obtain ⟨l, hn, hl, hc⟩ := exists_elim_order hG {x, y}
  rw [card_pair hxy] at hc
  have hrest : rest l = {x, y} := by ext v; rw [mem_rest, hl, not_not]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hq : (((2 * t + 2 : ℕ)) : ℝ) = 2 * t + 2 := by push_cast; ring
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  set D : ℝ := 2 * l.length with hD
  refine ⟨1 + 2 * D, gam l.length * (Real.exp (-D) * Real.exp (-D) * Real.exp (-1)), ?_, ?_⟩
  · have : ∀ n, 0 < gam n := fun n => by
      induction n with
      | zero => exact one_pos
      | succ n ih => exact mul_pos ih (Real.exp_pos _)
    have := this l.length
    positivity
  intro P a hP hP0 ha
  obtain ⟨⟨b, g, W, c, H⟩, hB⟩ := exists_state hG hL hO hP hP0 ha l hn hc
  rw [hrest] at H
  have hx : x ∈ ({x, y} : Finset V) := by simp
  have hy : y ∈ ({x, y} : Finset V) := by simp
  have hxl : x ∉ l := fun h => (hl x).mp h hx
  have hyl : y ∉ l := fun h => (hl y).mp h hy
  have ex : ({x, y} : Finset V).erase x = {y} := by
    ext w; simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; exact h2.resolve_left h1
    · rintro rfl; exact ⟨hxy.symm, Or.inr rfl⟩
  have ey : ({x, y} : Finset V).erase y = {x} := by
    ext w; simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; exact h2.resolve_right h1
    · rintro rfl; exact ⟨hxy, Or.inl rfl⟩
  -- the numerical error
  set β := 8 * z * t with hβ
  set κ := β + 16 * (2 * t + 2 : ℕ) / k with hκ
  have hz0 : 0 ≤ z := hL.small.z_nonneg
  have hβ0 : 0 ≤ β := by positivity
  have hκs : 4 * (2 * κ + β / 2) ≤ topC t / k := by
    have a1 : z * t ≤ z * (2 * t + 2) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hz0
    have a2 : (16 * (2 * t + 2 : ℕ) / k : ℝ) ≤ 16 / 10 ^ 6 * (10 ^ 6 * (2 * t + 2 : ℝ) ^ 2 / k) := by
      rw [hq, mul_div_assoc', div_le_div_iff_of_pos_right hk0]
      nlinarith
    linarith
  have hloadx : ∑ w ∈ ({x, y} : Finset V).erase x, (R G z univ l x w - adjR G x w) ≤ β := by
    rw [ex, sum_singleton]
    linarith [R_le hG hL.small hn hc hxy hxl hyl]
  have hloady : ∑ w ∈ ({x, y} : Finset V).erase y, (R G z univ l y w - adjR G y w) ≤ β := by
    rw [ey, sum_singleton]
    linarith [R_le hG hL.small hn hc hxy.symm hyl hxl]
  have hnb : ∀ v ∈ ({x, y} : Finset V), (nbIn G {x, y} v).card ≤ 2 * t + 2 := fun v hv => by
    have h1 : (nbIn G {x, y} v).card ≤ (({x, y} : Finset V).erase v).card :=
      card_le_card fun w hw => mem_erase.mpr (mem_nbIn.mp hw).1
    rw [card_erase_of_mem hv, card_pair hxy] at h1
    omega
  have hβ1 : β ≤ 1 / 4 := by linarith [hL.load, show κ ≥ 0 from by positivity]
  have denx := H.density hO hP hP0 ha hx (hnb x hx) hL.qk hloadx hβ1
  have deny := H.density hO hP hP0 ha hy (hnb y hy) hL.qk hloady hβ1
  have hκ0 : 0 ≤ κ := by positivity
  have hκ2 : κ ≤ 1 / 2 := by linarith
  have hAx := State.mean_pos b x
  have hAy := State.mean_pos b y
  -- the interaction
  set gg : Fin k → Fin k → ℝ := fun i j => g {x, y} fun v => if v = x then i else j
  have hgg : ∀ x' : V → Fin k, ∑ T, g T x' = gg (x' x) (x' y) := by
    intro x'
    rw [sum_eq_single {x, y}]
    · refine H.dep _ _ _ fun v hv => ?_
      rcases mem_insert.mp hv with rfl | hv
      · simp
      · rw [mem_singleton.mp hv]; simp [hxy.symm]
    · intro T _ hT
      refine (H.zero T fun h => hT ?_).1 x'
      exact eq_of_subset_of_card_le h.1 (by rw [card_pair hxy]; exact h.2)
    · exact fun h => absurd (mem_univ _) h
  have hggb : ∀ i j, |gg i j| ≤ β / 2 := fun i j => by
    have h1 := H.abs_at_le hx hloadx fun v => if v = x then i else j
    have h2 : at_ g x (fun v => if v = x then i else j)
        = ∑ T, g T fun v => if v = x then i else j := by
      rw [at_, sum_filter]
      refine sum_congr rfl fun T _ => ?_
      split_ifs with h
      · rfl
      · refine ((H.zero T fun h' => h ?_).1 _).symm
        have : T = {x, y} := eq_of_subset_of_card_le h'.1 (by rw [card_pair hxy]; exact h'.2)
        rw [this]; exact hx
    rwa [h2, hgg, ite_eq_left rfl, ite_eq_right hxy.symm] at h1
  set HH : Fin k → Fin k → ℝ := fun i j => State.den b x i * State.den b y j * Real.exp (gg i j)
  have hdx : ∀ i, 0 < State.den b x i := fun i => div_pos (Real.exp_pos _) hAx
  have hdy : ∀ i, 0 < State.den b y i := fun i => div_pos (Real.exp_pos _) hAy
  have hHpos : ∀ i j, 0 < HH i j := fun i j =>
    mul_pos (mul_pos (hdx i) (hdy j)) (Real.exp_pos _)
  set κ' := 2 * κ + β / 2 with hκ'
  have hHlog : ∀ i j, |Real.log (HH i j)| ≤ κ' := fun i j => by
    have e1 : Real.log (HH i j)
        = Real.log (State.den b x i) + Real.log (State.den b y j) + gg i j := by
      rw [Real.log_mul (mul_pos (hdx i) (hdy j)).ne' (Real.exp_pos _).ne',
        Real.log_mul (hdx i).ne' (hdy j).ne', Real.log_exp]
    rw [e1]
    have := denx i
    have := deny j
    have := hggb i j
    refine (abs_add_le _ _).trans ?_
    have := abs_add_le (Real.log (State.den b x i)) (Real.log (State.den b y j))
    linarith
  have hHb : ∀ i j, Real.exp (-κ') ≤ HH i j ∧ HH i j ≤ Real.exp κ' := fun i j => by
    obtain ⟨h1, h2⟩ := abs_le.mp (hHlog i j)
    exact ⟨(Real.le_log_iff_exp_le (hHpos i j)).mp h1, (Real.log_le_iff_le_exp (hHpos i j)).mp h2⟩
  -- the marginal of the last pair
  have hedges : edgesIn E {x, y} = {(x, y)} := by
    ext ⟨p, r⟩
    simp only [edgesIn, mem_filter, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl
      · exact absurd rfl (hO.ne h1)
      · exact ⟨rfl, rfl⟩
      · exact absurd h1 (hO.asymm _ _ he)
      · exact absurd rfl (hO.ne h1)
    · rintro ⟨rfl, rfl⟩
      exact ⟨he, Or.inl rfl, Or.inr rfl⟩
  set A := c * (𝔼 i, Real.exp (b x i)) * 𝔼 i, Real.exp (b y i)
  have hA : 0 < A := mul_pos (mul_pos H.c_pos hAx) hAy
  have hact : ∀ x' : V → Fin k, condE {x, y} (gibbs E P a) x'
      = A * (HH (x' x) (x' y) * P (x, y) (x' x) (x' y)) := by
    intro x'
    rw [H.repr, act, hedges, hgg, sum_pair hxy, edgeProd, prod_singleton, Real.exp_add,
      Real.exp_add]
    simp only [HH, A, State.den]
    field_simp
  have hpair : ∀ F : Fin k → Fin k → ℝ, 𝔼 x', gibbs E P a x' * F (x' x) (x' y)
      = A * avg₂ fun i j => HH i j * P (x, y) i j * F i j := by
    intro F
    have hd : Dep {x, y} fun x' : V → Fin k => F (x' x) (x' y) := fun u w h => by
      simp only [h x hx, h y hy]
    have h1 := hd.expect_mul (gibbs E P a)
    simp only [mul_comm (F _ _)] at h1
    rw [h1, ← avg₂_const_mul, avg₂, ← expect_coord₂ (V := V) hxy]
    refine expect_congr rfl fun x' _ => ?_
    rw [hact]; ring
  set Q := avg₂ fun i j => HH i j * P (x, y) i j with hQ
  have hPe := hP _ he
  have hZ : Zf E P a = A * Q := by
    have := hpair fun _ _ => 1
    simp only [mul_one] at this
    exact this
  have hQ1 : Real.exp (-κ') ≤ Q := by
    have h1 : avg₂ (fun i j => Real.exp (-κ') * P (x, y) i j) ≤ Q :=
      avg₂_mono fun i j => mul_le_mul_of_nonneg_right (hHb i j).1 (hPe.nonneg i j)
    rwa [avg₂_const_mul, hPe.avg₂, mul_one] at h1
  have hQ2 : Q ≤ Real.exp κ' := by
    have h1 : Q ≤ avg₂ (fun i j => Real.exp κ' * P (x, y) i j) :=
      avg₂_mono fun i j => mul_le_mul_of_nonneg_right (hHb i j).2 (hPe.nonneg i j)
    rwa [avg₂_const_mul, hPe.avg₂, mul_one] at h1
  have hQ0 : 0 < Q := (Real.exp_pos _).trans_le hQ1
  have hκ'0 : 0 ≤ κ' := by positivity
  refine ⟨fun v i => ?_, ?_, fun i j => HH i j / Q, fun i j => ?_, fun U => ?_⟩
  · by_cases hv : v ∈ l
    · have := hB v hv i; linarith
    · have hv' : v ∈ ({x, y} : Finset V) := by
        by_contra h; exact hv ((hl v).mpr h)
      rcases mem_insert.mp hv' with rfl | hv'
      · exact abs_field_le ha.centred (H.drift v) (fun i => (denx i).trans hκ2) i
      · obtain rfl := mem_singleton.mp hv'
        exact abs_field_le ha.centred (H.drift v) (fun i => (deny i).trans hκ2) i
  · rw [hZ]
    have h1 : Real.exp (-1) ≤ Q := (Real.exp_le_exp.mpr (by linarith)).trans hQ1
    calc gam l.length * (Real.exp (-D) * Real.exp (-D) * Real.exp (-1))
        = gam l.length * Real.exp (-D) * Real.exp (-D) * Real.exp (-1) := by ring
      _ ≤ A * Q := by
          have h2 := H.mean_ge ha.centred x
          have h3 := H.mean_ge ha.centred y
          have h4 := H.c_ge
          have h6 : gam l.length * Real.exp (-D) * Real.exp (-D) ≤ A :=
            mul_le_mul (mul_le_mul h4 h2 (Real.exp_pos _).le H.c_pos.le) h3 (Real.exp_pos _).le
              (mul_pos H.c_pos hAx).le
          exact mul_le_mul h6 h1 (Real.exp_pos _).le hA.le
  · have h1 : Real.exp (-(2 * κ')) ≤ HH i j / Q := by
      rw [le_div_iff₀ hQ0]
      refine le_trans ?_ (hHb i j).1
      calc Real.exp (-(2 * κ')) * Q ≤ Real.exp (-(2 * κ')) * Real.exp κ' :=
            mul_le_mul_of_nonneg_left hQ2 (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    have h2 : HH i j / Q ≤ Real.exp (2 * κ') := by
      rw [div_le_iff₀ hQ0]
      refine (hHb i j).2.trans ?_
      calc Real.exp κ' = Real.exp (2 * κ') * Real.exp (-κ') := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hQ1 (Real.exp_pos _).le
    have h3 : 2 * κ' ≤ 1 := by linarith
    have h4 := Real.abs_exp_sub_one_le (x := 2 * κ') (by rw [abs_of_nonneg (by positivity)]; exact h3)
    rw [abs_of_nonneg (show 0 ≤ 2 * κ' by positivity)] at h4
    have h5 := Real.add_one_le_exp (-(2 * κ'))
    have h6 := (abs_le.mp h4).2
    rw [abs_le]
    constructor <;> linarith
  · have h1 : ∀ x' : V → Fin k, Real.exp (field a x') * U (x' x) (x' y) * edgeProd (E.erase (x, y)) P x'
        = gibbs E P a x' * (U (x' x) (x' y) / P (x, y) (x' x) (x' y)) := by
      intro x'
      have := (hP0 _ he (x' x) (x' y)).ne'
      rw [gibbs, edgeProd_erase he]
      field_simp
    simp only [h1]
    have h2 : Q * avg₂ (fun i j => U i j * (HH i j / Q))
        = avg₂ fun i j => HH i j * P (x, y) i j * (U i j / P (x, y) i j) := by
      rw [← avg₂_const_mul]
      refine congrArg avg₂ (funext fun i => funext fun j => ?_)
      have := (hP0 _ he i j).ne'
      field_simp
    rw [hpair fun i j => U i j / P (x, y) i j, hZ, mul_assoc A Q, h2]

/-- Mixing a matrix with the constant one. -/
theorem Adm.mix {M : Fin k → Fin k → ℝ} (h : Adm k M) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    Adm k fun i j => (1 - ε) * M i j + ε := by
  have hk : (0 : ℝ) ≤ 4 / k := by positivity
  have hd : ∀ i j, |(1 - ε) * M i j + ε - 1| ≤ |M i j - 1| := fun i j => by
    have : (1 - ε) * M i j + ε - 1 = (1 - ε) * (M i j - 1) := by ring
    rw [this, abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  refine ⟨fun i j => ?_, fun i j => ?_, fun i => ?_, fun j => ?_, fun i => ?_, fun j => ?_⟩
  · have := mul_nonneg (sub_nonneg.mpr h1) (h.nonneg i j); linarith
  · have := mul_le_mul_of_nonneg_left (h.le i j) (sub_nonneg.mpr h1)
    nlinarith
  · rw [sum_add_distrib, ← mul_sum, h.row, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · rw [sum_add_distrib, ← mul_sum, h.col, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · exact (sum_le_sum fun j _ => hd i j).trans (h.row_dev i)
  · exact (sum_le_sum fun i _ => hd i j).trans (h.col_dev j)

/-- Matrices, fields and a cavity matrix. -/
abbrev Dat (V : Type) (k : ℕ) : Type :=
  (V × V → Fin k → Fin k → ℝ) × (V → Fin k → ℝ) × (Fin k → Fin k → ℝ)

theorem continuous_field (x : V → Fin k) : Continuous fun p : Dat V k => field p.2.1 x := by
  unfold field
  exact continuous_finsetSum _ fun v _ => by fun_prop

theorem continuous_edgeProd (E : Finset (V × V)) (x : V → Fin k) :
    Continuous fun p : Dat V k => edgeProd E p.1 x := by
  unfold edgeProd
  exact continuous_finsetProd _ fun e _ => by fun_prop

theorem continuous_expect {ι X : Type} [Fintype ι] [TopologicalSpace X] {f : ι → X → ℝ}
    (h : ∀ i, Continuous (f i)) : Continuous fun p => 𝔼 i, f i p := by
  simp only [Fintype.expect_eq_sum_div_card]
  exact (continuous_finsetSum _ fun i _ => h i).div_const _

theorem continuous_gibbs (E : Finset (V × V)) (x : V → Fin k) :
    Continuous fun p : Dat V k => gibbs E p.1 p.2.1 x :=
  (Real.continuous_exp.comp (continuous_field x)).mul (continuous_edgeProd E x)

/-- The cavity identity of `CavityBound`. -/
def CavEq (E : Finset (V × V)) (e : V × V) (p : Dat V k) : Prop :=
  ∀ U : Fin k → Fin k → ℝ,
    𝔼 x : V → Fin k, Real.exp (field p.2.1 x) * U (x e.1) (x e.2) * edgeProd (E.erase e) p.1 x
      = Zf E p.1 p.2.1 * avg₂ fun i j => U i j * p.2.2 i j

/-- Balance and the cavity identity pass to limits with partition averages bounded below. -/
theorem balanced_limit {e : V × V} {pn : ℕ → Dat V k} {p : Dat V k}
    (hp : Tendsto pn atTop (𝓝 p)) {γ : ℝ} (hγ : 0 < γ)
    (h1 : ∀ n, Balanced E (pn n).1 (pn n).2.1) (h2 : ∀ n, γ ≤ Zf E (pn n).1 (pn n).2.1)
    (h3 : ∀ n, CavEq E e (pn n)) : Balanced E p.1 p.2.1 ∧ CavEq E e p := by
  have heq : ∀ f g : Dat V k → ℝ, Continuous f → Continuous g →
      (∀ n, f (pn n) = g (pn n)) → f p = g p := by
    intro f g hf hg h
    refine tendsto_nhds_unique ((hf.tendsto p).comp hp) ?_
    exact ((hg.tendsto p).comp hp).congr fun n => (h n).symm
  have hZc : Continuous fun p : Dat V k => Zf E p.1 p.2.1 :=
    continuous_expect fun x => continuous_gibbs E x
  refine ⟨⟨fun v => ?_, ?_, fun v u => ?_⟩, fun U => ?_⟩
  · exact heq (fun p => ∑ i, p.2.1 v i) (fun _ => 0)
      (continuous_finsetSum _ fun i _ => by fun_prop) continuous_const fun n => (h1 n).centred v
  · exact hγ.trans_le (ge_of_tendsto' ((hZc.tendsto p).comp hp) h2)
  · exact heq (fun p => 𝔼 x, gibbs E p.1 p.2.1 x * u (x v)) (fun p => Zf E p.1 p.2.1 * 𝔼 i, u i)
      (continuous_expect fun x => (continuous_gibbs E x).mul_const _) (hZc.mul_const _)
      fun n => (h1 n).unif v u
  · exact heq (fun p => 𝔼 x : V → Fin k, Real.exp (field p.2.1 x) * U (x e.1) (x e.2)
      * edgeProd (E.erase e) p.1 x) (fun p => Zf E p.1 p.2.1 * avg₂ fun i j => U i j * p.2.2 i j)
      (continuous_expect fun x => ((Real.continuous_exp.comp (continuous_field x)).mul
        continuous_const).mul (continuous_edgeProd _ x))
      (hZc.mul (continuous_expect fun i => continuous_expect fun j => by fun_prop))
      fun n => h3 n U

/-- **The edge estimate for graphs without a subdivision of `K₂,ₜ`.** -/
theorem edgeEstimate_of_not_top (hG : ¬ HasTopK2t G t) (hk : (336 * topC t) ^ 2 ≤ k)
    (hO : Orients G E) : EdgeEstimate E k (topC t) := by
  intro P hP e he
  obtain ⟨B, γ, hγ, hmain⟩ := cavity_of_pos hG hk hO he
  set κ := topC t / k
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε0 : ∀ n, 0 < ε n := fun n => by positivity
  have hε1 : ∀ n, ε n ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  let Pn : ℕ → V × V → Fin k → Fin k → ℝ := fun n e i j => (1 - ε n) * P e i j + ε n
  have hPn : ∀ n, ∀ e ∈ E, Adm k (Pn n e) := fun n e he => (hP e he).mix (hε0 n).le (hε1 n)
  have hPn0 : ∀ n, ∀ e ∈ E, ∀ i j, 0 < Pn n e i j := fun n e he i j =>
    add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hε1 n]) ((hP e he).nonneg i j)) (hε0 n)
  choose a ha using fun n => exists_balanced_of_pos (hPn0 n)
  have hb := fun n => (hmain _ _ (hPn n) (hPn0 n) (ha n)).1
  have hz := fun n => (hmain _ _ (hPn n) (hPn0 n) (ha n)).2.1
  choose Ce hCe hCU using fun n => (hmain _ _ (hPn n) (hPn0 n) (ha n)).2.2
  -- a convergent subsequence
  have hcomp : IsCompact ((Set.Icc (fun _ _ => -B) (fun _ _ => B) : Set (V → Fin k → ℝ)) ×ˢ
      (Set.Icc (fun _ _ => 1 - κ) (fun _ _ => 1 + κ) : Set (Fin k → Fin k → ℝ))) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨⟨a₀, C₀⟩, hmem, φ, hφ, hlim⟩ := hcomp.tendsto_subseq (x := fun n => (a n, Ce n)) fun n => by
    refine ⟨⟨fun v i => (abs_le.mp (hb n v i)).1, fun v i => (abs_le.mp (hb n v i)).2⟩,
      fun i j => ?_, fun i j => ?_⟩
    · have := (abs_le.mp (hCe n i j)).1; change 1 - κ ≤ Ce n i j; linarith
    · have := (abs_le.mp (hCe n i j)).2; change Ce n i j ≤ 1 + κ; linarith
  have hεl : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hPl : Tendsto Pn atTop (𝓝 P) := by
    refine tendsto_pi_nhds.mpr fun e => tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hεl).mul_const (P e i j) |>.add hεl
    simpa using this
  have hall : Tendsto (fun n => (Pn (φ n), a (φ n), Ce (φ n))) atTop (𝓝 (P, a₀, C₀)) :=
    (hPl.comp hφ.tendsto_atTop).prodMk_nhds hlim
  obtain ⟨r1, r2⟩ := balanced_limit (e := e) hall hγ (fun n => ha (φ n)) (fun n => hz (φ n))
    fun n => hCU (φ n)
  refine ⟨a₀, r1, C₀, fun i j => ?_, r2⟩
  have h1 : 1 - κ ≤ C₀ i j := hmem.2.1 i j
  have h2 : C₀ i j ≤ 1 + κ := hmem.2.2 i j
  rw [abs_le]; constructor <;> linarith

/-! ### The dichotomy -/

/-- The analytic hypothesis of `Topological.lean` holds. -/
theorem topEdgeEstimate : TopEdgeEstimate := fun t =>
  ⟨topC t, one_le_topC t, fun hG _ _ hk _ hO => edgeEstimate_of_not_top hG hk hO⟩

/-- **Graphs without a subdivision of `K₂,ₜ` are weighted `k`-ECC for all large `k`.** -/
theorem wecc_of_not_top [DecidableRel G.Adj] (hG : ¬ HasTopK2t G t) (hk : (336 * topC t) ^ 2 ≤ k) :
    WECC G k :=
  wecc_of_forall_edgeEstimate (one_le_topC t) hk fun _ hO => edgeEstimate_of_not_top hG hk hO

variable {C : ∀ {V : Type}, SimpleGraph V → Prop}

/-- **The topological classification.** -/
theorem top_uniform_tfae (hc : ExtractsK2t C) :
    List.TFAE [∃ k₀, ∀ k ≥ k₀, ClassECCAt C k, ∃ k ≥ 2, ClassECCAt C k, ExcludesTopK2t C,
      ∃ k₀, ∀ k ≥ k₀, ClassWECCAt C k] :=
  top_uniform_tfae_of_edgeEstimate hc topEdgeEstimate

/-- A class closed under topological minors is uniformly `k`-ECC for all large `k` if and only if it
excludes the subdivisions of some `K₂,ₜ`. -/
theorem top_uniform_iff (hc : ExtractsK2t C) :
    (∃ k₀, ∀ k ≥ k₀, ClassECCAt C k) ↔ ExcludesTopK2t C :=
  (top_uniform_tfae hc).out 1 3

end Outerplanar.Wecc.Dichotomy

#print axioms Outerplanar.Wecc.Dichotomy.wecc_of_not_top
#print axioms Outerplanar.Wecc.Dichotomy.top_uniform_tfae
#print axioms Outerplanar.Wecc.Dichotomy.top_uniform_iff
