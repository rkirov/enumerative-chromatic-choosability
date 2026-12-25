/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Top.Balanced
import Outerplanar.Wecc.Dichotomy.Top.State

/-!
# The topological dichotomy

* `edgeEstimate_of_not_top`: the edge estimate for graphs without a subdivision of `K₂,ₜ`, with
  the constant `topC t = 4 * 10 ^ 6 * (2 * t + 2)`.
* `wecc_of_not_top`: such graphs are weighted `k`-ECC for every `k ≥ (336 * topC t) ^ 2`, which is
  quadratic in `t`.
* `topEdgeEstimate`: the hypothesis of `Topological.lean` holds.
* `top_uniform_tfae`, `top_uniform_iff`: a class of finite graphs which contains `K₂,ₜ` whenever it
  contains a graph with a subdivision of it is `k`-ECC for all large `k`, uniformly over the class,
  if and only if it excludes the subdivisions of some `K₂,ₜ`.

`cavity_of_state` and `edgeEstimate_of_pos` are also used in `Minor.lean`, which gives a better
threshold for ordinary minors.

The vertices other than the ends `x`, `y` of the tested edge are averaged out one at a time along the
order of `Order.lean`. For positive matrices the balanced law then has explicit marginal at `x y`.
The bounds are uniform, and matrices with zeros are treated by a limit.

## Provenance

The classification and its first proof are in `Outerplanar/Wecc/TopologicalDichotomy.md` (Codex, with
drafts by Claude). The quadratic threshold and the finite differences behind it are in
`Outerplanar/Wecc/QuadraticTopological.md` (Codex), whose proof is formalized here. It uses the
elimination order, the bounds of the pair recursion and the density bound of an earlier version of this
directory, by Claude, which had a threshold `t ^ O(t)`. Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset Filter Topology
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k] {G : SimpleGraph V} {t q : ℕ}
  {E : Finset (V × V)} {P : V × V → Fin k → Fin k → ℝ} {a : V → Fin k → ℝ} {z : ℝ}

theorem adj_sum (S : Finset V) (v : V) :
    ∑ w ∈ S.erase v, adjR G v w = (nbIn G S v).card := by
  classical
  simp only [adjR, nbIn, sum_boole]

theorem abs_field_le' {D κ : ℝ} {b : V → Fin k → ℝ} (ha0 : ∀ v, ∑ i, a v i = 0) {v : V}
    (hd : ∀ i, |b v i - a v i| ≤ D) (hl : ∀ i, |Real.log (den b v i)| ≤ κ) (i : Fin k) :
    |a v i| ≤ 2 * κ + 2 * D := by
  have hA := mean_pos b v
  have h1 : ∀ i, Real.log (den b v i) = b v i - Real.log (𝔼 j, Real.exp (b v j)) := fun i => by
    rw [den, Real.log_div (Real.exp_pos _).ne' hA.ne', Real.log_exp]
  have h2 : ∀ j, |a v i - a v j| ≤ 2 * κ + 2 * D := by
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

theorem abs_field_le {D : ℝ} {b : V → Fin k → ℝ} (ha0 : ∀ v, ∑ i, a v i = 0) {v : V}
    (hd : ∀ i, |b v i - a v i| ≤ D) (hl : ∀ i, |Real.log (den b v i)| ≤ 1 / 2) (i : Fin k) :
    |a v i| ≤ 1 + 2 * D :=
  (abs_field_le' ha0 hd hl i).trans (by linarith)

/-- The elimination along a cell list. -/
theorem exists_state (hG : ¬ HasTopK2t G t) (h : Quadratic.Large k t q) (hO : Orients G E)
    (hP : ∀ e ∈ E, Adm k (P e)) (hP0 : ∀ e ∈ E, ∀ i j, 0 < P e i j) (ha : Balanced E P a) :
    ∀ m : List V, m.Nodup → CellList G q m →
      (∃ F, State G E P a m F (2 * m.length) m.length) ∧ ∀ v ∈ m, ∀ i, |a v i| ≤ 1 + 4 * m.length
  | [], _, _ => by
    refine ⟨⟨field a, ?_⟩, by simp⟩
    rw [List.length_nil, Nat.cast_zero, mul_zero]
    exact State.init ha.centred
  | v :: m, hn, hc => by
    obtain ⟨hvm, hn'⟩ := List.nodup_cons.mp hn
    obtain ⟨⟨F, H⟩, hB⟩ := exists_state hG h hO hP hP0 ha m hn' hc.1
    have hv : v ∈ rest m := mem_rest.mpr hvm
    have f2 := (fwd_le hG h.small hn hc).2
    have hq : (nbIn G (rest m) v).card ≤ q := by
      rw [rest_cons, adj_sum] at f2; exact_mod_cast f2
    obtain ⟨g1, g2⟩ := h.forward hG hn hc (pw 8 F v) fun w hw => by
      rw [rest_cons] at hw
      obtain ⟨hwv, hw⟩ := mem_erase.mp hw
      exact H.pair v hv w hw hwv.symm
    rw [rest_cons] at g1 g2
    have hb : ∀ x, |inter v F x| ≤ 1 / 128 := fun x => (abs_inter_le H.dep v x).trans g1
    obtain ⟨hden, hS⟩ := H.toSite hO hP hP0 ha hv hq h.qk hb le_rfl g2
    have H' := H.elim hO hv hS
    refine ⟨⟨nxt v F (mat E P v) (nbIn G (rest m) v), ?_⟩, ?_⟩
    · have e2 : (2 * ((v :: m).length : ℕ) : ℝ) = 2 * m.length + 2 := by
        rw [List.length_cons]; push_cast; ring
      have e3 : (((v :: m).length : ℕ) : ℝ) = m.length + 1 := by simp
      rw [e2, e3]
      exact H'
    · intro w hw i
      have hlen : (((v :: m).length : ℕ) : ℝ) = m.length + 1 := by simp
      rw [hlen]
      rcases List.mem_cons.mp hw with rfl | hw
      · have := abs_field_le ha.centred (H.drift w hv) hden i
        linarith
      · linarith [hB w hw i]

/-- The constant of the edge estimate, linear in `t`. -/
noncomputable def topC (t : ℕ) : ℝ := 4 * 10 ^ 6 * (2 * t + 2)

theorem one_le_topC (t : ℕ) : 1 ≤ topC t := by
  have h : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  unfold topC
  linarith

theorem large_topC (hk : (336 * topC t) ^ 2 ≤ k) : Quadratic.Large k t (2 * t + 2) := by
  refine ⟨by omega, le_trans ?_ hk⟩
  push_cast
  unfold topC
  nlinarith [sq_nonneg (2 * (t : ℝ) + 2)]

theorem topC_div_le (hk : (336 * topC t) ^ 2 ≤ k) : topC t / k ≤ 1 / 10 ^ 5 := by
  have hk0 : (0 : ℝ) < k := k_pos
  have h1 := one_le_topC t
  rw [div_le_div_iff₀ hk0 (by norm_num)]
  nlinarith

/-- The marginal of the last pair with its matrix omitted, up to a factor. -/
noncomputable def lastM (F : (V → Fin k) → ℝ) (x y : V) (i j : Fin k) : ℝ :=
  den (una F) x i * den (una F) y j * Real.exp (inter x F fun v => if v = x then i else j)

theorem lastM_pos (F : (V → Fin k) → ℝ) (x y : V) (i j : Fin k) : 0 < lastM F x y i j :=
  mul_pos (mul_pos (den_pos _ _ _) (den_pos _ _ _)) (Real.exp_pos _)

/-- **The marginal of the last pair**, exactly. -/
theorem last_pair (hO : Orients G E) {x y : V} (he : (x, y) ∈ E) {l : List V}
    (hrest : rest l = {x, y}) (hP0 : ∀ e ∈ E, ∀ i j, 0 < P e i j) {F : (V → Fin k) → ℝ} {D γ : ℝ}
    (H : Law E P a l F D γ) :
    ∃ A Q : ℝ, Real.exp (-γ) ≤ A ∧ 0 < Q ∧ Q = avg₂ (fun i j => lastM F x y i j * P (x, y) i j) ∧
      Zf E P a = A * Q ∧ ∀ U : Fin k → Fin k → ℝ,
        𝔼 x' : V → Fin k, Real.exp (field a x') * U (x' x) (x' y) * edgeProd (E.erase (x, y)) P x'
          = Zf E P a * avg₂ fun i j => U i j * (lastM F x y i j / Q) := by
  have hxy : x ≠ y := hO.ne he
  have ex : (rest l).erase x = {y} := by
    rw [hrest, erase_insert_eq_erase, erase_eq_of_notMem (by simpa using hxy)]
  have hAx := one_le_mean F x
  have hAy := one_le_mean F y
  set b := una F with hb
  -- the interaction as a matrix
  set gg : Fin k → Fin k → ℝ := fun i j => inter x F fun v => if v = x then i else j
  have hdF : Dep {x, y} F := hrest ▸ H.dep
  have hdeu : Dep {y} (eu x F) := by rw [← ex, hrest]; exact hdF.eu
  have hgg : ∀ x' : V → Fin k, F x'
      = (𝔼 z, F z) + (b x (x' x) + b y (x' y)) + gg (x' x) (x' y) := by
    intro x'
    have h1 : gg (x' x) (x' y) = inter x F x' := by
      set z : V → Fin k := fun v => if v = x then x' x else x' y
      have hz : ∀ v ∈ ({x, y} : Finset V), z v = x' v := fun v hv => by
        rcases mem_insert.mp hv with rfl | hv
        · simp [z]
        · rw [mem_singleton.mp hv]; simp [z, hxy.symm]
      change inter x F z = _
      rw [inter, inter, hdF _ _ hz, hz x (by simp),
        hdeu _ _ fun v hv => hz v (mem_insert_of_mem hv)]
    have h2 := hdeu.eq_una x'
    rw [expect_eu, una_eu hxy.symm] at h2
    rw [h1, inter, h2]; ring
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
  have hAx0 := mean_pos b x
  have hAy0 := mean_pos b y
  set A := Real.exp (𝔼 z, F z) * (𝔼 i, Real.exp (b x i)) * 𝔼 i, Real.exp (b y i)
  have hA : 0 < A := mul_pos (mul_pos (Real.exp_pos _) hAx0) hAy0
  have hact : ∀ x' : V → Fin k, condE {x, y} (gibbs E P a) x'
      = A * (lastM F x y (x' x) (x' y) * P (x, y) (x' x) (x' y)) := by
    intro x'
    have := H.repr x'
    rw [hrest] at this
    rw [this, hedges, hgg x', edgeProd, prod_singleton, Real.exp_add, Real.exp_add, Real.exp_add]
    have e1 : ∀ v i, Real.exp (b v i) = (𝔼 j, Real.exp (b v j)) * den b v i := fun v i =>
      (mul_div_cancel₀ _ (mean_pos b v).ne').symm
    rw [e1 x (x' x), e1 y (x' y)]
    simp only [lastM]
    ring
  have hpair : ∀ F' : Fin k → Fin k → ℝ, 𝔼 x', gibbs E P a x' * F' (x' x) (x' y)
      = A * avg₂ fun i j => lastM F x y i j * P (x, y) i j * F' i j := by
    intro F'
    have hd : Dep {x, y} fun x' : V → Fin k => F' (x' x) (x' y) := fun u w h => by
      simp only [h x (by simp), h y (by simp)]
    have h1 := hd.expect_mul (gibbs E P a)
    simp only [mul_comm (F' _ _)] at h1
    rw [h1, ← avg₂_const_mul, avg₂, ← expect_coord₂ (V := V) hxy]
    refine expect_congr rfl fun x' _ => ?_
    rw [hact]; ring
  set Q := avg₂ fun i j => lastM F x y i j * P (x, y) i j with hQ
  have hQ0 : 0 < Q := expect_pos (fun i _ => expect_pos (fun j _ =>
    mul_pos (lastM_pos F x y i j) (hP0 _ he i j)) univ_nonempty) univ_nonempty
  have hZ : Zf E P a = A * Q := by
    have := hpair fun _ _ => 1
    simp only [mul_one] at this
    exact this
  refine ⟨A, Q, ?_, hQ0, rfl, hZ, fun U => ?_⟩
  · exact (Real.exp_le_exp.mpr H.low).trans ((le_mul_of_one_le_right (Real.exp_pos _).le hAx).trans
      (le_mul_of_one_le_right (mul_pos (Real.exp_pos _) hAx0).le hAy))
  · have h1 : ∀ x' : V → Fin k, Real.exp (field a x') * U (x' x) (x' y) * edgeProd (E.erase (x, y)) P x'
        = gibbs E P a x' * (U (x' x) (x' y) / P (x, y) (x' x) (x' y)) := by
      intro x'
      have := (hP0 _ he (x' x) (x' y)).ne'
      rw [gibbs, edgeProd_erase he]
      field_simp
    simp only [h1]
    have h2 : Q * avg₂ (fun i j => U i j * (lastM F x y i j / Q))
        = avg₂ fun i j => lastM F x y i j * P (x, y) i j * (U i j / P (x, y) i j) := by
      rw [← avg₂_const_mul]
      refine congrArg avg₂ (funext fun i => funext fun j => ?_)
      have := (hP0 _ he i j).ne'
      field_simp
    rw [hpair fun i j => U i j / P (x, y) i j, hZ, mul_assoc A Q, h2]

/-- **The marginal of the last pair.** The bounds for the fields and the partition average do not
depend on the matrices. -/
theorem cavity_of_state (hO : Orients G E) {x y : V} (he : (x, y) ∈ E) {l : List V}
    (hrest : rest l = {x, y}) (hP : ∀ e ∈ E, Adm k (P e)) (hP0 : ∀ e ∈ E, ∀ i j, 0 < P e i j)
    (ha : Balanced E P a) {F : (V → Fin k) → ℝ} {D γ β C : ℝ} (H : Law E P a l F D γ)
    (hB : ∀ v ∈ l, ∀ i, |a v i| ≤ 1 + 2 * D) (hintx : ∀ z, |inter x F z| ≤ β)
    (hinty : ∀ z, |inter y F z| ≤ β) (hq : 1 ≤ q) (hqk : 48 * (q : ℝ) ≤ k)
    (hC : 4 * (2 * (2 * β + 16 * q / k) + β) ≤ C / k) (hC1 : C / k ≤ 1 / 500) :
    (∀ v i, |a v i| ≤ 1 + 2 * D) ∧ Real.exp (-γ) * Real.exp (-1) ≤ Zf E P a ∧
      CavityBound E P a (x, y) (C / k) := by
  have hxy : x ≠ y := hO.ne he
  have hx : x ∈ rest l := by rw [hrest]; simp
  have hy : y ∈ rest l := by rw [hrest]; simp
  have ex : (rest l).erase x = {y} := by
    rw [hrest]; ext w; simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; exact h2.resolve_left h1
    · rintro rfl; exact ⟨hxy.symm, Or.inr rfl⟩
  have hβ0 : 0 ≤ β := (abs_nonneg _).trans (hintx fun _ => 0)
  -- the numerical error
  set κ := 2 * β + 16 * (q : ℝ) / k with hκ
  have hκs := hC
  have hq0 : 0 ≤ 16 * (q : ℝ) / k := by positivity
  have hnb : ∀ v ∈ rest l, (nbIn G (rest l) v).card ≤ q := fun v hv => by
    have h1 : (nbIn G (rest l) v).card ≤ ((rest l).erase v).card :=
      card_le_card fun w hw => mem_erase.mpr (mem_nbIn.mp hw).1
    have h2 : (rest l).card = 2 := by rw [hrest, card_pair hxy]
    rw [card_erase_of_mem hv] at h1
    omega
  have hκ0 : 0 ≤ κ := by positivity
  have hβ1 : β ≤ 1 / 8 := by linarith
  have denx := H.density hO hP hP0 ha hx (hnb x hx) hqk hintx hβ1
  have deny := H.density hO hP hP0 ha hy (hnb y hy) hqk hinty hβ1
  have hκ2 : κ ≤ 1 / 2 := by linarith
  set b := una F with hb
  have hggb : ∀ i j, |inter x F fun v => if v = x then i else j| ≤ β := fun i j => hintx _
  set HH : Fin k → Fin k → ℝ := lastM F x y
  have hdx : ∀ i, 0 < den b x i := den_pos b x
  have hdy : ∀ i, 0 < den b y i := den_pos b y
  have hHpos : ∀ i j, 0 < HH i j := fun i j =>
    mul_pos (mul_pos (hdx i) (hdy j)) (Real.exp_pos _)
  set κ' := 2 * κ + β with hκ'
  have hHlog : ∀ i j, |Real.log (HH i j)| ≤ κ' := fun i j => by
    have e1 : Real.log (HH i j)
        = Real.log (den b x i) + Real.log (den b y j) + inter x F fun v => if v = x then i else j := by
      change Real.log (den b x i * den b y j * Real.exp _) = _
      rw [Real.log_mul (mul_pos (hdx i) (hdy j)).ne' (Real.exp_pos _).ne',
        Real.log_mul (hdx i).ne' (hdy j).ne', Real.log_exp]
    rw [e1]
    have := denx i
    have := deny j
    have := hggb i j
    refine (abs_add_le _ _).trans ?_
    have := abs_add_le (Real.log (den b x i)) (Real.log (den b y j))
    linarith
  have hHb : ∀ i j, Real.exp (-κ') ≤ HH i j ∧ HH i j ≤ Real.exp κ' := fun i j => by
    obtain ⟨h1, h2⟩ := abs_le.mp (hHlog i j)
    exact ⟨(Real.le_log_iff_exp_le (hHpos i j)).mp h1, (Real.log_le_iff_le_exp (hHpos i j)).mp h2⟩
  obtain ⟨A, Q, hA1, hQ0, hQ, hZ, hU⟩ := last_pair hO he hrest hP0 H
  have hA : 0 < A := (Real.exp_pos _).trans_le hA1
  have hPe := hP _ he
  have hQ1 : Real.exp (-κ') ≤ Q := by
    have h1 : avg₂ (fun i j => Real.exp (-κ') * P (x, y) i j) ≤ Q := hQ ▸
      avg₂_mono fun i j => mul_le_mul_of_nonneg_right (hHb i j).1 (hPe.nonneg i j)
    rwa [avg₂_const_mul, hPe.avg₂, mul_one] at h1
  have hQ2 : Q ≤ Real.exp κ' := by
    have h1 : Q ≤ avg₂ (fun i j => Real.exp κ' * P (x, y) i j) := hQ ▸
      avg₂_mono fun i j => mul_le_mul_of_nonneg_right (hHb i j).2 (hPe.nonneg i j)
    rwa [avg₂_const_mul, hPe.avg₂, mul_one] at h1
  have hκ'0 : 0 ≤ κ' := by positivity
  refine ⟨fun v i => ?_, ?_, fun i j => HH i j / Q, fun i j => ?_, hU⟩
  · by_cases hv : v ∈ l
    · exact hB v hv i
    · have hv' : v ∈ ({x, y} : Finset V) := by rw [← hrest]; exact mem_rest.mpr hv
      rcases mem_insert.mp hv' with rfl | hv'
      · exact abs_field_le ha.centred (H.drift v hx) (fun i => (denx i).trans hκ2) i
      · obtain rfl := mem_singleton.mp hv'
        exact abs_field_le ha.centred (H.drift v hy) (fun i => (deny i).trans hκ2) i
  · rw [hZ]
    have h1 : Real.exp (-1) ≤ Q := (Real.exp_le_exp.mpr (by linarith)).trans hQ1
    exact mul_le_mul hA1 h1 (Real.exp_pos _).le hA.le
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

/-- **The estimate for positive matrices**, with bounds for the fields and the partition average
which do not depend on the matrices. -/
theorem cavity_of_pos (hG : ¬ HasTopK2t G t) (hk : (336 * topC t) ^ 2 ≤ k) (hO : Orients G E)
    {e : V × V} (he : e ∈ E) : ∃ B γ : ℝ, 0 < γ ∧ ∀ (P : V × V → Fin k → Fin k → ℝ)
      (a : V → Fin k → ℝ), (∀ e ∈ E, Adm k (P e)) → (∀ e ∈ E, ∀ i j, 0 < P e i j) →
      Balanced E P a → (∀ v i, |a v i| ≤ B) ∧ γ ≤ Zf E P a ∧ CavityBound E P a e (topC t / k) := by
  obtain ⟨x, y⟩ := e
  have hxy : x ≠ y := hO.ne he
  have hL := large_topC hk
  obtain ⟨l, hn, hl, hc⟩ := exists_elim_order hG {x, y}
  rw [card_pair hxy] at hc
  have hrest : rest l = {x, y} := by ext v; rw [mem_rest, hl, not_not]
  have hk0 := hL.pos
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  refine ⟨1 + 2 * (2 * l.length), Real.exp (-l.length) * Real.exp (-1), by positivity, ?_⟩
  intro P a hP hP0 ha
  obtain ⟨⟨F, H⟩, hB⟩ := exists_state hG hL hO hP hP0 ha l hn hc
  have hx : x ∈ rest l := by rw [hrest]; simp
  have hy : y ∈ rest l := by rw [hrest]; simp
  have ex : (rest l).erase x = {y} := by
    rw [hrest]; ext w; simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; exact h2.resolve_left h1
    · rintro rfl; exact ⟨hxy.symm, Or.inr rfl⟩
  have ey : (rest l).erase y = {x} := by
    rw [hrest]; ext w; simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; exact h2.resolve_right h1
    · rintro rfl; exact ⟨hxy, Or.inl rfl⟩
  refine cavity_of_state hO he hrest hP hP0 ha H.toLaw (β := 152064 * t / k) (q := 2 * t + 2)
    (fun v hv i => (hB v hv i).trans (by linarith)) (fun z => ?_) (fun z => ?_) (by omega) hL.qk ?_
    ((topC_div_le hk).trans (by norm_num))
  · refine (abs_inter_le H.dep x z).trans ?_
    rw [ex, sum_singleton]
    exact hL.last hG hn hc hxy (mem_rest.mp hx) (mem_rest.mp hy) (H.pair x hx y hy hxy)
  · refine (abs_inter_le H.dep y z).trans ?_
    rw [ey, sum_singleton]
    exact hL.last hG hn hc hxy.symm (mem_rest.mp hy) (mem_rest.mp hx) (H.pair y hy x hx hxy.symm)
  · have : 4 * (2 * (2 * (152064 * (t : ℝ) / k) + 16 * (2 * t + 2 : ℕ) / k) + 152064 * t / k)
        = (3041280 * t + 128 * (2 * t + 2)) / k := by
      push_cast; ring
    rw [this]
    refine div_le_div_of_nonneg_right ?_ hk0.le
    unfold topC
    linarith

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

/-- A segment between two admissible matrices. -/
theorem Adm.segment {M M' : Fin k → Fin k → ℝ} (h : Adm k M) (h' : Adm k M') {ε : ℝ} (h0 : 0 ≤ ε)
    (h1 : ε ≤ 1) : Adm k fun i j => (1 - ε) * M i j + ε * M' i j := by
  have h2 : 0 ≤ 1 - ε := by linarith
  have hd : ∀ i j, |(1 - ε) * M i j + ε * M' i j - 1| ≤ (1 - ε) * |M i j - 1| + ε * |M' i j - 1| :=
    fun i j => by
      have : (1 - ε) * M i j + ε * M' i j - 1 = (1 - ε) * (M i j - 1) + ε * (M' i j - 1) := by ring
      rw [this]
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg h2, abs_of_nonneg h0]
  refine ⟨fun i j => add_nonneg (mul_nonneg h2 (h.nonneg i j)) (mul_nonneg h0 (h'.nonneg i j)),
    fun i j => ?_, fun i => ?_, fun j => ?_, fun i => ?_, fun j => ?_⟩
  · have e1 := mul_le_mul_of_nonneg_left (h.le i j) h2
    have e2 := mul_le_mul_of_nonneg_left (h'.le i j) h0
    linarith
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, h.row, h'.row]; ring
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, h.col, h'.col]; ring
  · refine (sum_le_sum fun j _ => hd i j).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have e1 := mul_le_mul_of_nonneg_left (h.row_dev i) h2
    have e2 := mul_le_mul_of_nonneg_left (h'.row_dev i) h0
    linarith
  · refine (sum_le_sum fun i _ => hd i j).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have e1 := mul_le_mul_of_nonneg_left (h.col_dev j) h2
    have e2 := mul_le_mul_of_nonneg_left (h'.col_dev j) h0
    linarith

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

/-- **The edge estimate follows from the one for positive matrices.** -/
theorem edgeEstimate_of_pos {C : ℝ} (h : ∀ e ∈ E, ∃ B γ : ℝ, 0 < γ ∧
    ∀ (P : V × V → Fin k → Fin k → ℝ) (a : V → Fin k → ℝ), (∀ e ∈ E, Adm k (P e)) →
      (∀ e ∈ E, ∀ i j, 0 < P e i j) → Balanced E P a →
      (∀ v i, |a v i| ≤ B) ∧ γ ≤ Zf E P a ∧ CavityBound E P a e (C / k)) : EdgeEstimate E k C := by
  intro P hP e he
  obtain ⟨B, γ, hγ, hmain⟩ := h e he
  set κ := C / k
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

/-- **The edge estimate for graphs without a subdivision of `K₂,ₜ`.** -/
theorem edgeEstimate_of_not_top (hG : ¬ HasTopK2t G t) (hk : (336 * topC t) ^ 2 ≤ k)
    (hO : Orients G E) : EdgeEstimate E k (topC t) :=
  edgeEstimate_of_pos fun _ he => cavity_of_pos hG hk hO he

/-! ### The dichotomy -/

/-- The analytic hypothesis of `Topological.lean` holds. -/
theorem topEdgeEstimate : TopEdgeEstimate := fun t =>
  ⟨topC t, one_le_topC t, fun hG _ _ hk _ hO => edgeEstimate_of_not_top hG hk hO⟩

/-- **Graphs without a subdivision of `K₂,ₜ` are weighted `k`-ECC for all large `k`**, with a
threshold quadratic in `t`. -/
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
