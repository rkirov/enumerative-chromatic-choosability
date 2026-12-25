/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Conditional
import Outerplanar.Wecc.Dichotomy.Top.Quadratic
import Outerplanar.Wecc.Dichotomy.Top.Site

/-!
# The Gibbs law after averaging out some of the vertices

`State G E P a m F D γ`: the average of the Gibbs density over the coordinates in the list `m` is
`exp F` times the matrices of the edges between the remaining vertices, and the pair weights `pw 8 F i j` are
bounded by `48 / k * (R i j - e i j)`, with the recursion `R` of `Walks.lean`. The numbers `D` and `γ`
bound the change of the unary parts and the mean of `F`; they are only used to pass to a limit.

* `Law`: the part of `State` without the pair weights;
* `abs_inter_le`: the interaction at `u` is at most `k / 4` times the outgoing pair weight;
* `Law.density`: under a balanced law the normalised `exp (una F v)` is close to one;
* `Law.elim`, `State.elim`: one more vertex is averaged out.

## Provenance

`Outerplanar/Wecc/QuadraticTopological.md`, §§2–5 (Codex); the bounds of the pair weights are used in the
form of `Quadratic.lean`. Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k] {G : SimpleGraph V}
  {E : Finset (V × V)} {P : V × V → Fin k → Fin k → ℝ} {a : V → Fin k → ℝ}

/-- The matrix of the edge `v j`, read from `v`. -/
def mat (E : Finset (V × V)) (P : V × V → Fin k → Fin k → ℝ) (v j : V) : Fin k → Fin k → ℝ :=
  if (v, j) ∈ E then P (v, j) else fun i c => P (j, v) c i

theorem Adm.swap {M : Fin k → Fin k → ℝ} (h : Adm k M) : Adm k fun i j => M j i :=
  ⟨fun i j => h.nonneg j i, fun i j => h.le j i, h.col, h.row, h.col_dev, h.row_dev⟩

theorem mat_adm (hO : Orients G E) (hP : ∀ e ∈ E, Adm k (P e)) {v j : V} (h : G.Adj v j) :
    Adm k (mat E P v j) := by
  unfold mat
  split_ifs with h'
  · exact hP _ h'
  · exact (hP _ (((hO.adj v j).mp h).resolve_left h')).swap

/-- The edges inside `S`. -/
def edgesIn (E : Finset (V × V)) (S : Finset V) : Finset (V × V) :=
  E.filter fun e => e.1 ∈ S ∧ e.2 ∈ S

open Classical in
/-- The neighbours of `v` in `S`. -/
noncomputable def nbIn (G : SimpleGraph V) (S : Finset V) (v : V) : Finset V :=
  (S.erase v).filter fun j => G.Adj v j

theorem mem_nbIn {S : Finset V} {v j : V} : j ∈ nbIn G S v ↔ (j ≠ v ∧ j ∈ S) ∧ G.Adj v j := by
  simp [nbIn]

theorem edgesIn_split (hO : Orients G E) (P : V × V → Fin k → Fin k → ℝ) {S : Finset V} {v : V}
    (hv : v ∈ S) (x : V → Fin k) : edgeProd (edgesIn E S) P x
      = (∏ j ∈ nbIn G S v, mat E P v j (x v) (x j)) * edgeProd (edgesIn E (S.erase v)) P x := by
  unfold edgeProd
  rw [← prod_filter_mul_prod_filter_not (edgesIn E S) (fun e => e.1 = v ∨ e.2 = v)]
  congr 1
  · refine prod_nbij' (fun e => if e.1 = v then e.2 else e.1)
      (fun j => if (v, j) ∈ E then (v, j) else (j, v)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨p, q⟩ he
      simp only [edgesIn, mem_filter] at he
      obtain ⟨⟨he, hp, hq⟩, h⟩ := he
      have hne : p ≠ q := hO.ne he
      have hadj : G.Adj p q := (hO.adj p q).mpr (Or.inl he)
      by_cases h1 : p = v
      · subst h1
        simp only [ite_true]
        exact mem_nbIn.mpr ⟨⟨hne.symm, hq⟩, hadj⟩
      · obtain rfl := h.resolve_left h1
        simp only [h1, ite_false]
        exact mem_nbIn.mpr ⟨⟨hne, hp⟩, hadj.symm⟩
    · intro j hj
      obtain ⟨⟨h1, h2⟩, h3⟩ := mem_nbIn.mp hj
      split_ifs with h
      · simp [edgesIn, h, hv, h2]
      · simp [edgesIn, ((hO.adj v j).mp h3).resolve_left h, hv, h2]
    · rintro ⟨p, q⟩ he
      simp only [edgesIn, mem_filter] at he
      obtain ⟨⟨he, hp, hq⟩, h⟩ := he
      by_cases h1 : p = v
      · subst h1; simp [he]
      · obtain rfl := h.resolve_left h1
        simp [h1, hO.asymm _ _ he]
    · intro j hj
      obtain ⟨⟨h1, h2⟩, h3⟩ := mem_nbIn.mp hj
      by_cases h : (v, j) ∈ E
      · simp [h]
      · simp [h, h1]
    · rintro ⟨p, q⟩ he
      simp only [edgesIn, mem_filter] at he
      obtain ⟨⟨he, hp, hq⟩, h⟩ := he
      by_cases h1 : p = v
      · subst h1; simp [mat, he]
      · obtain rfl := h.resolve_left h1
        simp [mat, h1, hO.asymm _ _ he]
  · refine prod_congr ?_ fun _ _ => rfl
    ext e
    simp only [edgesIn, mem_filter, mem_erase, not_or]
    tauto

/-! ### The interaction and the unary parts -/

theorem nm_pair_scale (Λ : ℕ) [NeZero Λ] (F : (V → Fin k) → ℝ) {u v : V} (huv : u ≠ v) :
    nm ∅ {u, v} F ≤ pw Λ F u v / Λ := by
  have hΛ : (0 : ℝ) < Λ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Λ)
  have h1 : arr Λ ∅ F {u, v} ≤ wt₂ (arr Λ ∅ F) u v := by
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun T => arr Λ ∅ F T * (memb u T * memb v T))
      (fun T _ => mul_nonneg (arr_nonneg _ _ _) (mul_nonneg (memb_nonneg _ _) (memb_nonneg _ _)))
      (mem_univ {u, v}))
    simp [memb]
  rw [arr_empty_left, card_pair huv] at h1
  rw [pw, div_div, le_div_iff₀ (mul_pos hΛ hΛ)]
  linarith

theorem nm_pair_le (F : (V → Fin k) → ℝ) {u v : V} (huv : u ≠ v) : nm ∅ {u, v} F ≤ pw 8 F u v / 8 :=
  nm_pair_scale 8 F huv

/-- **The interaction at `u`.** -/
theorem abs_inter_le {S : Finset V} {F : (V → Fin k) → ℝ} (hF : Dep S F) (u : V) (x : V → Fin k) :
    |inter u F x| ≤ (k : ℝ) / 4 * ∑ w ∈ S.erase u, pw 8 F u w := by
  have h1 := Quadratic.interaction_bound (fun a x => F (Function.update x u a)) (pw 8 F u)
    (univ.erase u) (fun a x y h => congrArg F (funext fun v => by
      by_cases hv : v = u
      · subst hv; simp
      · simp [hv, h v (mem_erase.mpr ⟨hv, mem_univ _⟩)])) (fun a b v hv x => ?_) (x u) x
  · have h2 : ∑ w ∈ univ.erase u, pw 8 F u w = ∑ w ∈ S.erase u, pw 8 F u w := by
      refine (sum_subset (erase_subset_erase u (subset_univ S)) fun w hw hwS => ?_).symm
      exact pw_eq_zero hF fun h => hwS (mem_erase.mpr ⟨ne_of_mem_erase hw, h⟩)
    rw [h2, Function.update_eq_self, expect_sub_distrib, ← expect_update] at h1
    exact h1
  · have huv : u ≠ v := (ne_of_mem_erase hv).symm
    refine le_trans ?_ (nm_pair_le F huv)
    let w₀ : V × Bool → Fin k := fun e => if e.2 = true then b else a
    have h3 : ∀ i j, |F (Function.update (Function.update x v i) u a)
          - F (Function.update (Function.update x v i) u b)
          - (F (Function.update (Function.update x v j) u a)
            - F (Function.update (Function.update x v j) u b))|
        ≤ mx ∅ {u, v} F (Function.update (Function.update w₀ (v, false) i) (v, true) j) := by
      intro i j
      have e : dif {u, v} F (Function.update (Function.update x v i) u a)
          (Function.update (Function.update x v j) u b)
          = F (Function.update (Function.update x v i) u a)
          - F (Function.update (Function.update x v i) u b)
          - (F (Function.update (Function.update x v j) u a)
            - F (Function.update (Function.update x v j) u b)) := by
        have c : ∀ (c d : Fin k), Function.update (Function.update (Function.update x v i) u c) v d
            = Function.update (Function.update x v d) u c := fun c d => by
          rw [Function.update_comm huv, Function.update_idem]
        have e1 : ∀ z y : V → Fin k, dif {v} F z y = F z - F (Function.update z v (y v)) := fun z y => by
          have := dif_insert (notMem_empty v) F z y
          rwa [insert_empty_eq, dif_empty, dif_empty] at this
        rw [dif_insert (by simpa using huv), e1, e1, Function.update_self,
          Function.update_of_ne huv.symm, Function.update_self, Function.update_idem, c, c]
        ring
      rw [← e]
      refine abs_dif_le_mx (fun w hw => ?_) fun w hw => ?_
      · rcases (by simpa using hw : w = u ∨ w = v) with rfl | rfl
        · simp [huv, w₀]
        · simp [huv.symm]
      · rcases (by simpa using hw : w = u ∨ w = v) with rfl | rfl
        · simp [huv, w₀]
        · simp [huv.symm]
    refine (expect_le_expect fun i _ => expect_le_expect fun j _ => h3 i j).trans ?_
    have h4 : (𝔼 i, 𝔼 j, mx ∅ {u, v} F
        (Function.update (Function.update w₀ (v, false) i) (v, true) j))
        = condE (univ.erase (v, false) ∩ univ.erase (v, true)) (mx ∅ {u, v} F) w₀ := by
      rw [← condE_condE, condE_erase]
      exact expect_congr rfl fun i _ => (condE_erase _ _ _).symm
    rw [h4, (dep_mx ∅ {u, v} F).condE_eq_inter]
    refine condE_le_nm (o := some u) (fun e he => ?_) w₀
    rw [mem_blk]
    obtain ⟨⟨h5, h6⟩, h7⟩ : (e ≠ (v, false) ∧ e ≠ (v, true)) ∧ (e.1 = u ∨ e.1 = v) := by
      simpa [mem_keep, and_assoc] using he
    rcases h7 with h7 | h7
    · rw [h7]
    · exfalso
      obtain ⟨e1, e2⟩ := e
      obtain rfl : e1 = v := h7
      cases e2
      · exact h5 rfl
      · exact h6 rfl

theorem una_add_const (F : (V → Fin k) → ℝ) (g : (V → Fin k) → ℝ) (c : ℝ) (v : V) (i : Fin k) :
    una (fun x => F x + (c + g x)) v i = una F v i + una g v i := by
  simp only [una, expect_add_distrib, Fintype.expect_const]; ring

theorem abs_una_le {g : (V → Fin k) → ℝ} {c : ℝ} (h : ∀ x, |g x| ≤ c) (v : V) (i : Fin k) :
    |una g v i| ≤ 2 * c := by
  have h1 : ∀ f : (V → Fin k) → ℝ, (∀ x, |f x| ≤ c) → |𝔼 x, f x| ≤ c := fun f hf =>
    (abs_expect_le _ _).trans ((expect_le_expect fun x _ => hf x).trans
      (le_of_eq (Fintype.expect_const _)))
  refine (abs_sub _ _).trans ?_
  linarith [h1 _ fun x => h (Function.update x v i), h1 _ h]

theorem una_eu {u v : V} (huv : v ≠ u) (F : (V → Fin k) → ℝ) (i : Fin k) :
    una (eu u F) v i = una F v i := by
  rw [una, una, expect_eu, expect_update u fun x => F (Function.update x v i)]
  congr 1
  refine expect_congr rfl fun x _ => expect_congr rfl fun j _ => ?_
  rw [Function.update_comm huv]

/-- A function of one coordinate. -/
theorem Dep.eq_una {f : (V → Fin k) → ℝ} {v : V} (h : Dep {v} f) (x : V → Fin k) :
    f x = (𝔼 y, f y) + una f v (x v) := by
  have : ∀ y, f (Function.update y v (x v)) = f x := fun y => h _ _ fun w hw => by
    rw [mem_singleton.mp hw, Function.update_self]
  rw [una]
  simp only [this, Fintype.expect_const]
  ring

/-- The normalised unary density. -/
noncomputable def den (b : V → Fin k → ℝ) (v : V) (i : Fin k) : ℝ :=
  Real.exp (b v i) / 𝔼 j, Real.exp (b v j)

omit [Fintype V] [DecidableEq V] in
theorem mean_pos (b : V → Fin k → ℝ) (v : V) : 0 < 𝔼 j, Real.exp (b v j) :=
  expect_pos (fun _ _ => Real.exp_pos _) univ_nonempty

omit [Fintype V] [DecidableEq V] in
theorem den_pos (b : V → Fin k → ℝ) (v : V) (i : Fin k) : 0 < den b v i :=
  div_pos (Real.exp_pos _) (mean_pos b v)

omit [Fintype V] [DecidableEq V] in
theorem den_avg (b : V → Fin k → ℝ) (v : V) : 𝔼 i, den b v i = 1 := by
  unfold den
  rw [← expect_div, div_self (mean_pos b v).ne']

theorem one_le_mean (F : (V → Fin k) → ℝ) (v : V) : 1 ≤ 𝔼 j, Real.exp (una F v j) := by
  have h := expect_le_expect fun j (_ : j ∈ (univ : Finset (Fin k))) => Real.add_one_le_exp (una F v j)
  rwa [expect_add_distrib, una_avg, Fintype.expect_const, zero_add] at h

/-- The exponential of a function at a site. -/
theorem exp_split (F : (V → Fin k) → ℝ) (u : V) (x : V → Fin k) : Real.exp (F x)
    = Real.exp (eu u F x) * (𝔼 j, Real.exp (una F u j)) * (den (una F) u (x u) * Real.exp (inter u F x)) := by
  have h : F x = eu u F x + una F u (x u) + inter u F x := by unfold inter; ring
  have hA := (mean_pos (una F) u).ne'
  conv_lhs => rw [h, Real.exp_add, Real.exp_add]
  rw [den]
  field_simp

/-- The function after averaging out `u`. -/
noncomputable def nxt (u : V) (F : (V → Fin k) → ℝ) (M : V → Fin k → Fin k → ℝ) (N : Finset V)
    (x : V → Fin k) : ℝ :=
  eu u F x + (Real.log (𝔼 j, Real.exp (una F u j)) + Real.log (site u (den (una F) u) (fac u F M N) x))

/-! ### The states -/

/-- The law after averaging out the vertices in the list `m`. -/
structure Law (E : Finset (V × V)) (P : V × V → Fin k → Fin k → ℝ)
    (a : V → Fin k → ℝ) (m : List V) (F : (V → Fin k) → ℝ) (D γ : ℝ) : Prop where
  dep : Dep (rest m) F
  low : -γ ≤ 𝔼 x, F x
  drift : ∀ v ∈ rest m, ∀ i, |una F v i - a v i| ≤ D
  repr : ∀ x, condE (rest m) (gibbs E P a) x = Real.exp (F x) * edgeProd (edgesIn E (rest m)) P x

/-- The law together with the bounds of the pair weights. -/
structure State (G : SimpleGraph V) (E : Finset (V × V)) (P : V × V → Fin k → Fin k → ℝ)
    (a : V → Fin k → ℝ) (m : List V) (F : (V → Fin k) → ℝ) (D γ : ℝ) : Prop
    extends Law E P a m F D γ where
  pair : ∀ i ∈ rest m, ∀ j ∈ rest m, i ≠ j →
    pw 8 F i j ≤ Quadratic.rate k * (R G (Quadratic.step k) univ m i j - adjR G i j)

theorem field_update (a : V → Fin k → ℝ) (x : V → Fin k) (v : V) (i : Fin k) :
    field a (Function.update x v i) = field a x - a v (x v) + a v i := by
  rw [field, field, ← add_sum_erase univ _ (mem_univ v),
    ← add_sum_erase univ (fun w => a w (x w)) (mem_univ v), Function.update_self]
  have : ∑ w ∈ univ.erase v, a w (Function.update x v i w) = ∑ w ∈ univ.erase v, a w (x w) :=
    sum_congr rfl fun w hw => by rw [Function.update_of_ne (ne_of_mem_erase hw)]
  rw [this]; ring

/-- The initial law. -/
theorem Law.init (ha : ∀ v, ∑ i, a v i = 0) : Law E P a [] (field a) 0 0 := by
  have h1 : rest ([] : List V) = univ := by ext v; simp [mem_rest]
  have hv : ∀ v, 𝔼 x : V → Fin k, a v (x v) = 0 := fun v => by
    rw [expect_coord v (a v), expect_eq_zero_of_sum (ha v)]
  have h0 : 𝔼 x : V → Fin k, field a x = 0 := by
    unfold field
    rw [expect_sum_comm]
    exact sum_eq_zero fun v _ => hv v
  refine ⟨by rw [h1]; exact fun x y h => by rw [funext fun v => h v (mem_univ v)], by rw [h0]; simp,
    fun v _ i => ?_, fun x => ?_⟩
  · have : una (field a) v i = a v i := by
      rw [una]
      simp only [field_update]
      rw [expect_add_distrib, expect_sub_distrib, h0, hv, Fintype.expect_const]; ring
    rw [this, sub_self, abs_zero]
  · rw [h1, condE_univ, gibbs]
    simp [edgesIn]

/-- A sum of functions of one coordinate has no mixed differences. -/
theorem nm_field {i j : V} (hij : i ≠ j) {B : Finset V} (hi : i ∈ B) (hj : j ∈ B) :
    nm ∅ B (field a) = 0 := by
  refine le_antisymm (nm_le_of_mx fun w => mx_le fun x y _ _ => ?_) nm_nonneg
  have : dif B (field a) x y = ∑ v, dif B (fun x : V → Fin k => a v (x v)) x y :=
    dif_sum univ fun v (x : V → Fin k) => a v (x v)
  rw [this, sum_eq_zero, abs_zero]
  intro v _
  have hd := dep_coord (mem_singleton_self v) (a v)
  rcases eq_or_ne i v with rfl | hne
  · exact dif_eq_zero hd hj (by simpa using hij.symm)
  · exact dif_eq_zero hd hi (by simpa using hne)

theorem pw_field {Λ : ℕ} {i j : V} (hij : i ≠ j) : pw Λ (field a) i j = 0 := by
  rw [pw, wt₂, sum_eq_zero, zero_div]
  intro B _
  by_cases h : i ∈ B ∧ j ∈ B
  · rw [arr_empty_left, nm_field hij h.1 h.2]; ring
  · rw [not_and_or] at h
    rcases h with h | h <;> simp [memb, h]

/-- The initial state. -/
theorem State.init (ha : ∀ v, ∑ i, a v i = 0) : State G E P a [] (field a) 0 0 := by
  refine ⟨Law.init ha, fun i _ j _ hij => ?_⟩
  rw [pw_field hij]
  change 0 ≤ _ * (adjR G i j - adjR G i j)
  rw [sub_self, mul_zero]

variable {m : List V} {F : (V → Fin k) → ℝ} {D γ b : ℝ} {q t : ℕ}

namespace Law

/-- **Balance makes the unary densities close to one.** -/
theorem density (H : Law E P a m F D γ) (hO : Orients G E) (hP : ∀ e ∈ E, Adm k (P e))
    (hP0 : ∀ e ∈ E, ∀ i j, 0 < P e i j) (ha : Balanced E P a) {v : V} (hv : v ∈ rest m)
    (hq : (nbIn G (rest m) v).card ≤ q) (hqk : 48 * (q : ℝ) ≤ k)
    (hb : ∀ x, |inter v F x| ≤ b) (hb1 : b ≤ 1 / 8) (i : Fin k) :
    |Real.log (den (una F) v i)| ≤ 2 * b + 16 * q / k := by
  have hA := mean_pos (una F) v
  set r : (V → Fin k) → ℝ := fun x => Real.exp (eu v F x) * (𝔼 j, Real.exp (una F v j))
    * edgeProd (edgesIn E ((rest m).erase v)) P x with hr
  have key : ∀ x, den (una F) v (x v)
      * (Real.exp (inter v F x) * ∏ j ∈ nbIn G (rest m) v, mat E P v j (x v) (x j)) * r x
      = condE (rest m) (gibbs E P a) x := by
    intro x
    rw [H.repr, edgesIn_split hO P hv, exp_split F v x, hr]
    ring
  have hmarg : ∀ w ∈ rest m, ∀ φ : Fin k → ℝ,
      𝔼 x, den (una F) v (x v)
        * (Real.exp (inter v F x) * ∏ j ∈ nbIn G (rest m) v, mat E P v j (x v) (x j)) * r x * φ (x w)
        = Zf E P a * 𝔼 i, φ i := by
    intro w hw φ
    simp only [key]
    rw [← ha.unif w φ]
    simp only [mul_comm _ (φ _)]
    exact ((dep_coord hw φ).expect_mul _).symm
  have hrd : Dep (univ.erase v) r := by
    refine (((dep_eu v F).map Real.exp).mul (dep_const _ _)).mul (dep_edgeProd (fun e he => ?_) P)
    obtain ⟨-, h1, h2⟩ := mem_filter.mp he
    exact ⟨mem_erase.mpr ⟨(mem_erase.mp h1).1, mem_univ _⟩,
      mem_erase.mpr ⟨(mem_erase.mp h2).1, mem_univ _⟩⟩
  exact density_bounds (s := den (una F) v) (h := inter v F) (M := mat E P v) (N := nbIn G (rest m) v)
    (v := v) (r := r) (b := b) (q := q) (Z := Zf E P a)
    (fun x => mul_pos (mul_pos (Real.exp_pos _) hA)
      (prod_pos fun e he => hP0 e (mem_filter.mp he).1 _ _)) hrd (den_pos _ v) (den_avg _ v)
    hb (fun j hj => mat_adm hO hP (mem_nbIn.mp hj).2)
    (fun h => (mem_nbIn.mp h).1.1 rfl) hq ha.pos hb1 hqk (hmarg v hv)
    (fun j hj => hmarg j (mem_nbIn.mp hj).1.2) i

/-- **One elimination step**, if the average at the site is close to one. -/
theorem elim {u : V} (H : Law E P a m F D γ) (hO : Orients G E) (hu : u ∈ rest m)
    (hh : ∀ x, |site u (den (una F) u) (fac u F (mat E P u) (nbIn G (rest m) u)) x + -1| ≤ 1 / 16) :
    Law E P a (u :: m) (nxt u F (mat E P u) (nbIn G (rest m) u)) (D + 2) (γ + 1) := by
  unfold nxt
  set N := nbIn G (rest m) u with hN
  set A := 𝔼 j, Real.exp (una F u j) with hA
  have hA1 : 1 ≤ A := one_le_mean F u
  set I := site u (den (una F) u) (fac u F (mat E P u) N) with hI
  have hIp : ∀ x, 1 / 2 ≤ I x := fun x => by have := (abs_le.mp (hh x)).1; linarith
  have hlog : ∀ x, |Real.log (I x)| ≤ 1 := fun x => by
    refine (abs_log_le_two_mul (hIp x)).trans ?_
    have := hh x
    rw [← sub_eq_add_neg] at this
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rest_cons]
    refine H.dep.eu.add ((dep_const _ _).add (Dep.map ?_ Real.log))
    intro x y h
    refine expect_congr rfl fun i _ => ?_
    congr 1
    have h1 : ∀ v ∈ rest m, Function.update x u i v = Function.update y u i v := fun v hv => by
      by_cases hvu : v = u
      · subst hvu; simp
      · simp [hvu, h v (mem_erase.mpr ⟨hvu, hv⟩)]
    have h2 : eu u F (Function.update x u i) = eu u F (Function.update y u i) :=
      H.dep.eu _ _ fun v hv => h1 v (mem_of_mem_erase hv)
    rw [fac, fac, inter, inter, h2, H.dep _ _ h1, Function.update_self, Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [h1 j (mem_nbIn.mp hj).1.2]
  · rw [expect_add_distrib, expect_add_distrib, expect_eu, Fintype.expect_const]
    have h1 : -1 ≤ 𝔼 x, Real.log (I x) := by
      have := expect_le_expect fun x (_ : x ∈ (univ : Finset (V → Fin k))) => (abs_le.mp (hlog x)).1
      rwa [Fintype.expect_const] at this
    linarith [H.low, Real.log_nonneg hA1]
  · intro v hv i
    rw [rest_cons] at hv
    obtain ⟨hvu, hv⟩ := mem_erase.mp hv
    rw [una_add_const, una_eu hvu]
    have h1 := H.drift v hv i
    have h2 := abs_una_le hlog v i
    have : una F v i + una (fun x => Real.log (I x)) v i - a v i
        = (una F v i - a v i) + una (fun x => Real.log (I x)) v i := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    linarith
  · intro x
    have hE : rest (u :: m) = (univ.erase u) ∩ rest m := by
      rw [rest_cons]; ext w; simp [mem_erase]
    have h1 : condE (rest (u :: m)) (gibbs E P a) x
        = 𝔼 i, condE (rest m) (gibbs E P a) (Function.update x u i) := by
      rw [hE, ← condE_condE, condE_erase]
    have hep : ∀ i, edgeProd (edgesIn E ((rest m).erase u)) P (Function.update x u i)
        = edgeProd (edgesIn E ((rest m).erase u)) P x := fun i =>
      dep_edgeProd (S := (rest m).erase u) (fun e he => (mem_filter.mp he).2) P _ _ fun w hw =>
        Function.update_of_ne (ne_of_mem_erase hw) _ _
    have heu : ∀ i, eu u F (Function.update x u i) = eu u F x := fun i =>
      dep_eu u F _ _ fun w hw => Function.update_of_ne (ne_of_mem_erase hw) _ _
    have h2 : ∀ i, condE (rest m) (gibbs E P a) (Function.update x u i)
        = Real.exp (eu u F x) * A * edgeProd (edgesIn E ((rest m).erase u)) P x
          * (den (una F) u i * fac u F (mat E P u) N (Function.update x u i)) := by
      intro i
      rw [H.repr, edgesIn_split hO P hu, exp_split F u, hep, heu, fac, Function.update_self]
      ring
    simp only [h1, h2]
    rw [← mul_expect, rest_cons, Real.exp_add, Real.exp_add, Real.exp_log (by linarith),
      Real.exp_log (by linarith [hIp x])]
    change _ * I x = _
    ring

end Law

namespace State

/-- The hypotheses of `Site` at the next vertex. -/
theorem toSite (H : State G E P a m F D γ) (hO : Orients G E) (hP : ∀ e ∈ E, Adm k (P e))
    (hP0 : ∀ e ∈ E, ∀ i j, 0 < P e i j) (ha : Balanced E P a) {v : V} (hv : v ∈ rest m)
    (hq : (nbIn G (rest m) v).card ≤ q) (hqk : 48 * (q : ℝ) ≤ k)
    (hb : ∀ x, |inter v F x| ≤ b) (hb1 : b ≤ 1 / 128)
    (hout : ∑ w ∈ (rest m).erase v, pw 8 F v w + 48 / k * q ≤ 1 / 128) :
    (∀ i, |Real.log (den (una F) v i)| ≤ 1 / 2) ∧
      Site v F (mat E P v) (nbIn G (rest m) v) (den (una F) v) q b := by
  have hk : (0 : ℝ) < k := k_pos
  have hqk' : 16 * (q : ℝ) / k ≤ 1 / 3 := by rw [div_le_iff₀ hk]; linarith
  have hden : ∀ i, |Real.log (den (una F) v i)| ≤ 1 / 2 := fun i =>
    (H.density hO hP hP0 ha hv hq hqk hb (by linarith) i).trans (by linarith)
  have hs : ∀ i, den (una F) v i ≤ 2 := fun i => by
    have h2 := (abs_le.mp (hden i)).2
    rw [Real.log_le_iff_le_exp (den_pos _ _ _)] at h2
    have h3 := Real.abs_exp_sub_one_sub_id_le (x := 1 / 2) (by norm_num [abs_of_pos])
    have h4 := (abs_le.mp h3).2
    norm_num at h4 h2 ⊢
    linarith
  have hsum : ∑ i, pwu 8 v F i = ∑ w ∈ (rest m).erase v, pw 8 F v w := by
    rw [← sum_subset (subset_univ ((rest m).erase v))]
    · exact sum_congr rfl fun w hw => ite_eq_right (ne_of_mem_erase hw)
    · intro w _ hw
      unfold pwu
      split_ifs with h
      · rfl
      · exact pw_eq_zero H.dep fun h' => hw (mem_erase.mpr ⟨h, h'⟩)
  exact ⟨hden, hb, hb1, by rw [hsum]; exact hout, fun j hj => mat_adm hO hP (mem_nbIn.mp hj).2,
    fun h => (mem_nbIn.mp h).1.1 rfl, hq, fun i => (den_pos _ _ i).le, hs, den_avg _ v⟩

/-- The pair weight at `u w`, with the matrix. -/
theorem single_le (H : State G E P a m F D γ) {u w : V} (hu : u ∈ rest m) (hw : w ∈ rest m)
    (hwu : w ≠ u) : pwu 8 u F w + (if w ∈ nbIn G (rest m) u then (48 / k : ℝ) else 0)
      ≤ Quadratic.rate k * R G (Quadratic.step k) univ m u w := by
  have h1 := H.pair u hu w hw hwu.symm
  have h2 : (if w ∈ nbIn G (rest m) u then (48 / k : ℝ) else 0) = Quadratic.rate k * adjR G u w := by
    have : w ∈ nbIn G (rest m) u ↔ G.Adj u w := by
      rw [mem_nbIn]; exact ⟨fun h => h.2, fun h => ⟨⟨hwu, hw⟩, h⟩⟩
    unfold adjR
    by_cases h : G.Adj u w
    · rw [ite_eq_left (this.mpr h), ite_eq_left h, mul_one, Quadratic.rate]
    · rw [ite_eq_right fun h' => h (this.mp h'), ite_eq_right h, mul_zero]
  rw [h2, pwu, ite_eq_right hwu]
  linarith

/-- **One elimination step.** -/
theorem elim {u : V} (H : State G E P a m F D γ) (hO : Orients G E) (hu : u ∈ rest m)
    (hS : Site u F (mat E P u) (nbIn G (rest m) u) (den (una F) u) q b) :
    State G E P a (u :: m) (nxt u F (mat E P u) (nbIn G (rest m) u)) (D + 2) (γ + 1) := by
  refine ⟨H.toLaw.elim hO hu hS.abs_sub_one_le, fun i hi j hj hij => ?_⟩
  unfold nxt
  set N := nbIn G (rest m) u with hN
  set A := 𝔼 j, Real.exp (una F u j) with hA
  set I := site u (den (una F) u) (fac u F (mat E P u) N) with hI
  have e1 : ∀ x, 1 + (I x + -1) = I x := fun x => by ring
  rw [rest_cons] at hi hj
  obtain ⟨hiu, hiS⟩ := mem_erase.mp hi
  obtain ⟨hju, hjS⟩ := mem_erase.mp hj
  have hAle := fun w hw hwu => H.single_le (w := w) hu hw hwu
  refine Quadratic.pair_update (W := pw 8 F i j) (L := pw₃ 8 u F i j) (arr_nonneg ∅ fun x => I x + -1)
    hS.wt₀_le (hS.wt₁_le i) (hS.wt₁_le j) (hS.wt₂_le hij) (H.pair i hiS j hjS hij) ?_
    (hAle j hjS hju) ?_
  · rw [R_comm]; exact hAle i hiS hiu
  · have h1 : wt₂ (arr 8 ∅ fun x => eu u F x + (Real.log A + Real.log (I x))) i j
        ≤ wt₂ (arr 8 ∅ (eu u F)) i j + (0 + wt₂ (arr 8 ∅ fun x => Real.log (I x)) i j) := by
      rw [← wt₂_arr_const (R := ∅) (V := V) (k := k) (Real.log A) i j, ← wt₂_add, ← wt₂_add]
      exact wt₂_mono (fun T => (arr_add _ _ T).trans (add_le_add_right (arr_add _ _ T) _)) i j
    have h2 := wt₂_arr_log hS.wt₀_le i j
    simp only [← hI, e1] at h2
    have h3 := pw_eu (Λ := 8) (F := F) (u := u) i j
    unfold pw at h3 ⊢
    linarith

end State

end Outerplanar.Wecc.Dichotomy
