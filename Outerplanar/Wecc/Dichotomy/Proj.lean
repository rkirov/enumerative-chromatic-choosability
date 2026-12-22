/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Gibbs

/-!
# Functions of a subset of the coordinates and the projection to high-order terms

* `Dep S g`: the value `g x` depends only on the coordinates of `x` in `S`.
* `pstar S f`: the projection `P*_S f` of §3.2, the conditional average given `S` without its
  constant and single-coordinate terms. The main facts are `pstar_condE`
  (`P*_S E[f | T] = P*_{S ∩ T} f`), `pstar_pstar` (`P*_S P*_T f = P*_{S ∩ T} f`),
  `pstar_eq_zero` (it vanishes if `S` has at most one element), `condE_singleton_pstar`, and the
  bound `abs_pstar_le`.
* `Unary f`: `f` is a constant plus centred functions of single coordinates. If `f` depends on `S`
  only, then `f - pstar S f` is unary (`Dep.unary_sub_pstar`).

## Provenance

`Outerplanar/Wecc/MinorDichotomy.md`, §3.2, refereed in
`ai_research_notes/REFEREE_MINOR_DICHOTOMY.md`. The projection keeps the terms of order at least two
of the Efron–Stein (Hoeffding) decomposition. Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k]

/-! ### Functions of a subset of the coordinates -/

/-- `g` depends only on the coordinates in `S`. -/
def Dep (S : Finset V) (g : (V → Fin k) → ℝ) : Prop :=
  ∀ x y, (∀ v ∈ S, x v = y v) → g x = g y

variable {S T : Finset V} {f g : (V → Fin k) → ℝ}

theorem Dep.mono (h : Dep S g) (hST : S ⊆ T) : Dep T g :=
  fun x y hxy => h x y fun v hv => hxy v (hST hv)

theorem dep_const (S : Finset V) (c : ℝ) : Dep S fun _ : V → Fin k => c := fun _ _ _ => rfl

theorem Dep.map (h : Dep S g) (φ : ℝ → ℝ) : Dep S fun x => φ (g x) :=
  fun x y hxy => congrArg φ (h x y hxy)

theorem Dep.map₂ (hf : Dep S f) (hg : Dep S g) (φ : ℝ → ℝ → ℝ) : Dep S fun x => φ (f x) (g x) :=
  fun x y hxy => congrArg₂ φ (hf x y hxy) (hg x y hxy)

theorem Dep.add (hf : Dep S f) (hg : Dep S g) : Dep S fun x => f x + g x := hf.map₂ hg (· + ·)

theorem Dep.sub (hf : Dep S f) (hg : Dep S g) : Dep S fun x => f x - g x := hf.map₂ hg (· - ·)

theorem Dep.mul (hf : Dep S f) (hg : Dep S g) : Dep S fun x => f x * g x := hf.map₂ hg (· * ·)

theorem Dep.div (hf : Dep S f) (hg : Dep S g) : Dep S fun x => f x / g x := hf.map₂ hg (· / ·)

theorem Dep.sum {ι : Type} {s : Finset ι} {F : ι → (V → Fin k) → ℝ}
    (h : ∀ i ∈ s, Dep S (F i)) : Dep S fun x => ∑ i ∈ s, F i x :=
  fun x y hxy => Finset.sum_congr rfl fun i hi => h i hi x y hxy

theorem Dep.prod {ι : Type} {s : Finset ι} {F : ι → (V → Fin k) → ℝ}
    (h : ∀ i ∈ s, Dep S (F i)) : Dep S fun x => ∏ i ∈ s, F i x :=
  fun x y hxy => Finset.prod_congr rfl fun i hi => h i hi x y hxy

theorem dep_coord {v : V} (hv : v ∈ S) (u : Fin k → ℝ) : Dep S fun x : V → Fin k => u (x v) :=
  fun _ _ hxy => congrArg u (hxy v hv)

theorem dep_edgeProd {F : Finset (V × V)} (hF : ∀ e ∈ F, e.1 ∈ S ∧ e.2 ∈ S)
    (P : V × V → Fin k → Fin k → ℝ) : Dep S (edgeProd F P) :=
  Dep.prod fun e he x y hxy => by rw [hxy _ (hF e he).1, hxy _ (hF e he).2]

theorem dep_condE (S : Finset V) (f : (V → Fin k) → ℝ) : Dep S (condE S f) := by
  intro x y hxy
  refine Finset.expect_congr rfl fun z _ => congrArg f ?_
  funext v
  by_cases h : v ∈ S
  · simp [h, hxy v h]
  · simp [h]

theorem Dep.condE_eq (h : Dep S g) : condE S g = g := by
  funext x
  have : ∀ y, g (S.piecewise x y) = g x := fun y => h _ _ fun v hv => by simp [hv]
  simp only [condE, this]
  exact avg_const _

theorem Dep.condE_eq_inter (h : Dep T f) (S : Finset V) : condE S f = condE (S ∩ T) f := by
  rw [← condE_condE, h.condE_eq]

theorem Dep.condE_inter (h : Dep T f) (S : Finset V) : Dep (S ∩ T) (condE S f) := by
  rw [h.condE_eq_inter]; exact dep_condE _ _

/-- Functions of the pinned coordinates can be taken out of a conditional average. -/
theorem Dep.condE_mul (h : Dep S g) (f : (V → Fin k) → ℝ) (x : V → Fin k) :
    condE S (fun y => g y * f y) x = g x * condE S f x := by
  have : ∀ y, g (S.piecewise x y) = g x := fun y => h _ _ fun v hv => by simp [hv]
  simp only [condE, this, Finset.mul_expect]

theorem expect_condE (S : Finset V) (f : (V → Fin k) → ℝ) : 𝔼 x, condE S f x = 𝔼 x, f x := by
  have := congrFun (condE_condE ∅ S f) 0
  rwa [Finset.empty_inter, condE_empty, condE_empty] at this

/-- The tower rule against a function of the pinned coordinates. -/
theorem Dep.expect_mul (h : Dep S g) (f : (V → Fin k) → ℝ) :
    𝔼 x, g x * f x = 𝔼 x, g x * condE S f x := by
  rw [← expect_condE S fun y => g y * f y]
  exact Finset.expect_congr rfl fun x _ => h.condE_mul f x

/-- A function of the coordinates in `S` is independent of the coordinate `v ∉ S`. -/
theorem Dep.expect_mul_coord (h : Dep S g) {v : V} (hv : v ∉ S) (u : Fin k → ℝ) :
    𝔼 x, g x * u (x v) = (𝔼 x, g x) * 𝔼 i, u i := by
  rw [h.expect_mul, (dep_coord (Finset.mem_singleton_self v) u).condE_eq_inter,
    Finset.inter_singleton_of_notMem hv]
  simp only [condE_empty]
  rw [expect_coord v u, Finset.expect_mul]

theorem condE_sum {ι : Type} (S : Finset V) (s : Finset ι) (F : ι → (V → Fin k) → ℝ)
    (x : V → Fin k) : condE S (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, condE S (F i) x :=
  Finset.expect_sum_comm _ _ _

theorem abs_condE_le_of_bound {c : ℝ} (hf : ∀ x, |f x| ≤ c) (S : Finset V) (x : V → Fin k) :
    |condE S f x| ≤ c :=
  (abs_condE_le S f x).trans ((condE_mono hf x).trans (le_of_eq (condE_const S c x)))

/-! ### The projection -/

/-- The projection `P*_S`: the conditional average given `S`, without its constant and
single-coordinate terms. -/
noncomputable def pstar (S : Finset V) (f : (V → Fin k) → ℝ) (x : V → Fin k) : ℝ :=
  condE S f x - condE ∅ f x - ∑ v ∈ S, (condE {v} f x - condE ∅ f x)

theorem dep_pstar (S : Finset V) (f : (V → Fin k) → ℝ) : Dep S (pstar S f) := by
  refine ((dep_condE S f).sub ((dep_condE ∅ f).mono (Finset.empty_subset _))).sub ?_
  exact Dep.sum fun v hv => ((dep_condE {v} f).mono (Finset.singleton_subset_iff.mpr hv)).sub
    ((dep_condE ∅ f).mono (Finset.empty_subset _))

theorem pstar_sum {ι : Type} (S : Finset V) (s : Finset ι) (F : ι → (V → Fin k) → ℝ)
    (x : V → Fin k) : pstar S (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, pstar S (F i) x := by
  simp only [pstar, condE_sum, Finset.sum_sub_distrib]
  congr 1
  congr 1 <;> exact Finset.sum_comm

theorem pstar_add (S : Finset V) (f g : (V → Fin k) → ℝ) (x : V → Fin k) :
    pstar S (fun y => f y + g y) x = pstar S f x + pstar S g x := by
  simp only [pstar, condE_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

theorem pstar_sub (S : Finset V) (f g : (V → Fin k) → ℝ) (x : V → Fin k) :
    pstar S (fun y => f y - g y) x = pstar S f x - pstar S g x := by
  simp only [pstar, condE_sub, Finset.sum_sub_distrib]
  ring

theorem pstar_condE (S T : Finset V) (f : (V → Fin k) → ℝ) :
    pstar S (condE T f) = pstar (S ∩ T) f := by
  funext x
  have hs : ∑ v ∈ S, (condE ({v} ∩ T) f x - condE ∅ f x)
      = ∑ v ∈ S ∩ T, (condE {v} f x - condE ∅ f x) := by
    rw [← Finset.filter_mem_eq_inter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with h
    · rw [Finset.singleton_inter_of_mem h]
    · rw [Finset.singleton_inter_of_notMem h, sub_self]
  simp only [pstar, condE_condE, Finset.empty_inter]
  rw [hs]

theorem pstar_eq_zero (hS : S.card ≤ 1) (f : (V → Fin k) → ℝ) (x : V → Fin k) :
    pstar S f x = 0 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [pstar]
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hS hne.card_pos)
    simp [pstar]

theorem pstar_of_dep_singleton {v : V} (h : Dep {v} f) (S : Finset V) (x : V → Fin k) :
    pstar S f x = 0 := by
  rw [← h.condE_eq, pstar_condE]
  exact pstar_eq_zero ((Finset.card_le_card Finset.inter_subset_right).trans (by simp)) _ _

theorem pstar_const (S : Finset V) (c : ℝ) (x : V → Fin k) : pstar S (fun _ => c) x = 0 := by
  simp [pstar, condE_const]

theorem pstar_pstar (S T : Finset V) (f : (V → Fin k) → ℝ) :
    pstar S (pstar T f) = pstar (S ∩ T) f := by
  funext x
  have h0 : ∀ v, pstar S (fun y => condE {v} f y - condE ∅ f y) x = 0 := fun v =>
    pstar_of_dep_singleton
      ((dep_condE {v} f).sub ((dep_condE ∅ f).mono (Finset.empty_subset _))) S x
  have h1 : pstar S (condE ∅ f) x = 0 := by
    rw [pstar_condE]; exact pstar_eq_zero (by simp) _ _
  have h2 : pstar T f
      = fun y => (condE T f y - condE ∅ f y) - ∑ v ∈ T, (condE {v} f y - condE ∅ f y) := rfl
  rw [h2, pstar_sub, pstar_sub, pstar_sum, h1, pstar_condE, Finset.sum_eq_zero fun v _ => h0 v]
  ring

theorem condE_singleton_pstar (v : V) (S : Finset V) (f : (V → Fin k) → ℝ) (x : V → Fin k) :
    condE {v} (pstar S f) x = 0 := by
  have h2 : pstar S f
      = fun y => (condE S f y - condE ∅ f y) - ∑ w ∈ S, (condE {w} f y - condE ∅ f y) := rfl
  rw [h2, condE_sub, condE_sub, condE_sum, condE_condE, condE_condE, Finset.inter_empty]
  simp only [condE_sub, condE_condE, Finset.inter_empty]
  by_cases hv : v ∈ S
  · rw [Finset.singleton_inter_of_mem hv, Finset.sum_eq_single_of_mem v hv]
    · simp
    · intro w _ hw
      rw [Finset.singleton_inter_of_notMem (by simpa using hw.symm), sub_self]
  · rw [Finset.singleton_inter_of_notMem hv, Finset.sum_eq_zero, sub_self, sub_zero]
    intro w hw
    rw [Finset.singleton_inter_of_notMem
      (by rw [Finset.mem_singleton]; rintro rfl; exact hv hw), sub_self]

theorem abs_pstar_le {b : ℕ} (hS : S.card ≤ b) {c : ℝ} (hf : ∀ x, |f x| ≤ c) (x : V → Fin k) :
    |pstar S f x| ≤ 2 * b * c := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (hf x)
  have hb : (S.card : ℝ) ≤ b := by exact_mod_cast hS
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [pstar_eq_zero (by simp), abs_zero]; positivity
  have h1 : (1 : ℝ) ≤ S.card := by exact_mod_cast hne.card_pos
  have e : pstar S f x
      = condE S f x + (S.card - 1) * condE ∅ f x - ∑ v ∈ S, condE {v} f x := by
    rw [pstar, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  have h2 := abs_condE_le_of_bound hf S x
  have h3 := abs_condE_le_of_bound hf ∅ x
  have h4 : |∑ v ∈ S, condE {v} f x| ≤ S.card * c := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun v _ => abs_condE_le_of_bound hf {v} x
  have h5 : |((S.card : ℝ) - 1) * condE ∅ f x| ≤ (S.card - 1) * c := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left h3 (by linarith)
  rw [e]
  refine (abs_sub _ _).trans ?_
  have := abs_add_le (condE S f x) ((S.card - 1) * condE ∅ f x)
  nlinarith

/-! ### Unary functions -/

/-- A constant plus centred functions of single coordinates. -/
def Unary (f : (V → Fin k) → ℝ) : Prop :=
  ∃ (c : ℝ) (a : V → Fin k → ℝ), (∀ v, ∑ i, a v i = 0) ∧ ∀ x, f x = c + field a x

theorem unary_const (c : ℝ) : Unary fun _ : V → Fin k => c :=
  ⟨c, 0, by simp, by simp [field]⟩

theorem Unary.add (hf : Unary f) (hg : Unary g) : Unary fun x => f x + g x := by
  obtain ⟨c, a, h1, h2⟩ := hf
  obtain ⟨d, b, h3, h4⟩ := hg
  refine ⟨c + d, fun v i => a v i + b v i, fun v => ?_, fun x => ?_⟩
  · rw [Finset.sum_add_distrib, h1, h3, add_zero]
  · simp only [h2, h4, field, Finset.sum_add_distrib]; ring

theorem Unary.neg (hf : Unary f) : Unary fun x => -f x := by
  obtain ⟨c, a, h1, h2⟩ := hf
  refine ⟨-c, fun v i => -a v i, fun v => ?_, fun x => ?_⟩
  · rw [Finset.sum_neg_distrib, h1, neg_zero]
  · simp only [h2, field, Finset.sum_neg_distrib]; ring

theorem Unary.sub (hf : Unary f) (hg : Unary g) : Unary fun x => f x - g x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Unary.sum {ι : Type} {s : Finset ι} {F : ι → (V → Fin k) → ℝ}
    (h : ∀ i ∈ s, Unary (F i)) : Unary fun x => ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using unary_const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem unary_of_dep_singleton {v : V} (h : Dep {v} f) : Unary f := by
  set m : ℝ := 𝔼 i, f fun _ => i with hm
  refine ⟨m, fun w i => if w = v then f (fun _ => i) - m else 0, fun w => ?_, fun x => ?_⟩
  · dsimp only
    split_ifs
    · rw [Finset.sum_sub_distrib, Finset.sum_const, hm, Fintype.expect_eq_sum_div_card,
        Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀, sub_self]
      rw [Fintype.card_fin]; exact (k_pos (k := k)).ne'
    · simp
  · rw [field, Finset.sum_eq_single_of_mem v (Finset.mem_univ v)
      (fun w _ hw => by rw [ite_eq_right hw]), ite_eq_left rfl, add_sub_cancel]
    exact h _ _ fun w hw => by rw [Finset.mem_singleton.mp hw]

/-- The low-order part of a function of the coordinates in `S` is unary. -/
theorem Dep.unary_sub_pstar (h : Dep S f) : Unary fun x => f x - pstar S f x := by
  have e : ∀ x, f x - pstar S f x
      = condE ∅ f x + ∑ v ∈ S, (condE {v} f x - condE ∅ f x) := by
    intro x; rw [pstar, h.condE_eq]; ring
  simp only [e]
  have h0 : Unary (condE ∅ f) := by
    have : condE ∅ f = fun _ => 𝔼 y, f y := funext (condE_empty f)
    rw [this]; exact unary_const _
  exact h0.add (Unary.sum fun v _ => (unary_of_dep_singleton (dep_condE {v} f)).sub h0)

end Outerplanar.Wecc.Dichotomy
