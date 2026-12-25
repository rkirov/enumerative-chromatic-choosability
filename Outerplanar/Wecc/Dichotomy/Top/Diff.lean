/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Proj
import Outerplanar.Wecc.Dichotomy.Top.Weights

/-!
# Mixed differences and their norms

`dif B f x y`: the mixed difference of `f` in the coordinates in `B`, with the two labels `x v` and
`y v` at `v ∈ B` and the labels `x v` elsewhere.

The two labels are collected in one configuration on `V × Bool`. `mx R B f w` is the maximum of
`|dif B f|` over the coordinates outside `B ∪ R` (the spectators), and `nm R B f` is the maximum, over
all coordinates `p`, of the average of `mx R B f` with the labels at `p` held fixed. The maximum over the
spectators is taken **inside** the average, so that factors may share arbitrary spectators.

* `nm_mul`: `nm R B (f * g) ≤ ∑ A ⊆ B, nm R A f * nm R (B \ A) g`, if `R` has at most one element;
* `arr Λ R f`: the numbers `Λ ^ |B| * nm R B f` for `B` disjoint from `R`, and zero otherwise; it is a
  weight in the sense of `Weights.lean`, submultiplicative for `convW` (`arr_mul`), subadditive and
  continuous. The scale `Λ` is `8` for the quadratic and the linear thresholds; it grows with `k` in
  `LogSite.lean`.

## Provenance

`Outerplanar/Wecc/QuadraticTopological.md`, §§3–4 (Codex): the finite differences, the order of maximum
and average, and the product rule (9). The two arrays `D`, `K` of the note are here `arr ∅` and
`arr {u}`. Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k]
  {A B C R S T : Finset V} {f g : (V → Fin k) → ℝ} {x y : V → Fin k} {u v : V}

/-! ### Mixed differences -/

/-- The mixed difference in the coordinates in `B`. -/
noncomputable def dif (B : Finset V) (f : (V → Fin k) → ℝ) (x y : V → Fin k) : ℝ :=
  ∑ A ∈ B.powerset, (-1) ^ A.card * f (A.piecewise y x)

theorem dif_empty (f : (V → Fin k) → ℝ) (x y : V → Fin k) : dif ∅ f x y = f x := by simp [dif]

theorem piecewise_insert' (hv : v ∉ A) (x y : V → Fin k) :
    (insert v A).piecewise y x = A.piecewise y (Function.update x v (y v)) := by
  funext w
  by_cases h : w = v
  · subst h; simp [hv]
  · by_cases h' : w ∈ A <;> simp [h, h']

theorem piecewise_update (hv : v ∉ A) (x y : V → Fin k) (i : Fin k) :
    A.piecewise y (Function.update x v i) = Function.update (A.piecewise y x) v i := by
  funext w
  by_cases h : w = v
  · subst h; simp [hv]
  · by_cases h' : w ∈ A <;> simp [h, h']

theorem dif_insert (hv : v ∉ B) (f : (V → Fin k) → ℝ) (x y : V → Fin k) :
    dif (insert v B) f x y = dif B f x y - dif B f (Function.update x v (y v)) y := by
  unfold dif
  rw [sum_powerset_insert hv, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun A hA => ?_
  have hvA : v ∉ A := fun h => hv (mem_powerset.mp hA h)
  rw [piecewise_insert' hvA, card_insert_of_notMem hvA, pow_succ]; ring

/-- **The difference of a product.** -/
theorem dif_mul (f g : (V → Fin k) → ℝ) (B : Finset V) : ∀ x y : V → Fin k,
    dif B (fun z => f z * g z) x y
      = ∑ A ∈ B.powerset, dif A f ((B \ A).piecewise y x) y * dif (B \ A) g x y := by
  induction B using Finset.induction_on with
  | empty =>
    intro x y
    rw [powerset_empty, sum_singleton, sdiff_empty, piecewise_empty, dif_empty, dif_empty, dif_empty]
  | insert v B hv ih =>
    intro x y
    rw [dif_insert hv, ih, ih, ← sum_sub_distrib, sum_powerset_insert hv, ← sum_add_distrib]
    refine sum_congr rfl fun A hA => ?_
    have hvA : v ∉ A := fun h => hv (mem_powerset.mp hA h)
    have hvC : v ∉ B \ A := fun h => hv (mem_sdiff.mp h).1
    have e1 : insert v B \ A = insert v (B \ A) := insert_sdiff_of_notMem _ hvA
    have e2 : insert v B \ insert v A = B \ A := by
      ext w; simp only [mem_sdiff, mem_insert, not_or]
      constructor
      · rintro ⟨h1 | h1, h2, h3⟩
        · exact absurd h1 h2
        · exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, fun e => hv (e ▸ h1), h2⟩
    rw [e1, e2, piecewise_insert' hvC, piecewise_update hvC, dif_insert hvA, dif_insert hvC]
    ring

theorem dif_congr_right {y' : V → Fin k} (h : ∀ v ∈ B, y v = y' v) :
    dif B f x y = dif B f x y' := by
  refine sum_congr rfl fun A hA => ?_
  congr 2
  funext w
  by_cases h' : w ∈ A
  · simp [h', h w (mem_powerset.mp hA h')]
  · simp [h']

theorem dif_congr_left {x' : V → Fin k} (hf : Dep S f) (h : ∀ v ∈ S, x v = x' v) :
    dif B f x y = dif B f x' y := by
  refine sum_congr rfl fun A _ => ?_
  congr 1
  refine hf _ _ fun w hw => ?_
  by_cases h' : w ∈ A <;> simp [h', h w hw]

theorem dif_eq_zero (hf : Dep S f) (hv : v ∈ B) (hvS : v ∉ S) : dif B f x y = 0 := by
  rw [← insert_erase hv, dif_insert (notMem_erase v B), sub_eq_zero]
  exact dif_congr_left hf fun w hw => (Function.update_of_ne (by rintro rfl; exact hvS hw) _ _).symm

theorem dif_add : dif B (fun z => f z + g z) x y = dif B f x y + dif B g x y := by
  simp only [dif, mul_add, sum_add_distrib]

theorem dif_sub : dif B (fun z => f z - g z) x y = dif B f x y - dif B g x y := by
  simp only [dif, mul_sub, sum_sub_distrib]

theorem dif_const_mul (c : ℝ) : dif B (fun z => c * f z) x y = c * dif B f x y := by
  simp only [dif, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem dif_sum {ι : Type} (s : Finset ι) (F : ι → (V → Fin k) → ℝ) :
    dif B (fun z => ∑ i ∈ s, F i z) x y = ∑ i ∈ s, dif B (F i) x y := by
  simp only [dif, mul_sum]
  exact sum_comm

theorem dif_expect {ι : Type} [Fintype ι] (F : ι → (V → Fin k) → ℝ) :
    dif B (fun z => 𝔼 i, F i z) x y = 𝔼 i, dif B (F i) x y := by
  simp only [dif, mul_expect]
  exact (expect_sum_comm _ _ _).symm

/-! ### Maxima over the spectators -/

/-- Both labels of the coordinate `p`; the empty set for `none`. -/
def blk : Option V → Finset (V × Bool)
  | none => ∅
  | some p => {p} ×ˢ univ

/-- The coordinates on which `mx R B f` depends. -/
def keep (R B : Finset V) : Finset (V × Bool) := B ×ˢ univ ∪ R ×ˢ {false}

theorem mem_blk {o : Option V} {e : V × Bool} : e ∈ blk o ↔ o = some e.1 := by
  cases o
  · simp [blk]
  · simp only [blk, mem_product, mem_singleton, mem_univ, and_true, Option.some.injEq]
    exact eq_comm

theorem mem_keep {e : V × Bool} : e ∈ keep R B ↔ e.1 ∈ B ∨ (e.1 ∈ R ∧ e.2 = false) := by
  simp only [keep, mem_union, mem_product, mem_singleton, mem_univ, and_true]

/-- The largest value of `|dif B f|` over the coordinates outside `B ∪ R`. -/
noncomputable def mx (R B : Finset V) (f : (V → Fin k) → ℝ) (w : V × Bool → Fin k) : ℝ :=
  univ.sup' univ_nonempty fun z : V → Fin k =>
    |dif B f (fun v => if v ∈ B ∪ R then w (v, false) else z v) fun v => w (v, true)|

theorem abs_dif_le_mx {w : V × Bool → Fin k} (hx : ∀ v ∈ B ∪ R, x v = w (v, false))
    (hy : ∀ v ∈ B, y v = w (v, true)) : |dif B f x y| ≤ mx R B f w := by
  have h1 : dif B f x y = dif B f (fun v => if v ∈ B ∪ R then w (v, false) else x v)
      fun v => w (v, true) := by
    rw [dif_congr_right hy]
    congr 1
    funext v
    split_ifs with h
    · exact hx v h
    · rfl
  rw [h1]
  exact le_sup' (fun z : V → Fin k =>
    |dif B f (fun v => if v ∈ B ∪ R then w (v, false) else z v) fun v => w (v, true)|) (mem_univ x)

theorem mx_le {w : V × Bool → Fin k} {c : ℝ} (h : ∀ x y : V → Fin k,
    (∀ v ∈ B ∪ R, x v = w (v, false)) → (∀ v ∈ B, y v = w (v, true)) → |dif B f x y| ≤ c) :
    mx R B f w ≤ c :=
  sup'_le _ _ fun z _ => h _ _ (fun v hv => by rw [ite_eq_left hv]) fun _ _ => rfl

theorem mx_nonneg (w : V × Bool → Fin k) : 0 ≤ mx R B f w :=
  (abs_nonneg _).trans (abs_dif_le_mx (x := fun v => w (v, false)) (y := fun v => w (v, true))
    (fun _ _ => rfl) fun _ _ => rfl)

theorem dep_mx (R B : Finset V) (f : (V → Fin k) → ℝ) : Dep (keep R B) (mx R B f) := by
  suffices H : ∀ w w' : V × Bool → Fin k, (∀ e ∈ keep R B, w e = w' e) → mx R B f w ≤ mx R B f w' from
    fun w w' h => le_antisymm (H w w' h) (H w' w fun e he => (h e he).symm)
  intro w w' h
  refine mx_le fun x y hx hy => abs_dif_le_mx (fun v hv => ?_) fun v hv => ?_
  · rw [hx v hv]
    refine h _ (mem_keep.mpr ?_)
    rcases mem_union.mp hv with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', rfl⟩
  · rw [hy v hv]
    exact h _ (mem_keep.mpr (Or.inl hv))

/-! ### The norms -/

/-- The average of `mx R B f` with the labels at one coordinate fixed. -/
noncomputable def nm (R B : Finset V) (f : (V → Fin k) → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun p : Option V × (V × Bool → Fin k) => condE (blk p.1) (mx R B f) p.2

theorem nm_le {c : ℝ} (h : ∀ o w, condE (blk o) (mx R B f) w ≤ c) : nm R B f ≤ c :=
  sup'_le _ _ fun p _ => h p.1 p.2

theorem nm_le_of_mx {c : ℝ} (h : ∀ w, mx R B f w ≤ c) : nm R B f ≤ c :=
  nm_le fun _ w => (condE_mono h w).trans (le_of_eq (condE_const _ c w))

theorem condE_blk_le (o : Option V) (w : V × Bool → Fin k) : condE (blk o) (mx R B f) w ≤ nm R B f :=
  le_sup' (fun p : Option V × (V × Bool → Fin k) => condE (blk p.1) (mx R B f) p.2) (mem_univ (o, w))

theorem condE_le_nm {o : Option V} {X : Finset (V × Bool)} (hX : X ⊆ blk o) (w : V × Bool → Fin k) :
    condE X (mx R B f) w ≤ nm R B f := by
  rw [← inter_eq_left.mpr hX, ← condE_condE]
  exact (condE_mono (condE_blk_le o) w).trans (le_of_eq (condE_const _ _ w))

theorem nm_nonneg : 0 ≤ nm R B f :=
  (expect_nonneg fun _ _ => mx_nonneg _).trans (condE_blk_le none fun _ => 0)

theorem abs_le_nm (x : V → Fin k) : |f x| ≤ nm ∅ ∅ f := by
  have h1 : ∀ w, |f x| ≤ mx ∅ ∅ f w := fun w => by
    rw [← dif_empty f x x]
    exact abs_dif_le_mx (by simp) (by simp)
  refine le_trans (le_of_eq (condE_const _ _ fun _ => 0).symm)
    ((condE_mono h1 _).trans (condE_blk_le none _))

private theorem condE_prod_le {f g : (V × Bool → Fin k) → ℝ} {P S' T' : Finset (V × Bool)} {a b : ℝ}
    (hf : Dep S' f) (hg : Dep T' g) (hf0 : ∀ w, 0 ≤ f w) (hb : 0 ≤ b)
    (h1 : ∀ w, condE P f w ≤ a) (h2 : ∀ w, condE ((P ∪ S') ∩ T') g w ≤ b) (w : V × Bool → Fin k) :
    condE P (fun w => f w * g w) w ≤ a * b := by
  have e : P = P ∩ (P ∪ S') := (inter_eq_left.mpr subset_union_left).symm
  rw [e, ← condE_condE]
  have h3 : ∀ w, condE (P ∪ S') (fun w => f w * g w) w ≤ b * f w := fun w => by
    rw [(hf.mono subset_union_right).condE_mul, mul_comm, hg.condE_eq_inter]
    exact mul_le_mul_of_nonneg_right (h2 w) (hf0 w)
  refine (condE_mono h3 w).trans ?_
  rw [condE_const_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h1 w) hb

private theorem condE_mx_mul_le (hR : R.card ≤ 1) (hAC : Disjoint A C) (o : Option V)
    (w : V × Bool → Fin k) :
    condE (blk o) (fun w => mx R A f w * mx R C g w) w ≤ nm R A f * nm R C g := by
  obtain ⟨o', ho'⟩ : ∃ o' : Option V, R ×ˢ {false} ⊆ blk o' := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hR with h | h
    · exact ⟨none, by rw [card_eq_zero.mp h]; simp⟩
    · obtain ⟨r, rfl⟩ := card_eq_one.mp h
      exact ⟨some r, fun e he => by
        rw [mem_blk]; simp only [mem_product, mem_singleton] at he; rw [he.1]⟩
  -- the case of an anchor outside the second set
  have key : ∀ {A C : Finset V} {f g : (V → Fin k) → ℝ}, Disjoint A C → (∀ p, o = some p → p ∉ C) →
      ∀ w, condE (blk o) (fun w => mx R A f w * mx R C g w) w ≤ nm R A f * nm R C g := by
    intro A C f g hAC ho w
    refine condE_prod_le (dep_mx R A f) (dep_mx R C g) mx_nonneg nm_nonneg (condE_blk_le o)
      (condE_le_nm (o := o') (Subset.trans ?_ ho')) w
    intro e he
    obtain ⟨h1, h2⟩ := mem_inter.mp he
    rw [mem_keep] at h2
    have h3 : e ∈ R ×ˢ {false} ∨ e.1 ∉ C := by
      rcases mem_union.mp h1 with h | h
      · exact Or.inr (ho _ (mem_blk.mp h))
      · rcases mem_keep.mp h with h | h
        · exact Or.inr (disjoint_left.mp hAC h)
        · exact Or.inl (mem_product.mpr ⟨h.1, mem_singleton.mpr h.2⟩)
    rcases h3 with h3 | h3
    · exact h3
    · have h := h2.resolve_left h3
      exact mem_product.mpr ⟨h.1, mem_singleton.mpr h.2⟩
  by_cases h : ∀ p, o = some p → p ∉ C
  · exact key hAC h w
  · push Not at h
    obtain ⟨p, rfl, hp⟩ := h
    have := key (f := g) (g := f) hAC.symm
      (fun p' h' => by rw [← Option.some.inj h']; exact disjoint_right.mp hAC hp) w
    rw [mul_comm (nm R A f)]
    simpa only [mul_comm] using this

/-- **The norm of a product.** -/
theorem nm_mul (hR : R.card ≤ 1) (hBR : Disjoint B R) (f g : (V → Fin k) → ℝ) :
    nm R B (fun x => f x * g x) ≤ ∑ A ∈ B.powerset, nm R A f * nm R (B \ A) g := by
  have h1 : ∀ w, mx R B (fun x => f x * g x) w
      ≤ ∑ A ∈ B.powerset, mx R A f w * mx R (B \ A) g w := fun w => mx_le fun x y hx hy => by
    rw [dif_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun A hA => ?_)
    have hAB := mem_powerset.mp hA
    rw [abs_mul]
    refine mul_le_mul (abs_dif_le_mx (fun v hv => ?_) fun v hv => hy v (hAB hv))
      (abs_dif_le_mx (fun v hv => hx v (union_subset_union_left sdiff_subset hv))
        fun v hv => hy v (sdiff_subset hv)) (abs_nonneg _) (mx_nonneg _)
    have h2 : v ∉ B \ A := by
      rcases mem_union.mp hv with h | h
      · exact fun h' => (mem_sdiff.mp h').2 h
      · exact fun h' => disjoint_right.mp hBR h (mem_sdiff.mp h').1
    rw [piecewise_eq_of_notMem _ _ _ h2]
    exact hx v (union_subset_union_left hAB hv)
  refine nm_le fun o w => (condE_mono h1 w).trans ?_
  rw [condE_sum]
  exact sum_le_sum fun A _ => condE_mx_mul_le hR disjoint_sdiff o w

theorem nm_mono_of {R' B' : Finset V} (h : ∀ w, mx R B f w ≤ mx R' B' g w) :
    nm R B f ≤ nm R' B' g :=
  nm_le fun o w => (condE_mono h w).trans (condE_blk_le o w)

theorem nm_add (f g : (V → Fin k) → ℝ) : nm R B (fun x => f x + g x) ≤ nm R B f + nm R B g := by
  have h1 : ∀ w, mx R B (fun x => f x + g x) w ≤ mx R B f w + mx R B g w := fun w =>
    mx_le fun x y hx hy => by
      rw [dif_add]
      exact (abs_add_le _ _).trans (add_le_add (abs_dif_le_mx hx hy) (abs_dif_le_mx hx hy))
  refine nm_le fun o w => (condE_mono h1 w).trans ?_
  rw [condE_add]
  exact add_le_add (condE_blk_le o w) (condE_blk_le o w)

theorem nm_const_mul (c : ℝ) (f : (V → Fin k) → ℝ) :
    nm R B (fun x => c * f x) ≤ |c| * nm R B f := by
  have h1 : ∀ w, mx R B (fun x => c * f x) w ≤ |c| * mx R B f w := fun w =>
    mx_le fun x y hx hy => by
      rw [dif_const_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_dif_le_mx hx hy) (abs_nonneg c)
  refine nm_le fun o w => (condE_mono h1 w).trans ?_
  rw [condE_const_mul]
  exact mul_le_mul_of_nonneg_left (condE_blk_le o w) (abs_nonneg c)

theorem nm_eq_zero (hf : Dep S f) (hB : ¬ B ⊆ S) : nm R B f = 0 := by
  obtain ⟨v, hv, hvS⟩ := not_subset.mp hB
  refine le_antisymm (nm_le_of_mx fun w => mx_le fun x y _ _ => ?_) nm_nonneg
  rw [dif_eq_zero hf hv hvS, abs_zero]

theorem nm_empty_le {c : ℝ} (h : ∀ x, |f x| ≤ c) : nm R ∅ f ≤ c :=
  nm_le_of_mx fun w => mx_le fun x y _ _ => by rw [dif_empty]; exact h x

theorem continuous_nm (R B : Finset V) :
    Continuous fun f : (V → Fin k) → ℝ => nm R B f := by
  have h0 : ∀ x y : V → Fin k, Continuous fun f : (V → Fin k) → ℝ => dif B f x y := fun x y =>
    continuous_finsetSum _ fun A _ => continuous_const.mul (continuous_apply _)
  have h1 : ∀ w, Continuous fun f : (V → Fin k) → ℝ => mx R B f w := fun w =>
    Continuous.finset_sup'_apply _ fun z _ => (h0 _ _).abs
  refine Continuous.finset_sup'_apply _ fun p _ => ?_
  simp only [condE, Fintype.expect_eq_sum_div_card]
  exact (continuous_finsetSum _ fun y _ => h1 _).div_const _

/-! ### The weights -/

variable {Λ : ℕ}

/-- The scaled norms, as a weight on the sets disjoint from `R`. -/
noncomputable def arr (Λ : ℕ) (R : Finset V) (f : (V → Fin k) → ℝ) (B : Finset V) : ℝ :=
  if Disjoint B R then (Λ : ℝ) ^ B.card * nm R B f else 0

theorem arr_nonneg (R : Finset V) (f : (V → Fin k) → ℝ) (B : Finset V) : 0 ≤ arr Λ R f B := by
  unfold arr; split_ifs
  · exact mul_nonneg (by positivity) nm_nonneg
  · exact le_rfl

theorem arr_of_disjoint (h : Disjoint B R) : arr Λ R f B = (Λ : ℝ) ^ B.card * nm R B f := ite_eq_left h

theorem arr_empty_left (f : (V → Fin k) → ℝ) (B : Finset V) :
    arr Λ ∅ f B = (Λ : ℝ) ^ B.card * nm ∅ B f := arr_of_disjoint (disjoint_empty_right _)

theorem arr_of_not_disjoint (h : ¬ Disjoint B R) : arr Λ R f B = 0 := ite_eq_right h

theorem sum_powerset_le_convW {ω ω' : Finset V → ℝ} (h : ∀ T, 0 ≤ ω T) (h' : ∀ T, 0 ≤ ω' T)
    (B : Finset V) : ∑ A ∈ B.powerset, ω A * ω' (B \ A) ≤ convW ω ω' B := by
  have h1 : ∑ A ∈ B.powerset, ω A * ω' (B \ A)
      = ∑ p ∈ B.powerset.image fun A => (A, B \ A), ω p.1 * ω' p.2 :=
    by
    rw [sum_image fun A _ A' _ e => (Prod.mk.inj e).1]
  rw [h1]
  refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => mul_nonneg (h _) (h' _)
  obtain ⟨A, hA, rfl⟩ := mem_image.mp hp
  exact mem_filter.mpr ⟨mem_univ _, union_sdiff_of_subset (mem_powerset.mp hA)⟩

/-- **The weights are submultiplicative.** -/
theorem arr_mul (hR : R.card ≤ 1) (f g : (V → Fin k) → ℝ) (B : Finset V) :
    arr Λ R (fun x => f x * g x) B ≤ convW (arr Λ R f) (arr Λ R g) B := by
  by_cases hB : Disjoint B R
  · refine le_trans ?_ (sum_powerset_le_convW (arr_nonneg R f) (arr_nonneg R g) B)
    rw [arr_of_disjoint hB]
    refine (mul_le_mul_of_nonneg_left (nm_mul hR hB f g) (by positivity)).trans (le_of_eq ?_)
    rw [mul_sum]
    refine sum_congr rfl fun A hA => ?_
    have hAB := mem_powerset.mp hA
    rw [arr_of_disjoint (hB.mono_left hAB), arr_of_disjoint (hB.mono_left sdiff_subset),
      ← card_sdiff_add_card_eq_card hAB, pow_add]
    ring
  · rw [arr_of_not_disjoint hB]
    exact sum_nonneg fun p _ => mul_nonneg (arr_nonneg _ _ _) (arr_nonneg _ _ _)

theorem arr_add (f g : (V → Fin k) → ℝ) (B : Finset V) :
    arr Λ R (fun x => f x + g x) B ≤ arr Λ R f B + arr Λ R g B := by
  unfold arr; split_ifs
  · rw [← mul_add]; exact mul_le_mul_of_nonneg_left (nm_add f g) (by positivity)
  · simp

theorem arr_const_mul (c : ℝ) (f : (V → Fin k) → ℝ) (B : Finset V) :
    arr Λ R (fun x => c * f x) B ≤ |c| * arr Λ R f B := by
  unfold arr; split_ifs
  · rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (nm_const_mul c f) (by positivity)
  · simp

theorem arr_eq_zero (hf : Dep S f) (hB : ¬ B ⊆ S) : arr Λ R f B = 0 := by
  unfold arr; split_ifs
  · rw [nm_eq_zero hf hB, mul_zero]
  · rfl

theorem arr_empty_le {c : ℝ} (h : ∀ x, |f x| ≤ c) : arr Λ R f ∅ ≤ c := by
  rw [arr_of_disjoint (disjoint_empty_left _), card_empty, pow_zero, one_mul]
  exact nm_empty_le h

theorem continuous_arr (R B : Finset V) : Continuous fun f : (V → Fin k) → ℝ => arr Λ R f B := by
  unfold arr; split_ifs
  · exact continuous_const.mul (continuous_nm R B)
  · exact continuous_const

end Outerplanar.Wecc.Dichotomy
