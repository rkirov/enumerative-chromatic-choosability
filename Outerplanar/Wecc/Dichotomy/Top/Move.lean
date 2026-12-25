/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Top.ListMat
import Outerplanar.Wecc.Dichotomy.Top.Second

/-!
# Replacing one colour by another

Let `ℓ v` be the lists of the vertices and `p`, `q` two colours. We replace `p` by `q` in all lists which contain
`p` and not `q`. The other lists containing `q` are of two kinds: `A`, without `p`, and `Z`, with both colours;
write `B` for the lists that change.

Only the matrices of the edges `B Z` and `A B` change. The edges `A B` are treated by the edge estimate. For the
others exchange `p` and `q` at the edges `A Z` (or not) and at the edges `B Z` (or not). This gives four systems.
Exchanging the two colours in all lists of `Z` permutes labels and maps the four systems onto each other in
pairs. Hence twice the change of `FF` is a second difference (`two_move`), a sum over the edges `A Z` of the terms
estimated in `Second.lean`. A term is charged to an edge between `A` and `Z`, of which one end has the colour `p` and
the other has not.

## Provenance

Part of the proof in `Outerplanar/Wecc/LinearThreshold.md`. By Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {C : Type} [DecidableEq C] {k : ℕ} [NeZero k]
  {G : SimpleGraph V} {E : Finset (V × V)} {α β : Fin k → C} {p q : C} {ℓ : V → Fin k → C} {η : ℝ}

/-! ### Matrices with an exchange -/

/-- The matrix of two lists, mixed with the constant one. -/
noncomputable def pm (η : ℝ) (α β : Fin k → C) (i j : Fin k) : ℝ := (1 - η) * cm α β i j + η

/-- Exchange two colours, or not. -/
def flp (p q : C) (b : Bool) (α : Fin k → C) : Fin k → C :=
  if b then fun i => Equiv.swap p q (α i) else α

theorem flp_inj (hα : Function.Injective α) (b : Bool) : Function.Injective (flp p q b α) := by
  cases b
  · simpa [flp] using hα
  · exact (Equiv.swap p q).injective.comp hα

theorem flp_flp (b b' : Bool) (α : Fin k → C) : flp p q b (flp p q b' α) = flp p q (b ^^ b') α := by
  cases b <;> cases b' <;> simp [flp]

theorem cm_flp (b : Bool) (α β : Fin k → C) : cm (flp p q b α) (flp p q b β) = cm α β := by
  cases b
  · simp [flp]
  · simpa [flp] using cm_comp (α := α) (β := β) (Equiv.swap p q).injective

theorem pm_adm (hk : 64 ≤ k) (hη : 0 ≤ η) (hη1 : η ≤ 1) (hα : Function.Injective α)
    (hβ : Function.Injective β) : Adm k (pm η α β) := (cm_adm hk hα hβ).mix hη hη1

theorem pm_pos (hk : 64 ≤ k) (hη : 0 < η) (hη1 : η ≤ 1) (hα : Function.Injective α)
    (hβ : Function.Injective β) (i j : Fin k) : 0 < pm η α β i j :=
  add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (cm_nonneg hk hα hβ i j)) hη

/-- The system in which the colours are exchanged at the first end of the edges marked by `b`. -/
noncomputable def Bt (η : ℝ) (p q : C) (ℓ : V → Fin k → C) (b : V × V → Bool) (e : V × V) :
    Fin k → Fin k → ℝ := pm η (flp p q (b e) (ℓ e.1)) (ℓ e.2)

/-- The lists containing `q` and not `p`. -/
def InA (p q : C) (α : Fin k → C) : Prop := q ∈ univ.image α ∧ p ∉ univ.image α

/-- The lists containing `p` and not `q`. -/
def InB (p q : C) (α : Fin k → C) : Prop := p ∈ univ.image α ∧ q ∉ univ.image α

/-- The lists containing both colours. -/
def InZ (p q : C) (α : Fin k → C) : Prop := p ∈ univ.image α ∧ q ∈ univ.image α

instance : Decidable (InA p q α) := inferInstanceAs (Decidable (_ ∧ _))
instance : Decidable (InB p q α) := inferInstanceAs (Decidable (_ ∧ _))
instance : Decidable (InZ p q α) := inferInstanceAs (Decidable (_ ∧ _))

/-- One end in `A`, the other in `Z`. -/
def AZ (p q : C) (ℓ : V → Fin k → C) (e : V × V) : Prop :=
  (InA p q (ℓ e.1) ∧ InZ p q (ℓ e.2)) ∨ (InZ p q (ℓ e.1) ∧ InA p q (ℓ e.2))

/-- One end in `B`, the other in `Z`. -/
def BZ (p q : C) (ℓ : V → Fin k → C) (e : V × V) : Prop :=
  (InB p q (ℓ e.1) ∧ InZ p q (ℓ e.2)) ∨ (InZ p q (ℓ e.1) ∧ InB p q (ℓ e.2))

/-- One end in `A`, the other in `B`. -/
def AB (p q : C) (ℓ : V → Fin k → C) (e : V × V) : Prop :=
  (InA p q (ℓ e.1) ∧ InB p q (ℓ e.2)) ∨ (InB p q (ℓ e.1) ∧ InA p q (ℓ e.2))

instance (e : V × V) : Decidable (AZ p q ℓ e) := inferInstanceAs (Decidable (_ ∨ _))
instance (e : V × V) : Decidable (BZ p q ℓ e) := inferInstanceAs (Decidable (_ ∨ _))
instance (e : V × V) : Decidable (AB p q ℓ e) := inferInstanceAs (Decidable (_ ∨ _))

/-- The marks: exchanges at the edges `A Z` in `T`, and at the edges `B Z` if `β` holds. -/
def bt (p q : C) (ℓ : V → Fin k → C) (T : Finset (V × V)) (β : Bool) (e : V × V) : Bool :=
  decide (e ∈ T ∧ AZ p q ℓ e) || (β && decide (BZ p q ℓ e))

/-- The lists after the replacement. -/
def nw (p q : C) (ℓ : V → Fin k → C) (v : V) : Fin k → C := flp p q (decide (InB p q (ℓ v))) (ℓ v)

section Sys

variable (hk : 64 ≤ k) (hη : 0 < η) (hη1 : η ≤ 1) (hℓ : ∀ v, Function.Injective (ℓ v))
include hk hη hη1 hℓ

theorem Bt_adm (b : V × V → Bool) (e : V × V) : Adm k (Bt η p q ℓ b e) :=
  pm_adm hk hη.le hη1 (flp_inj (hℓ _) _) (hℓ _)

theorem Bt_pos (b : V × V → Bool) (e : V × V) (i j : Fin k) : 0 < Bt η p q ℓ b e i j :=
  pm_pos hk hη hη1 (flp_inj (hℓ _) _) (hℓ _) i j

omit hη hη1 in
/-- An exchange at an edge with an end in `Z` changes the matrix by at most `12`. -/
theorem sum_abs_flp_Z {e : V × V} (h : InZ p q (ℓ e.1) ∨ InZ p q (ℓ e.2)) :
    ∑ i, ∑ j, |cm (flp p q true (ℓ e.1)) (ℓ e.2) i j - cm (ℓ e.1) (ℓ e.2) i j| ≤ 12 := by
  rcases h with h | h
  · obtain ⟨a, b, hab⟩ := exists_index_swap (hℓ e.1) h.1 h.2
    have h1 : flp p q true (ℓ e.1) = fun i => ℓ e.1 (Equiv.swap a b i) := by
      funext i; simp [flp, hab]
    rw [h1, sum_comm]
    refine le_trans (le_of_eq ?_) (sum_abs_col_swap_le (cm_adm hk (hℓ e.2) (hℓ e.1)) a b)
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [cm_symm (hℓ e.2) (hℓ e.1), cm_symm (hℓ e.2) (hℓ e.1)]
    exact congrArg (fun r => |r - _|) (cm_perm (Equiv.swap a b) (Equiv.refl _) i j)
  · obtain ⟨a, b, hab⟩ := exists_index_swap (hℓ e.2) h.1 h.2
    have h1 : cm (flp p q true (ℓ e.1)) (ℓ e.2) = cm (ℓ e.1) fun i => ℓ e.2 (Equiv.swap a b i) := by
      rw [← cm_flp (p := p) (q := q) true, flp_flp]
      congr 1
      funext i; simp [flp, hab]
    rw [h1]
    refine le_trans (le_of_eq ?_) (sum_abs_col_swap_le (cm_adm hk (hℓ e.1) (hℓ e.2)) a b)
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    exact congrArg (fun r => |r - _|) (cm_perm (Equiv.refl _) (Equiv.swap a b) i j)

omit hη hη1 in
/-- An exchange at an edge between `A` and `B` changes the matrix by at most `5`. -/
theorem sum_abs_flp_AB {e : V × V} (h : AB p q ℓ e) :
    ∑ i, ∑ j, |cm (flp p q true (ℓ e.1)) (ℓ e.2) i j - cm (ℓ e.1) (ℓ e.2) i j| ≤ 5 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 : cm (flp p q true (ℓ e.1)) (ℓ e.2) = cm (ℓ e.1) fun i => Equiv.swap p q (ℓ e.2 i) := by
      rw [← cm_flp (p := p) (q := q) true, flp_flp]; rfl
    rw [h3]
    exact sum_abs_cm_swap_le hk (hℓ _) (hℓ _) h1.1 h1.2 h2.1 h2.2
  · rw [sum_comm]
    refine le_trans (le_of_eq ?_) (sum_abs_cm_swap_le hk (hℓ e.2) (hℓ e.1) h2.1 h2.2 h1.1 h1.2)
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [cm_symm (hℓ e.2) (hℓ e.1),
      cm_symm (hℓ e.2) (show Function.Injective fun j => Equiv.swap p q (ℓ e.1 j) from
        flp_inj (p := p) (q := q) (hℓ e.1) true)]
    rfl

/-- The average change of a mixed matrix. -/
theorem avg₂_Bt_le {b b' : V × V → Bool} {e : V × V} {c : ℝ}
    (h : ∑ i, ∑ j, |cm (flp p q true (ℓ e.1)) (ℓ e.2) i j - cm (ℓ e.1) (ℓ e.2) i j| ≤ c) :
    avg₂ (fun i j => |Bt η p q ℓ b' e i j - Bt η p q ℓ b e i j|) ≤ c / (k : ℝ) ^ 2 := by
  rw [avg₂_eq_sum]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hb : ∀ i j, |Bt η p q ℓ b' e i j - Bt η p q ℓ b e i j|
      ≤ |cm (flp p q true (ℓ e.1)) (ℓ e.2) i j - cm (ℓ e.1) (ℓ e.2) i j| := by
    intro i j
    have e1 : Bt η p q ℓ b' e i j - Bt η p q ℓ b e i j
        = (1 - η) * (cm (flp p q (b' e) (ℓ e.1)) (ℓ e.2) i j - cm (flp p q (b e) (ℓ e.1)) (ℓ e.2) i j) := by
      simp only [Bt, pm]; ring
    rw [e1, abs_mul, abs_of_nonneg (show 0 ≤ 1 - η by linarith)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans ?_
    have e0 : flp p q false (ℓ e.1) = ℓ e.1 := by simp [flp]
    cases b' e <;> cases b e
    · simp
    · rw [e0, abs_sub_comm]
    · rw [e0]
    · simp
  exact (sum_le_sum fun i _ => sum_le_sum fun j _ => hb i j).trans h

/-- **Exchanging the two colours in all lists containing both.** -/
theorem FF_bits {b b' : V × V → Bool}
    (h : ∀ e ∈ E, (∀ i, Equiv.swap p q (ℓ e.1 i) = ℓ e.1 i) ∨ (∀ i, Equiv.swap p q (ℓ e.2 i) = ℓ e.2 i) ∨
      b' e = (b e ^^ (decide (InZ p q (ℓ e.1)) ^^ decide (InZ p q (ℓ e.2))))) :
    FF E (Bt η p q ℓ b') = FF E (Bt η p q ℓ b) := by
  have hτ : ∀ v, ∃ τ : Equiv.Perm (Fin k), ∀ i, ℓ v (τ i) = flp p q (decide (InZ p q (ℓ v))) (ℓ v) i := by
    intro v
    by_cases hv : InZ p q (ℓ v)
    · obtain ⟨a, b, hab⟩ := exists_index_swap (hℓ v) hv.1 hv.2
      exact ⟨Equiv.swap a b, fun i => by simp [flp, hv, hab]⟩
    · exact ⟨Equiv.refl _, fun i => by simp [flp, hv]⟩
  choose τ hτ using hτ
  refine FF_relabel (fun e _ => Bt_adm hk hη hη1 hℓ b e) (fun e _ => Bt_adm hk hη hη1 hℓ b' e)
    (fun e _ => Bt_pos hk hη hη1 hℓ b e) τ fun e he i j => ?_
  simp only [Bt, pm]
  congr 2
  rw [← cm_perm]
  have e2 : (fun j => ℓ e.2 (τ e.2 j)) = flp p q (decide (InZ p q (ℓ e.2))) (ℓ e.2) := funext (hτ e.2)
  have e1 : (fun i => flp p q (b e) (ℓ e.1) (τ e.1 i))
      = flp p q (b e) (flp p q (decide (InZ p q (ℓ e.1))) (ℓ e.1)) := by
    rw [← funext (hτ e.1)]
    cases b e <;> rfl
  rw [e1, e2, flp_flp]
  set z₁ := decide (InZ p q (ℓ e.1))
  set z₂ := decide (InZ p q (ℓ e.2))
  have e3 : cm (flp p q (b e ^^ z₁) (ℓ e.1)) (flp p q z₂ (ℓ e.2))
      = cm (flp p q (z₂ ^^ (b e ^^ z₁)) (ℓ e.1)) (ℓ e.2) := by
    rw [← cm_flp (p := p) (q := q) z₂, flp_flp, flp_flp]; simp [flp]
  rw [e3]
  -- a list without the two colours is not changed
  rcases h e he with h1 | h2 | h3
  · have : ∀ b, flp p q b (ℓ e.1) = ℓ e.1 := fun b => by cases b <;> simp [flp, h1]
    rw [this, this]
  · have h4 : ∀ b, flp p q b (ℓ e.2) = ℓ e.2 := fun b => by cases b <;> simp [flp, h2]
    have h5 : ∀ b, cm (flp p q b (ℓ e.1)) (ℓ e.2) = cm (ℓ e.1) (ℓ e.2) := fun b => by
      rw [← cm_flp (p := p) (q := q) b (ℓ e.1) (ℓ e.2), h4]
    rw [h5, h5]
  · rw [h3]
    have h4 : ∀ x y z : Bool, (x ^^ (y ^^ z)) = (z ^^ (x ^^ y)) := by decide
    rw [show (b e ^^ (decide (InZ p q (ℓ e.1)) ^^ decide (InZ p q (ℓ e.2)))) = (z₂ ^^ (b e ^^ z₁)) from
      h4 _ _ _]

omit hk hη hη1 hℓ in
/-- The kinds of a list. -/
theorem kinds (v : V) : InA p q (ℓ v) ∨ InB p q (ℓ v) ∨ InZ p q (ℓ v) ∨
    ∀ i, Equiv.swap p q (ℓ v i) = ℓ v i := by
  by_cases hp : p ∈ univ.image (ℓ v) <;> by_cases hq : q ∈ univ.image (ℓ v)
  · exact Or.inr (Or.inr (Or.inl ⟨hp, hq⟩))
  · exact Or.inr (Or.inl ⟨hp, hq⟩)
  · exact Or.inl ⟨hq, hp⟩
  · exact Or.inr (Or.inr (Or.inr (swap_of_notMem hp hq)))

omit hk hη hη1 hℓ in
theorem not_InZ_of_InA (h : InA p q α) : ¬ InZ p q α := fun h' => h.2 h'.1

omit hk hη hη1 hℓ in
theorem not_InZ_of_InB (h : InB p q α) : ¬ InZ p q α := fun h' => h.2 h'.2

omit hk hη hη1 hℓ in
theorem not_InB_of_InA (h : InA p q α) : ¬ InB p q α := fun h' => h.2 h'.1

/-- The second difference at an edge. -/
noncomputable def sd (E : Finset (V × V)) (η : ℝ) (p q : C) (ℓ : V → Fin k → C) (T : Finset (V × V))
    (e : V × V) : ℝ :=
  (FF E (Bt η p q ℓ (bt p q ℓ (insert e T) false)) - FF E (Bt η p q ℓ (bt p q ℓ T false)))
    - (FF E (Bt η p q ℓ (bt p q ℓ (insert e T) true)) - FF E (Bt η p q ℓ (bt p q ℓ T true)))

omit hk hη hη1 hℓ in
theorem sd_eq_zero {T : Finset (V × V)} {e : V × V} (h : ¬ AZ p q ℓ e) : sd E η p q ℓ T e = 0 := by
  have : ∀ β, bt p q ℓ (insert e T) β = bt p q ℓ T β := fun β => by
    funext f
    unfold bt
    by_cases hf : f = e
    · subst hf; simp [h]
    · simp [hf]
  simp only [sd, this, sub_self]

/-- **The replacement of one colour** as a second difference and changes at the edges `A B`. -/
theorem two_move {c : ℝ} (hE : EdgeEstimate E k c) (hc : 0 ≤ c) {T : V × V → Finset (V × V)}
    (hT : ∀ Ψ : Finset (V × V) → ℝ, Ψ E - Ψ ∅ = ∑ e ∈ E, (Ψ (insert e (T e)) - Ψ (T e))) :
    FF E (fun e => pm η (nw p q ℓ e.1) (nw p q ℓ e.2)) ≤ FF E (fun e => pm η (ℓ e.1) (ℓ e.2))
      + (1 / 2 * ∑ e ∈ E, sd E η p q ℓ (T e) e
        + c / k * (5 / (k : ℝ) ^ 2) * ((E.filter fun e => AB p q ℓ e).card : ℝ)) := by
  have hadm := fun b => fun e (_ : e ∈ E) => Bt_adm (p := p) (q := q) hk hη hη1 hℓ b e
  have hpos := fun b => fun e (_ : e ∈ E) => Bt_pos (p := p) (q := q) hk hη hη1 hℓ b e
  -- the four systems
  have s0 : (fun e : V × V => pm η (ℓ e.1) (ℓ e.2)) = Bt η p q ℓ (bt p q ℓ ∅ false) := by
    funext e; simp [Bt, bt, flp]
  have s1 : FF E (Bt η p q ℓ (bt p q ℓ E true)) = FF E (Bt η p q ℓ (bt p q ℓ ∅ false)) := by
    refine FF_bits hk hη hη1 hℓ fun e he => ?_
    rcases kinds (p := p) (q := q) (ℓ := ℓ) e.1 with h1 | h1 | h1 | h1
    all_goals first
      | exact Or.inl h1
      | rcases kinds (p := p) (q := q) (ℓ := ℓ) e.2 with h2 | h2 | h2 | h2
        all_goals first
          | exact Or.inr (Or.inl h2)
          | (refine Or.inr (Or.inr ?_)
             simp only [InA, InB, InZ] at h1 h2
             simp [bt, AZ, BZ, InA, InB, InZ, he, h1, h2, -mem_image])
  have s2 : FF E (Bt η p q ℓ (bt p q ℓ E false)) = FF E (Bt η p q ℓ (bt p q ℓ ∅ true)) := by
    refine FF_bits hk hη hη1 hℓ fun e he => ?_
    rcases kinds (p := p) (q := q) (ℓ := ℓ) e.1 with h1 | h1 | h1 | h1
    all_goals first
      | exact Or.inl h1
      | rcases kinds (p := p) (q := q) (ℓ := ℓ) e.2 with h2 | h2 | h2 | h2
        all_goals first
          | exact Or.inr (Or.inl h2)
          | (refine Or.inr (Or.inr ?_)
             simp only [InA, InB, InZ] at h1 h2
             simp [bt, AZ, BZ, InA, InB, InZ, he, h1, h2, -mem_image])
  -- the sum of the second differences
  have hsum : ∑ e ∈ E, sd E η p q ℓ (T e) e
      = 2 * (FF E (Bt η p q ℓ (bt p q ℓ ∅ true)) - FF E (Bt η p q ℓ (bt p q ℓ ∅ false))) := by
    have h1 := hT fun T => FF E (Bt η p q ℓ (bt p q ℓ T false)) - FF E (Bt η p q ℓ (bt p q ℓ T true))
    have h2 : ∑ e ∈ E, sd E η p q ℓ (T e) e = ∑ e ∈ E,
        ((FF E (Bt η p q ℓ (bt p q ℓ (insert e (T e)) false))
          - FF E (Bt η p q ℓ (bt p q ℓ (insert e (T e)) true)))
        - (FF E (Bt η p q ℓ (bt p q ℓ (T e) false)) - FF E (Bt η p q ℓ (bt p q ℓ (T e) true)))) :=
      sum_congr rfl fun e _ => by unfold sd; ring
    rw [h2, ← h1, s1, s2]; ring
  -- the edges between `A` and `B`
  set bN : V × V → Bool := fun e => decide (InB p q (ℓ e.1)) ^^ decide (InB p q (ℓ e.2))
  have s3 : (fun e : V × V => pm η (nw p q ℓ e.1) (nw p q ℓ e.2)) = Bt η p q ℓ bN := by
    funext e i j
    simp only [Bt, pm, nw, bN]
    congr 2
    rw [← cm_flp (p := p) (q := q) (decide (InB p q (ℓ e.2))), flp_flp, flp_flp, Bool.xor_self,
      Bool.xor_comm]
    simp [flp]
  have hsame : ∀ e, ¬ AB p q ℓ e → Bt η p q ℓ bN e = Bt η p q ℓ (bt p q ℓ ∅ true) e := by
    intro e hAB
    have h5 : ∀ b, (∀ i, Equiv.swap p q (ℓ e.1 i) = ℓ e.1 i) ∨ (∀ i, Equiv.swap p q (ℓ e.2 i) = ℓ e.2 i) →
        cm (flp p q b (ℓ e.1)) (ℓ e.2) = cm (ℓ e.1) (ℓ e.2) := by
      rintro b (h | h)
      · have : flp p q b (ℓ e.1) = ℓ e.1 := by cases b <;> simp [flp, h]
        rw [this]
      · have : flp p q b (ℓ e.2) = ℓ e.2 := by cases b <;> simp [flp, h]
        rw [← cm_flp (p := p) (q := q) b (ℓ e.1) (ℓ e.2), this]
    rcases kinds (p := p) (q := q) (ℓ := ℓ) e.1 with h1 | h1 | h1 | h1
    all_goals first
      | (funext i j; simp only [Bt, pm, h5 _ (Or.inl h1)])
      | rcases kinds (p := p) (q := q) (ℓ := ℓ) e.2 with h2 | h2 | h2 | h2
        all_goals first
          | (funext i j; simp only [Bt, pm, h5 _ (Or.inr h2)])
          | (exfalso; exact hAB (Or.inl ⟨h1, h2⟩))
          | (exfalso; exact hAB (Or.inr ⟨h1, h2⟩))
          | (have hbits : bN e = bt p q ℓ ∅ true e := by
               simp only [InA, InB, InZ] at h1 h2
               simp [bN, bt, BZ, InB, InZ, h1, h2, -mem_image]
             unfold Bt; rw [hbits])
  obtain ⟨a, ha⟩ := exists_balanced_of_pos (hpos (bt p q ℓ ∅ true))
  obtain ⟨b, hb⟩ := exists_balanced_of_pos (hpos bN)
  have h1 := hE.Zf_le_exp (hadm _) (hadm _) ha hb
  have h2 := Real.log_le_log hb.pos h1
  rw [Real.log_mul ha.pos.ne' (Real.exp_pos _).ne', Real.log_exp, ← FF_eq (hadm _) hb,
    ← FF_eq (hadm _) ha] at h2
  have h3 : ∑ e ∈ E, avg₂ (fun i j => |Bt η p q ℓ bN e i j - Bt η p q ℓ (bt p q ℓ ∅ true) e i j|)
      ≤ 5 / (k : ℝ) ^ 2 * ((E.filter fun e => AB p q ℓ e).card : ℝ) := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const, sum_filter]
    refine sum_le_sum fun e _ => ?_
    split_ifs with h
    · exact avg₂_Bt_le hk hη hη1 hℓ (sum_abs_flp_AB hk hℓ h)
    · rw [hsame e h]
      simp [avg₂]
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ c / k by positivity)
  rw [s3, s0, hsum]
  linarith

end Sys

end Outerplanar.Wecc.Dichotomy
