/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Top.Main

/-!
# The matrix of two lists

For injective `α β : Fin k → C` (two lists of `k` colours) `cm α β` is the matrix with the value `0` at equal
colours, `k / (k - 1) * (1 - 1 / δ)` at two colours which are both missing in the other list, where `δ` is their
number, and `k / (k - 1)` elsewhere. It is admissible (`cm_adm`), it depends only on the pattern of the colours
(`cm_comp`), and it changes by a bounded amount if one colour is replaced (`sum_abs_cm_swap_le`).

## Provenance

Part of the proof in `Outerplanar/Wecc/LinearThreshold.md`. By Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset
open scoped BigOperators

variable {C C' : Type} [DecidableEq C] [DecidableEq C'] {k : ℕ} [NeZero k] {α β : Fin k → C}

/-- The matrix of two lists. -/
noncomputable def cm (α β : Fin k → C) (i j : Fin k) : ℝ :=
  if α i = β j then 0 else if α i ∉ univ.image β ∧ β j ∉ univ.image α then
    (k : ℝ) / (k - 1) * (1 - 1 / (univ.image α \ univ.image β).card) else (k : ℝ) / (k - 1)

/-- The indices whose colours are missing in the other list. -/
def ms (α β : Fin k → C) : Finset (Fin k) := univ.filter fun i => α i ∉ univ.image β

theorem mem_ms {i : Fin k} : i ∈ ms α β ↔ α i ∉ univ.image β := by simp [ms]

theorem card_ms (hα : Function.Injective α) : (ms α β).card = (univ.image α \ univ.image β).card := by
  rw [← card_image_of_injective _ hα]
  congr 1
  ext c
  simp only [ms, mem_image, mem_filter, mem_univ, true_and, mem_sdiff]
  constructor
  · rintro ⟨i, h, rfl⟩; exact ⟨⟨i, rfl⟩, h⟩
  · rintro ⟨⟨i, rfl⟩, h⟩; exact ⟨i, h, rfl⟩

theorem card_ms_comm (hα : Function.Injective α) (hβ : Function.Injective β) :
    (ms α β).card = (ms β α).card := by
  rw [card_ms hα, card_ms hβ]
  exact card_sdiff_comm (by rw [card_image_of_injective _ hα, card_image_of_injective _ hβ])

theorem cm_symm (hα : Function.Injective α) (hβ : Function.Injective β) (i j : Fin k) :
    cm α β i j = cm β α j i := by
  have h := card_ms_comm hα hβ
  rw [card_ms hα, card_ms hβ] at h
  unfold cm
  rw [h]
  by_cases h1 : α i = β j
  · rw [ite_eq_left h1, ite_eq_left h1.symm]
  · have h2 : ¬ β j = α i := fun e => h1 e.symm
    rw [ite_eq_right h1, ite_eq_right h2]
    refine if_congr and_comm rfl rfl

/-- Renaming the colours of both lists. -/
theorem cm_comp {π : C → C'} (hπ : Function.Injective π) :
    cm (fun i => π (α i)) (fun i => π (β i)) = cm α β := by
  have e : ∀ γ : Fin k → C, univ.image (fun i => π (γ i)) = (univ.image γ).image π := fun γ => by
    rw [image_image]; rfl
  funext i j
  unfold cm
  rw [e, e, ← image_sdiff _ _ hπ, card_image_of_injective _ hπ]
  have m : ∀ c (S : Finset C), π c ∈ S.image π ↔ c ∈ S := fun c S => by
    simp only [mem_image]
    exact ⟨fun ⟨a, h1, h2⟩ => hπ h2 ▸ h1, fun h => ⟨c, h, rfl⟩⟩
  simp only [m, hπ.eq_iff]

/-- Renaming the indices. -/
theorem cm_perm (τ τ' : Equiv.Perm (Fin k)) (i j : Fin k) :
    cm (fun i => α (τ i)) (fun i => β (τ' i)) i j = cm α β (τ i) (τ' j) := by
  have e : ∀ (γ : Fin k → C) (τ : Equiv.Perm (Fin k)), univ.image (fun i => γ (τ i)) = univ.image γ := by
    intro γ τ
    ext c; simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, h⟩ => ⟨τ i, h⟩, fun ⟨i, h⟩ => ⟨τ.symm i, by simpa using h⟩⟩
  unfold cm; rw [e, e]

section Bounds

variable (hk : 64 ≤ k) (hα : Function.Injective α) (hβ : Function.Injective β)
include hα hβ

/-- A closed formula. -/
theorem cm_eq (i j : Fin k) : cm α β i j = (k : ℝ) / (k - 1)
    * (1 - (if α i = β j then 1 else 0) - ind (ms α β) i * ind (ms β α) j / (ms α β).card) := by
  unfold cm ind
  rw [card_ms hα]
  by_cases h1 : α i = β j
  · have : i ∉ ms α β := fun h => mem_ms.mp h (h1 ▸ mem_image_of_mem β (mem_univ j))
    simp [h1, this]
  · by_cases h2 : α i ∉ univ.image β ∧ β j ∉ univ.image α
    · have h3 : i ∈ ms α β := mem_ms.mpr h2.1
      have h4 : j ∈ ms β α := mem_ms.mpr h2.2
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h3, ite_eq_left h4]
      ring
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1]
      rw [not_and_or] at h2
      rcases h2 with h2 | h2
      · have h3 : i ∉ ms α β := fun h => h2 (mem_ms.mp h)
        rw [ite_eq_right h3]; ring
      · have h3 : j ∉ ms β α := fun h => h2 (mem_ms.mp h)
        rw [ite_eq_right h3]; ring

/-- The sum of the two correction terms over a row. -/
theorem sum_corr (i : Fin k) : ∑ j, ((if α i = β j then (1 : ℝ) else 0)
    + ind (ms α β) i * ind (ms β α) j / (ms α β).card) = 1 := by
  rw [sum_add_distrib, ← sum_div, ← mul_sum, sum_ind, ← card_ms_comm hα hβ]
  by_cases h : i ∈ ms α β
  · have h1 : ∑ j, (if α i = β j then (1 : ℝ) else 0) = 0 := sum_eq_zero fun j _ =>
      ite_eq_right fun e' : α i = β j => mem_ms.mp h (e' ▸ mem_image_of_mem β (mem_univ j))
    have h2 : ((ms α β).card : ℝ) ≠ 0 := by
      exact_mod_cast (card_pos.mpr ⟨i, h⟩).ne'
    rw [h1, ind, ite_eq_left h]; field_simp; ring
  · have h1 : α i ∈ univ.image β := not_not.mp fun h' => h (mem_ms.mpr h')
    obtain ⟨j₀, -, hj₀⟩ := mem_image.mp h1
    have h2 : ∑ j, (if α i = β j then (1 : ℝ) else 0) = 1 := by
      rw [sum_eq_single j₀]
      · rw [ite_eq_left hj₀.symm]
      · intro j _ hj; exact ite_eq_right fun e => hj (hβ (e.symm.trans hj₀.symm))
      · intro h; exact absurd (mem_univ _) h
    rw [h2, ind, ite_eq_right h]; simp

theorem cm_row [Fact (64 ≤ k)] (i : Fin k) : ∑ j, cm α β i j = k := by
  have hk := (Fact.out : 64 ≤ k)
  have h := sum_corr hα hβ i
  have hk' := hk' hk
  simp only [cm_eq hα hβ, sub_sub]
  rw [← mul_sum, sum_sub_distrib, h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    div_mul_cancel₀ _ (by linarith)]

include hk

theorem cm_nonneg (i j : Fin k) : 0 ≤ cm α β i j := by
  have h1 := one_le_ratio hk
  unfold cm
  split_ifs with h h'
  · exact le_rfl
  · refine mul_nonneg (by linarith) ?_
    rw [sub_nonneg]
    have h2 : 1 ≤ (univ.image α \ univ.image β).card := card_pos.mpr
      ⟨α i, mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ i), h'.1⟩⟩
    rw [div_le_one (by exact_mod_cast h2)]
    exact_mod_cast h2
  · linarith

theorem cm_dev (i : Fin k) : ∑ j, |cm α β i j - 1| ≤ 3 := by
  have hk' := hk' hk
  have h1 := one_le_ratio hk
  have h2 := ratio_le' hk
  have h := sum_corr hα hβ i
  have h3 : ∀ j, |cm α β i j - 1| ≤ ((k : ℝ) / (k - 1) - 1) + (k : ℝ) / (k - 1)
      * ((if α i = β j then (1 : ℝ) else 0) + ind (ms α β) i * ind (ms β α) j / (ms α β).card) := by
    intro j
    have h4 : 0 ≤ (if α i = β j then (1 : ℝ) else 0)
        + ind (ms α β) i * ind (ms β α) j / (ms α β).card :=
      add_nonneg (by split_ifs <;> norm_num) (div_nonneg (mul_nonneg (ind_nonneg _ _) (ind_nonneg _ _))
        (Nat.cast_nonneg _))
    have h5 := mul_nonneg (show 0 ≤ (k : ℝ) / (k - 1) by linarith) h4
    rw [cm_eq hα hβ, abs_le]
    constructor <;> linarith
  refine (sum_le_sum fun j _ => h3 j).trans ?_
  rw [sum_add_distrib, ← mul_sum, h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h4 : (k : ℝ) * ((k : ℝ) / (k - 1) - 1) = (k : ℝ) / (k - 1) := by
    have : (k : ℝ) - 1 ≠ 0 := by linarith
    field_simp; ring
  rw [h4]; linarith

/-- **The matrix of two lists is admissible.** -/
theorem cm_adm : Adm k (cm α β) := by
  have : Fact (64 ≤ k) := ⟨hk⟩
  have h1 := one_le_ratio hk
  refine ⟨cm_nonneg hk hα hβ, fun i j => ?_, cm_row hα hβ, fun j => ?_, cm_dev hk hα hβ, fun j => ?_⟩
  · have h2 := ratio_le hk
    have hk0 : (0 : ℝ) < k := k_pos
    have h3 : (3 / 2 : ℝ) / k ≤ 4 / k := div_le_div_of_nonneg_right (by norm_num) hk0.le
    have h4 : cm α β i j ≤ (k : ℝ) / (k - 1) := by
      unfold cm
      split_ifs with h h'
      · linarith
      · refine mul_le_of_le_one_right (by linarith) ?_
        have : (0 : ℝ) ≤ 1 / ((univ.image α \ univ.image β).card : ℝ) := by positivity
        linarith
      · exact le_rfl
    linarith
  · simp only [cm_symm hα hβ _ j]; exact cm_row hβ hα j
  · simp only [cm_symm hα hβ _ j]; exact cm_dev hk hβ hα j

end Bounds

/-! ### Exchanging two colours -/

/-- Exchanging two colours of a list which contains both is a permutation of the indices. -/
theorem exists_index_swap {p q : C} (hα : Function.Injective α) (hp : p ∈ univ.image α)
    (hq : q ∈ univ.image α) :
    ∃ a b : Fin k, ∀ i, Equiv.swap p q (α i) = α (Equiv.swap a b i) := by
  obtain ⟨i₀, -, rfl⟩ := mem_image.mp hp
  obtain ⟨j₀, -, rfl⟩ := mem_image.mp hq
  refine ⟨i₀, j₀, fun i => ?_⟩
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  by_cases h1 : i = i₀
  · subst h1; simp
  · by_cases h2 : i = j₀
    · subst h2; simp [h1, hα.eq_iff]
    · simp [h1, h2, hα.eq_iff]

theorem swap_of_notMem {p q : C} (hp : p ∉ univ.image α) (hq : q ∉ univ.image α) (i : Fin k) :
    Equiv.swap p q (α i) = α i :=
  Equiv.swap_apply_of_ne_of_ne (fun e => hp (e ▸ mem_image_of_mem _ (mem_univ _)))
    fun e => hq (e ▸ mem_image_of_mem _ (mem_univ _))

/-- Permuting the columns by a transposition of the indices changes an admissible matrix by at most `12`. -/
theorem sum_abs_col_swap_le {M : Fin k → Fin k → ℝ} (hM : Adm k M) (a b : Fin k) :
    ∑ i, ∑ j, |M i (Equiv.swap a b j) - M i j| ≤ 12 := by
  rw [sum_comm]
  have h1 : ∀ c d, ∑ i, |M i c - M i d| ≤ 6 := fun c d => by
    have h2 : ∀ i, |M i c - M i d| ≤ |M i c - 1| + |M i d - 1| := fun i => by
      rw [show M i c - M i d = (M i c - 1) - (M i d - 1) by ring]; exact abs_sub _ _
    refine (sum_le_sum fun i _ => h2 i).trans ?_
    rw [sum_add_distrib]
    linarith [hM.col_dev c, hM.col_dev d]
  have h2 : ∀ j ∉ ({a, b} : Finset (Fin k)), ∑ i, |M i (Equiv.swap a b j) - M i j| = 0 := by
    intro j hj
    rw [mem_insert, mem_singleton, not_or] at hj
    rw [Equiv.swap_apply_of_ne_of_ne hj.1 hj.2]; simp
  rw [← sum_subset (subset_univ ({a, b} : Finset (Fin k))) fun j _ hj => h2 j hj]
  refine (sum_le_sum fun j _ => h1 _ _).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have : ((({a, b} : Finset (Fin k)).card : ℕ) : ℝ) ≤ 2 := by exact_mod_cast card_le_two
  linarith

/-- If one missing colour of `β` is replaced by a missing colour of `α`, the matrix changes by at most `5`. -/
theorem sum_abs_cm_swap_le (hk : 64 ≤ k) {p q : C} (hα : Function.Injective α)
    (hβ : Function.Injective β) (hqα : q ∈ univ.image α) (hpα : p ∉ univ.image α)
    (hpβ : p ∈ univ.image β) (hqβ : q ∉ univ.image β) :
    ∑ i, ∑ j, |cm α (fun j => Equiv.swap p q (β j)) i j - cm α β i j| ≤ 5 := by
  set β' : Fin k → C := fun j => Equiv.swap p q (β j) with hβ'
  have hβi : Function.Injective β' := (Equiv.swap p q).injective.comp hβ
  obtain ⟨i₀, -, hi₀⟩ := mem_image.mp hqα
  obtain ⟨j₀, -, hj₀⟩ := mem_image.mp hpβ
  have hqp : q ≠ p := fun e => hpα (e ▸ hqα)
  have b0 : β' j₀ = q := by simp [hβ', hj₀]
  have b1 : ∀ j, j ≠ j₀ → β' j = β j := fun j hj =>
    Equiv.swap_apply_of_ne_of_ne (fun e => hj (hβ (e.trans hj₀.symm)))
      fun e => hqβ (e ▸ mem_image_of_mem _ (mem_univ _))
  -- the missing colours
  have m1 : ms α β' = (ms α β).erase i₀ := by
    ext i
    simp only [mem_erase, mem_ms, mem_image, mem_univ, true_and, not_exists]
    constructor
    · intro h
      refine ⟨fun e => h j₀ (by rw [b0, e, hi₀]), fun j hj => ?_⟩
      by_cases hjj : j = j₀
      · subst hjj
        exact hpα (by rw [← hj₀, hj]; exact mem_image_of_mem _ (mem_univ _))
      · exact h j (by rw [b1 j hjj, hj])
    · rintro ⟨h1, h2⟩ j hj
      by_cases hjj : j = j₀
      · subst hjj
        rw [b0, ← hi₀] at hj
        exact h1 (hα hj.symm)
      · rw [b1 j hjj] at hj; exact h2 j hj
  have m2 : ms β' α = (ms β α).erase j₀ := by
    ext j
    simp only [mem_erase, mem_ms]
    by_cases hjj : j = j₀
    · subst hjj; rw [b0]; simp [hqα]
    · rw [b1 j hjj]; simp [hjj]
  have i0 : i₀ ∈ ms α β := mem_ms.mpr (by rw [hi₀]; exact hqβ)
  have j0 : j₀ ∈ ms β α := mem_ms.mpr (by rw [hj₀]; exact hpα)
  set S := ms α β with hS
  set S' := ms β α with hS'
  have hSS : S.card = S'.card := card_ms_comm hα hβ
  have hcard : (S.erase i₀).card + 1 = S.card := card_erase_add_one i0
  have hcard' : (S'.erase j₀).card + 1 = S'.card := card_erase_add_one j0
  set d : ℝ := ((S.erase i₀).card : ℝ) with hd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hdS : (S.card : ℝ) = d + 1 := by rw [← hcard]; push_cast; rfl
  have hdS' : ((S'.erase j₀).card : ℝ) = d := by
    have : (S'.erase j₀).card = (S.erase i₀).card := by omega
    rw [hd, this]
  -- the pointwise bound
  have ha := one_le_ratio hk
  have ha' := ratio_le' hk
  set A := (k : ℝ) / (k - 1) with hA
  have key : ∀ i j, |cm α β' i j - cm α β i j| ≤ A * (ind {i₀} i * ind {j₀} j
      + (ind {i₀} i * ind (S'.erase j₀) j + ind (S.erase i₀) i * ind {j₀} j) / (d + 1)
      + ind (S.erase i₀) i * ind (S'.erase j₀) j * (1 / d - 1 / (d + 1))) := by
    intro i j
    rw [cm_eq hα hβi, cm_eq hα hβ, m1, m2, hdS, ← hd, ← mul_sub, abs_mul,
      abs_of_nonneg (show 0 ≤ A by linarith)]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have e1 : (if α i = β' j then (1 : ℝ) else 0)
        = (if α i = β j then 1 else 0) + ind {i₀} i * ind {j₀} j := by
      by_cases hj : j = j₀
      · have e2 : α i ≠ β j := by
          rw [hj, hj₀]; exact fun e => hpα (e ▸ mem_image_of_mem _ (mem_univ _))
        by_cases hi : i = i₀
        · have e3 : α i = β' j := by rw [hi, hj, hi₀, b0]
          have e4 : ind {i₀} i = 1 := ite_eq_left (by rw [hi]; exact mem_singleton_self _)
          have e5 : ind {j₀} j = 1 := ite_eq_left (by rw [hj]; exact mem_singleton_self _)
          rw [ite_eq_left e3, ite_eq_right e2, e4, e5]; norm_num
        · have e3 : α i ≠ β' j := by rw [hj, b0, ← hi₀]; exact fun e => hi (hα e)
          have e4 : ind {i₀} i = 0 := ite_eq_right (by simpa using hi)
          rw [ite_eq_right e3, ite_eq_right e2, e4]; norm_num
      · have e5 : ind {j₀} j = 0 := ite_eq_right (by simpa using hj)
        rw [b1 j hj, e5]; norm_num
    have e2 : ind S i = ind {i₀} i + ind (S.erase i₀) i := by
      by_cases hi : i = i₀
      · rw [hi, ind, ind, ind, ite_eq_left i0, ite_eq_left (mem_singleton_self _),
          ite_eq_right (notMem_erase _ _)]; norm_num
      · simp [ind, hi]
    have e3 : ind S' j = ind {j₀} j + ind (S'.erase j₀) j := by
      by_cases hj : j = j₀
      · rw [hj, ind, ind, ind, ite_eq_left j0, ite_eq_left (mem_singleton_self _),
          ite_eq_right (notMem_erase _ _)]; norm_num
      · simp [ind, hj]
    rw [e1, e2, e3]
    have u := ind_nonneg {i₀} i
    have u' := ind_nonneg {j₀} j
    have v := ind_nonneg (S.erase i₀) i
    have v' := ind_nonneg (S'.erase j₀) j
    have hq' : 0 < d + 1 := by linarith
    have r0 : 0 ≤ 1 / (d + 1) := div_nonneg zero_le_one hq'.le
    have r1 : 1 / (d + 1) ≤ 1 := by rw [div_le_one hq']; linarith
    have hvv : 0 ≤ ind (S.erase i₀) i * ind (S'.erase j₀) j * (1 / d - 1 / (d + 1)) := by
      rcases hd0.eq_or_lt with h | h
      · have h4 : S.erase i₀ = ∅ := card_eq_zero.mp (by
          rw [hd] at h; exact_mod_cast h.symm)
        have h5 : ind (S.erase i₀) i = 0 := ite_eq_right (by rw [h4]; exact notMem_empty _)
        rw [h5, zero_mul, zero_mul]
      · exact mul_nonneg (mul_nonneg v v')
          (sub_nonneg.mpr (one_div_le_one_div_of_le h (by linarith)))
    generalize ind {i₀} i = a at *
    generalize ind {j₀} j = a' at *
    generalize ind (S.erase i₀) i = c at *
    generalize ind (S'.erase j₀) j = c' at *
    have p1 := mul_nonneg u u'
    have p2 : 0 ≤ (a * c' + c * a') / (d + 1) :=
      div_nonneg (add_nonneg (mul_nonneg u v') (mul_nonneg v u')) hq'.le
    have p3 := mul_nonneg p1 r0
    have p4 := mul_le_of_le_one_right p1 r1
    have e4 : ∀ x : ℝ, 1 - (x + a * a') - c * c' / d - (1 - x - (a + c) * (a' + c') / (d + 1))
        = -(a * a') + a * a' * (1 / (d + 1)) + (a * c' + c * a') / (d + 1)
          - c * c' * (1 / d - 1 / (d + 1)) := fun x => by ring
    rw [e4, abs_le]
    constructor <;> linarith
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => key i j).trans ?_
  have hsum : ∑ i, ∑ j, A * (ind {i₀} i * ind {j₀} j
      + (ind {i₀} i * ind (S'.erase j₀) j + ind (S.erase i₀) i * ind {j₀} j) / (d + 1)
      + ind (S.erase i₀) i * ind (S'.erase j₀) j * (1 / d - 1 / (d + 1)))
      = A * (1 + (d + d) / (d + 1) + d * d * (1 / d - 1 / (d + 1))) := by
    simp only [← mul_sum, sum_add_distrib, ← sum_div, ← sum_mul, sum_ind, hdS', card_singleton,
      Nat.cast_one, ← hd]
    ring
  rw [hsum]
  have h1 : (d + d) / (d + 1) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h2 : d * d * (1 / d - 1 / (d + 1)) ≤ 1 := by
    rcases hd0.eq_or_lt with h | h
    · rw [← h]; simp
    · have : d * d * (1 / d - 1 / (d + 1)) = d / (d + 1) := by field_simp; ring
      rw [this, div_le_one (by linarith)]; linarith
  have h3 := mul_le_mul_of_nonneg_left (show 1 + (d + d) / (d + 1) + d * d * (1 / d - 1 / (d + 1)) ≤ 4 by
    linarith) (show 0 ≤ A by linarith)
  linarith

end Outerplanar.Wecc.Dichotomy
