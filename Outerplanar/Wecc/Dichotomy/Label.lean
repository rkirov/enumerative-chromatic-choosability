/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Linarith

/-!
# Simultaneous labels with small total discrepancy

`exists_labels`: for lists of size `k` at the vertices and any finite set `E` of pairs of vertices
there are bijections `lab v : Fin k → L v` such that

  `∑ e ∈ E, #{i | lab e.1 i ≠ lab e.2 i} ≤ (1 + 4 √k) ∑ e ∈ E, #(L e.1 \ L e.2)`.

The sharper theorem `exists_labels_harm` replaces `4 √k` by twice the harmonic sum.
The colours are processed one after another. Each colour carries one ordering of the labels, used
by all the lists containing it, and every list gives it the first label that is still free. The
sets of free labels of two lists differ in total by at most the number of exceptional colours of
the pair (`card_symmDiff_erase_first`), so the probability of a mismatch at a common colour is
bounded by that number divided by the number of free labels. Instead of averaging over all
orderings at once, the ordering of each colour is chosen by an averaging argument when the colour
is processed.

## Provenance

`Outerplanar/Wecc/MinorDichotomy.md`, §4, refereed in
`ai_research_notes/REFEREE_MINOR_DICHOTOMY.md`. Here the invariant is proved directly for two
arbitrary lists rather than along a chain of single exchanges, and the colours may be processed in
any order. Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset
open scoped symmDiff

variable {k : ℕ} [NeZero k]

/-! ### The first free label -/

/-- The element of `F` that comes first in the ordering `σ`. -/
noncomputable def first (σ : Equiv.Perm (Fin k)) (F : Finset (Fin k)) : Fin k :=
  if h : F.Nonempty then (F.exists_min_image σ h).choose else 0

theorem first_spec (σ : Equiv.Perm (Fin k)) {F : Finset (Fin k)} (h : F.Nonempty) :
    first σ F ∈ F ∧ ∀ b ∈ F, σ (first σ F) ≤ σ b := by
  rw [first, dite_eq_left h]
  exact (F.exists_min_image σ h).choose_spec

theorem first_eq (σ : Equiv.Perm (Fin k)) {F : Finset (Fin k)} {a : Fin k} (ha : a ∈ F)
    (h : ∀ b ∈ F, σ a ≤ σ b) : first σ F = a := by
  obtain ⟨h1, h2⟩ := first_spec σ ⟨a, ha⟩
  exact σ.injective (le_antisymm (h2 a ha) (h _ h1))

/-- Two sets with the first element of their union in common have the same first element. -/
theorem first_union_mem {σ : Equiv.Perm (Fin k)} {F F' : Finset (Fin k)} (hF : F.Nonempty)
    (hne : first σ F ≠ first σ F') : first σ (F ∪ F') ∈ F ∆ F' := by
  obtain ⟨h1, h2⟩ := first_spec σ (hF.mono (Finset.subset_union_left (s₂ := F')))
  rw [Finset.mem_symmDiff]
  by_contra hcon
  have h3 : first σ (F ∪ F') ∈ F ∧ first σ (F ∪ F') ∈ F' := by
    rcases Finset.mem_union.mp h1 with h | h <;> tauto
  exact hne ((first_eq σ h3.1 fun b hb => h2 b (Finset.mem_union_left _ hb)).trans
    (first_eq σ h3.2 fun b hb => h2 b (Finset.mem_union_right _ hb)).symm)

/-- The first element is uniform: the number of orderings with a prescribed first element. -/
theorem card_first_eq {A : Finset (Fin k)} {a : Fin k} (ha : a ∈ A) :
    (univ.filter fun σ => first σ A = a).card * A.card
      = Fintype.card (Equiv.Perm (Fin k)) := by
  have hsym : ∀ b ∈ A, (univ.filter fun σ => first σ A = b).card
      = (univ.filter fun σ => first σ A = a).card := by
    intro b hb
    have hsw : ∀ (c : Fin k), c ∈ A → Equiv.swap a b c ∈ A := by
      intro c hc
      rw [Equiv.swap_apply_def]
      split_ifs <;> assumption
    have hstep : ∀ σ : Equiv.Perm (Fin k),
        first ((Equiv.swap a b).trans σ) A = Equiv.swap a b (first σ A) := by
      intro σ
      obtain ⟨h1, h2⟩ := first_spec σ ⟨a, ha⟩
      refine first_eq _ (hsw _ h1) fun c hc => ?_
      simp only [Equiv.trans_apply, Equiv.swap_apply_self]
      exact h2 _ (hsw c hc)
    have hinv : ∀ σ : Equiv.Perm (Fin k),
        (Equiv.swap a b).trans ((Equiv.swap a b).trans σ) = σ := by
      intro σ; ext c; simp
    refine Finset.card_nbij' (fun σ => (Equiv.swap a b).trans σ)
      (fun σ => (Equiv.swap a b).trans σ) ?_ ?_ (fun σ _ => hinv σ) (fun σ _ => hinv σ)
    · intro σ hσ
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
      rw [hstep, hσ, Equiv.swap_apply_right]
    · intro σ hσ
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
      rw [hstep, hσ, Equiv.swap_apply_left]
  have htot := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Equiv.Perm (Fin k))))
    (t := A) (f := fun σ => first σ A) fun σ _ => (first_spec σ ⟨a, ha⟩).1
  rw [Finset.sum_congr rfl hsym, Finset.sum_const, smul_eq_mul, Finset.card_univ] at htot
  rw [htot, mul_comm]

/-- The number of orderings at which the first free labels of two sets differ. -/
theorem card_mismatch_le {F F' : Finset (Fin k)} (hF : F.Nonempty) :
    ((univ.filter fun σ => first σ F ≠ first σ F').card : ℝ)
      ≤ (F ∆ F').card / F.card * Fintype.card (Equiv.Perm (Fin k)) := by
  set A := F ∪ F' with hA
  have hFA : F ⊆ A := Finset.subset_union_left
  have hDA : F ∆ F' ⊆ A := by
    intro x hx
    rw [Finset.mem_symmDiff] at hx
    rw [hA, Finset.mem_union]; tauto
  have h1 : (univ.filter fun σ => first σ F ≠ first σ F').card
      ≤ ∑ a ∈ F ∆ F', (univ.filter fun σ => first σ A = a).card := by
    rw [← Finset.card_biUnion]
    · refine Finset.card_le_card fun σ hσ => ?_
      rw [Finset.mem_filter] at hσ
      rw [Finset.mem_biUnion]
      exact ⟨_, first_union_mem hF hσ.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro σ h h'
      rw [Finset.mem_filter] at h h'
      exact hab (h.2.symm.trans h'.2)
  have hFpos : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  have hAF : (F.card : ℝ) ≤ A.card := by exact_mod_cast Finset.card_le_card hFA
  have hApos : (0 : ℝ) < A.card := hFpos.trans_le hAF
  have h2 : ∀ a ∈ F ∆ F', ((univ.filter fun σ => first σ A = a).card : ℝ)
      ≤ (Fintype.card (Equiv.Perm (Fin k)) : ℝ) / F.card := by
    intro a ha
    have h3 : ((univ.filter fun σ => first σ A = a).card : ℝ) * A.card
        = Fintype.card (Equiv.Perm (Fin k)) := by exact_mod_cast card_first_eq (hDA ha)
    rw [le_div_iff₀ hFpos, ← h3]
    exact mul_le_mul_of_nonneg_left hAF (Nat.cast_nonneg _)
  calc ((univ.filter fun σ => first σ F ≠ first σ F').card : ℝ)
      ≤ ∑ a ∈ F ∆ F', ((univ.filter fun σ => first σ A = a).card : ℝ) := by exact_mod_cast h1
    _ ≤ ∑ _a ∈ F ∆ F', (Fintype.card (Equiv.Perm (Fin k)) : ℝ) / F.card := Finset.sum_le_sum h2
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-! ### The free sets -/

section Card

variable {α : Type} [DecidableEq α]

theorem card_symmDiff_erase_le (A B : Finset α) (a : α) :
    (A.erase a ∆ B).card ≤ (A ∆ B).card + 1 := by
  refine (Finset.card_le_card (t := insert a (A ∆ B)) fun x hx => ?_).trans
    (Finset.card_insert_le _ _)
  simp only [Finset.mem_symmDiff, Finset.mem_erase, Finset.mem_insert] at hx ⊢
  tauto

theorem card_symmDiff_erase_lt {A B : Finset α} {a : α} (hA : a ∈ A) (hB : a ∉ B) :
    (A.erase a ∆ B).card + 1 ≤ (A ∆ B).card := by
  have h : a ∉ A.erase a ∆ B := by
    simp [Finset.mem_symmDiff, hB]
  rw [← Finset.card_insert_of_notMem h]
  refine Finset.card_le_card fun x hx => ?_
  simp only [Finset.mem_symmDiff, Finset.mem_erase, Finset.mem_insert] at hx ⊢
  rcases hx with rfl | hx
  · tauto
  · by_cases hxa : x = a
    · subst hxa; tauto
    · tauto

end Card

/-- Removing the first labels of both sets does not increase their difference. -/
theorem card_symmDiff_erase_first (σ : Equiv.Perm (Fin k)) {F F' : Finset (Fin k)}
    (hF : F.Nonempty) (hF' : F'.Nonempty) :
    (F.erase (first σ F) ∆ F'.erase (first σ F')).card ≤ (F ∆ F').card := by
  by_cases h : first σ F = first σ F'
  · rw [h]
    refine Finset.card_le_card fun x hx => ?_
    simp only [Finset.mem_symmDiff, Finset.mem_erase] at hx ⊢
    tauto
  · obtain ⟨h1, h2⟩ := first_spec σ hF
    obtain ⟨h3, h4⟩ := first_spec σ hF'
    by_cases hc : first σ F ∈ F'
    · have hc' : first σ F' ∉ F := fun h5 =>
        h (σ.injective (le_antisymm (h2 _ h5) (h4 _ hc)))
      have e1 := card_symmDiff_erase_le F (F'.erase (first σ F')) (first σ F)
      have e2 := card_symmDiff_erase_lt h3 hc'
      rw [symmDiff_comm F] at e1
      rw [symmDiff_comm F]
      omega
    · have e1 := card_symmDiff_erase_le F' (F.erase (first σ F)) (first σ F')
      have e2 := card_symmDiff_erase_lt h1 hc
      rw [symmDiff_comm] at e1
      rw [symmDiff_comm F'] at e1
      omega

/-! ### Harmonic sums -/

/-- The harmonic sum. -/
noncomputable def harm (m : ℕ) : ℝ := ∑ j ∈ range m, 1 / ((j : ℝ) + 1)

theorem harm_nonneg (m : ℕ) : 0 ≤ harm m := Finset.sum_nonneg fun j _ => by positivity

theorem harm_succ (m : ℕ) : harm (m + 1) = harm m + 1 / ((m : ℝ) + 1) := Finset.sum_range_succ _ _

theorem harm_le (m : ℕ) : harm m ≤ 2 * √m := by
  induction m with
  | zero => simp [harm]
  | succ m ih =>
    rw [harm_succ]
    have hr : 0 ≤ √(m : ℝ) := Real.sqrt_nonneg _
    have hr2 : √(m : ℝ) ^ 2 = m := Real.sq_sqrt (Nat.cast_nonneg m)
    have hs2 : √((m + 1 : ℕ) : ℝ) ^ 2 = m + 1 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring
    have hs1 : 1 ≤ √((m + 1 : ℕ) : ℝ) := by
      rw [Real.one_le_sqrt]; push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    set r := √(m : ℝ)
    set s := √((m + 1 : ℕ) : ℝ)
    have hrs : r ≤ s := by nlinarith
    have h1 : 1 / ((m : ℝ) + 1) ≤ 2 * (s - r) := by
      rw [← hs2, div_le_iff₀ (by positivity)]
      have h2 : (s - r) * (s + r) = 1 := by nlinarith
      have h3 : (s - r) * (s + r) ≤ (s - r) * (2 * s ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
      nlinarith
    linarith

/-! ### Processing the colours -/

variable {V : Type}

/-- The choice of one ordering: the total number of mismatches is at most its mean. -/
theorem exists_order (E : Finset (V × V)) (p : V × V → Prop) [DecidablePred p]
    (F : V → Finset (Fin k)) (β : V × V → ℝ)
    (hF : ∀ e ∈ E, p e → (F e.1).Nonempty ∧ ((F e.1 ∆ F e.2).card : ℝ) / (F e.1).card ≤ β e) :
    ∃ σ : Equiv.Perm (Fin k),
      ∑ e ∈ E, (if p e ∧ first σ (F e.1) ≠ first σ (F e.2) then (1 : ℝ) else 0)
        ≤ ∑ e ∈ E, if p e then β e else 0 := by
  classical
  have hN : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin k)) := by exact_mod_cast Fintype.card_pos
  have key : ∑ σ : Equiv.Perm (Fin k),
      ∑ e ∈ E, (if p e ∧ first σ (F e.1) ≠ first σ (F e.2) then (1 : ℝ) else 0)
      ≤ ∑ _σ : Equiv.Perm (Fin k), ∑ e ∈ E, if p e then β e else 0 := by
    rw [Finset.sum_comm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    by_cases hp : p e
    · obtain ⟨h1, h2⟩ := hF e he hp
      simp only [hp, true_and, ite_true, Finset.sum_boole]
      refine (card_mismatch_le h1).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left h2 hN.le
    · simp [hp]
  obtain ⟨σ, -, hσ⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty key
  exact ⟨σ, hσ⟩

/-- **The labelling process.** Labels for the colours of `T` from the free sets `F v`, with total
number of mismatches at common colours at most `∑ e, B e * harm (#common colours in T)`, where
`B e` bounds the current difference of the free sets plus the exceptional colours still to come. -/
theorem exists_process [DecidableEq V] (E : Finset (V × V)) (L : V → Finset ℕ) (B : V × V → ℕ)
    (T : Finset ℕ) : ∀ F : V → Finset (Fin k), (∀ v, (F v).card = (L v ∩ T).card) →
      (∀ e ∈ E, (F e.1 ∆ F e.2).card + ((L e.1 ∆ L e.2) ∩ T).card ≤ B e) →
      ∃ g : V → ℕ → Fin k, (∀ v, ∀ c ∈ L v ∩ T, g v c ∈ F v) ∧
        (∀ v, ∀ c ∈ L v ∩ T, ∀ d ∈ L v ∩ T, g v c = g v d → c = d) ∧
        ∑ e ∈ E, (((L e.1 ∩ L e.2 ∩ T).filter fun c => g e.1 c ≠ g e.2 c).card : ℝ)
          ≤ ∑ e ∈ E, B e * harm (L e.1 ∩ L e.2 ∩ T).card := by
  induction T using Finset.induction_on with
  | empty => intro F _ _; exact ⟨fun _ _ => 0, by simp, by simp, by simp [harm]⟩
  | insert c T hc ih =>
    intro F hcard hB
    -- sizes
    have hin : ∀ X : Finset ℕ, c ∈ X → (X ∩ insert c T).card = (X ∩ T).card + 1 := by
      intro X hX
      rw [Finset.inter_insert_of_mem hX, Finset.card_insert_of_notMem]
      exact fun h => hc (Finset.mem_inter.mp h).2
    have hout : ∀ X : Finset ℕ, c ∉ X → X ∩ insert c T = X ∩ T := fun X hX =>
      Finset.inter_insert_of_notMem hX
    have hne : ∀ v, c ∈ L v → (F v).Nonempty := by
      intro v hv
      rw [← Finset.card_pos, hcard, hin _ hv]; omega
    obtain ⟨σ, hσ⟩ := exists_order E (fun e => c ∈ L e.1 ∩ L e.2) F
      (fun e => B e * (1 / (((L e.1 ∩ L e.2 ∩ T).card : ℝ) + 1))) (by
        intro e he hce
        obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hce
        refine ⟨hne _ h1, ?_⟩
        rw [mul_one_div]
        have h3 : (F e.1 ∆ F e.2).card ≤ B e := (Nat.le_add_right _ _).trans (hB e he)
        have h4 : (L e.1 ∩ L e.2 ∩ T).card + 1 ≤ (F e.1).card := by
          rw [hcard, hin _ h1]
          exact Nat.succ_le_succ (Finset.card_le_card
            (Finset.inter_subset_inter_right Finset.inter_subset_left))
        exact div_le_div₀ (Nat.cast_nonneg _) (by exact_mod_cast h3) (by positivity)
          (by exact_mod_cast h4))
    set F' : V → Finset (Fin k) := fun v =>
      if c ∈ L v then (F v).erase (first σ (F v)) else F v with hF'
    have hF'in : ∀ v, c ∈ L v → F' v = (F v).erase (first σ (F v)) := fun v hv => ite_eq_left hv
    have hF'out : ∀ v, c ∉ L v → F' v = F v := fun v hv => ite_eq_right hv
    obtain ⟨g, hg1, hg2, hg3⟩ := ih F' (by
      intro v
      by_cases hv : c ∈ L v
      · rw [hF'in v hv, Finset.card_erase_of_mem (first_spec σ (hne v hv)).1, hcard, hin _ hv]
        rfl
      · rw [hF'out v hv, hcard, hout _ hv]) (by
      intro e he
      have h0 := hB e he
      by_cases h1 : c ∈ L e.1 <;> by_cases h2 : c ∈ L e.2
      · rw [hF'in _ h1, hF'in _ h2]
        rw [hout _ (by simp [Finset.mem_symmDiff, h1, h2])] at h0
        have := card_symmDiff_erase_first σ (hne _ h1) (hne _ h2)
        omega
      · rw [hF'in _ h1, hF'out _ h2]
        rw [hin _ (by simp [Finset.mem_symmDiff, h1, h2])] at h0
        have := card_symmDiff_erase_le (F e.1) (F e.2) (first σ (F e.1))
        omega
      · rw [hF'out _ h1, hF'in _ h2]
        rw [hin _ (by simp [Finset.mem_symmDiff, h1, h2])] at h0
        have := card_symmDiff_erase_le (F e.2) (F e.1) (first σ (F e.2))
        rw [symmDiff_comm (F e.1)] at h0 ⊢
        omega
      · rw [hF'out _ h1, hF'out _ h2]
        rw [hout _ (by simp [Finset.mem_symmDiff, h1, h2])] at h0
        exact h0)
    have hT : ∀ d ∈ T, d ≠ c := fun d hd h => hc (h ▸ hd)
    have hsub : ∀ v, F' v ⊆ F v := by
      intro v
      by_cases hv : c ∈ L v
      · rw [hF'in v hv]; exact Finset.erase_subset _ _
      · rw [hF'out v hv]
    have hsplit : ∀ v, ∀ d ∈ L v ∩ insert c T, d = c ∧ c ∈ L v ∨ d ≠ c ∧ d ∈ L v ∩ T := by
      intro v d hd
      simp only [Finset.mem_inter, Finset.mem_insert] at hd ⊢
      rcases hd with ⟨h1, rfl | h2⟩
      · exact Or.inl ⟨rfl, h1⟩
      · exact Or.inr ⟨hT d h2, h1, h2⟩
    have hnew : ∀ v, c ∈ L v → ∀ d ∈ L v ∩ T, g v d ≠ first σ (F v) := by
      intro v hv d hd h
      have := hg1 v d hd
      rw [hF'in v hv, h] at this
      exact Finset.notMem_erase _ _ this
    refine ⟨fun v d => if d = c then first σ (F v) else g v d, ?_, ?_, ?_⟩
    · intro v d hd
      rcases hsplit v d hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [h1, ite_true]; exact (first_spec σ (hne v h2)).1
      · simp only [h1, ite_false]; exact hsub v (hg1 v d h2)
    · intro v d hd d' hd' h
      rcases hsplit v d hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases hsplit v d' hd' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · rw [h1, h1']
      · simp only [h1, h1', ite_true, ite_false] at h
        exact absurd h.symm (hnew v h2 d' h2')
      · simp only [h1, h1', ite_true, ite_false] at h
        exact absurd h (hnew v h2' d h2)
      · simp only [h1, h1', ite_false] at h
        exact hg2 v d h2 d' h2' h
    · refine le_trans (b := ∑ e ∈ E,
          ((if c ∈ L e.1 ∩ L e.2 ∧ first σ (F e.1) ≠ first σ (F e.2) then (1 : ℝ) else 0)
          + (((L e.1 ∩ L e.2 ∩ T).filter fun c => g e.1 c ≠ g e.2 c).card : ℝ))) ?_ ?_
      · refine Finset.sum_le_sum fun e _ => ?_
        by_cases hce : c ∈ L e.1 ∩ L e.2 ∧ first σ (F e.1) ≠ first σ (F e.2)
        · rw [ite_eq_left hce, add_comm]
          refine le_trans (Nat.cast_le.mpr (Finset.card_le_card (t := insert c
            ((L e.1 ∩ L e.2 ∩ T).filter fun c => g e.1 c ≠ g e.2 c)) fun d hd => ?_))
            (by exact_mod_cast Finset.card_insert_le _ _)
          simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_insert] at hd ⊢
          by_cases hdc : d = c
          · exact Or.inl hdc
          · simp only [hdc, ite_false, false_or] at hd
            exact Or.inr hd
        · rw [ite_eq_right hce, zero_add]
          refine Nat.cast_le.mpr (Finset.card_le_card fun d hd => ?_)
          simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_insert] at hd hce ⊢
          by_cases hdc : d = c
          · subst hdc
            simp only [ite_true] at hd
            exact absurd ⟨hd.1.1, hd.2⟩ hce
          · simp only [hdc, ite_false, false_or] at hd
            exact hd
      · rw [Finset.sum_add_distrib]
        refine (add_le_add hσ hg3).trans ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun e _ => ?_
        by_cases hce : c ∈ L e.1 ∩ L e.2
        · rw [ite_eq_left hce, hin _ hce, harm_succ]
          exact le_of_eq (by ring)
        · rw [ite_eq_right hce, hout _ hce, zero_add]

theorem harm_mono : Monotone harm := by
  apply monotone_nat_of_le_succ
  intro n
  rw [harm_succ]
  exact le_add_of_nonneg_right (by positivity)

/-- **Simultaneous labels** (11). -/
theorem exists_labels_harm [Fintype V] [DecidableEq V] (E : Finset (V × V)) (L : V → Finset ℕ)
    (hL : ∀ v, (L v).card = k) :
    ∃ lab : V → Fin k → ℕ, (∀ v, Function.Injective (lab v)) ∧
      (∀ v, univ.image (lab v) = L v) ∧
      ∑ e ∈ E, ((univ.filter fun i => lab e.1 i ≠ lab e.2 i).card : ℝ)
        ≤ (1 + 2 * harm k) * ∑ e ∈ E, ((L e.1 \ L e.2).card : ℝ) := by
  classical
  set T : Finset ℕ := univ.biUnion L with hT
  have hLT : ∀ v, L v ∩ T = L v := fun v =>
    Finset.inter_eq_left.mpr (Finset.subset_biUnion_of_mem L (Finset.mem_univ v))
  obtain ⟨g, -, hg2, hg3⟩ := exists_process (k := k) E L
    (fun e => ((L e.1 ∆ L e.2) ∩ T).card) T (fun _ => univ)
    (fun v => by rw [hLT, hL]; simp) (fun e _ => by simp)
  simp only [hLT] at hg2
  have himg : ∀ v, (L v).image (g v) = univ := fun v => by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn (fun c hc d hd h => hg2 v c hc d hd h), hL, Fintype.card_fin]
  have hsurj : ∀ v i, ∃ c ∈ L v, g v c = i := fun v i =>
    Finset.mem_image.mp (himg v ▸ Finset.mem_univ i)
  choose lab hlab1 hlab2 using hsurj
  have hinj : ∀ v, Function.Injective (lab v) := fun v i j h => by
    rw [← hlab2 v i, h, hlab2]
  refine ⟨lab, hinj, fun v => ?_, ?_⟩
  · refine Finset.eq_of_subset_of_card_le (fun c hc => ?_) ?_
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc
      exact hlab1 v i
    · rw [Finset.card_image_of_injective _ (hinj v), hL]; simp
  · have h1 : ∀ e ∈ E, ((univ.filter fun i => lab e.1 i ≠ lab e.2 i).card : ℝ)
        ≤ ((L e.1 \ L e.2).card : ℝ)
          + (((L e.1 ∩ L e.2 ∩ T).filter fun c => g e.1 c ≠ g e.2 c).card : ℝ) := by
      intro e _
      rw [← Finset.card_image_of_injective _ (hinj e.1)]
      refine le_trans (Nat.cast_le.mpr (Finset.card_le_card (t := (L e.1 \ L e.2) ∪
        (L e.1 ∩ L e.2 ∩ T).filter fun c => g e.1 c ≠ g e.2 c) fun c hc => ?_))
        (by exact_mod_cast Finset.card_union_le _ _)
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
      rw [Finset.mem_filter] at hi
      have hm := hlab1 e.1 i
      by_cases h2 : lab e.1 i ∈ L e.2
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, fun h => hi.2 ?_⟩)
        · refine Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hm, h2⟩, ?_⟩
          rw [← hLT e.1] at hm
          exact (Finset.mem_inter.mp hm).2
        · refine hg2 e.2 _ h2 _ (hlab1 e.2 i) ?_
          rw [← h, hlab2, hlab2]
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hm, h2⟩)
    have h2 : ∀ e ∈ E, (((L e.1 ∆ L e.2) ∩ T).card : ℝ) * harm (L e.1 ∩ L e.2 ∩ T).card
        ≤ 2 * harm k * ((L e.1 \ L e.2).card : ℝ) := by
      intro e _
      have hs : (((L e.1 ∆ L e.2) ∩ T).card : ℝ) ≤ 2 * ((L e.1 \ L e.2).card : ℝ) := by
        have hle : ((L e.1 ∆ L e.2) ∩ T).card ≤ (L e.1 \ L e.2).card + (L e.2 \ L e.1).card :=
          (Finset.card_le_card Finset.inter_subset_left).trans (Finset.card_union_le _ _)
        have heq := Finset.card_sdiff_comm ((hL e.1).trans (hL e.2).symm)
        rw [← heq] at hle
        have : ((L e.1 ∆ L e.2) ∩ T).card ≤ 2 * (L e.1 \ L e.2).card := by omega
        exact_mod_cast this
      have hh : harm (L e.1 ∩ L e.2 ∩ T).card ≤ harm k := by
        apply harm_mono
        rw [← hL e.1]
        exact Finset.card_le_card (Finset.inter_subset_left.trans Finset.inter_subset_left)
      calc _ ≤ (2 * ((L e.1 \ L e.2).card : ℝ)) * harm k :=
            mul_le_mul hs hh (harm_nonneg _) (by positivity)
        _ = _ := by ring
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, add_mul, one_mul, Finset.mul_sum]
    exact add_le_add le_rfl (hg3.trans (Finset.sum_le_sum h2))

/-- **Simultaneous labels** (11). -/
theorem exists_labels [Fintype V] [DecidableEq V] (E : Finset (V × V)) (L : V → Finset ℕ)
    (hL : ∀ v, (L v).card = k) :
    ∃ lab : V → Fin k → ℕ, (∀ v, Function.Injective (lab v)) ∧
      (∀ v, univ.image (lab v) = L v) ∧
      ∑ e ∈ E, ((univ.filter fun i => lab e.1 i ≠ lab e.2 i).card : ℝ)
        ≤ (1 + 4 * √k) * ∑ e ∈ E, ((L e.1 \ L e.2).card : ℝ) := by
  obtain ⟨lab, hi, he, hd⟩ := exists_labels_harm E L hL
  refine ⟨lab, hi, he, hd.trans (mul_le_mul_of_nonneg_right ?_ ?_)⟩
  · linarith [harm_le k]
  · exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

end Outerplanar.Wecc.Dichotomy
