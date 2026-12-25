/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Top.Move

/-!
# Inserting the colours one at a time

Lists of `k` natural numbers are transformed into equal lists. Let `lev S c` be the number of elements of `S` below
`c`. The colours `m = 0, 1, …` are treated in turn: in the lists containing `m`, this colour is replaced by the new
colour `inr (lev S m)`. This is done for the lists with `lev S m = 0` first, then for those with
`lev S m = 1`, and so on. The lists at time `(m, j)` are `st L lab m j`. At the end all lists are
`{inr 0, …, inr (k - 1)}`.

The step from `(m, j)` to `(m, j + 1)` replaces one colour as in `Move.lean`. For given `m`, an edge is charged
only if `m` lies in exactly one of its two lists. For such an edge the terms of all `j` are estimated together,
because every other edge is of the kind `B Z` for at most one `j`. Hence the total change is bounded by the sum over
the edges of the number of colours in one list and not in the other (`insertion`), without any factor depending on
`k`.

## Provenance

Part of the proof in `Outerplanar/Wecc/LinearThreshold.md`. By Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset
open scoped BigOperators

/-! ### Levels -/

/-- The number of elements below `c`. -/
def lev (S : Finset ℕ) (c : ℕ) : ℕ := (S.filter (· < c)).card

theorem lev_lt {S : Finset ℕ} {c : ℕ} (hc : c ∈ S) : lev S c < S.card :=
  card_lt_card ⟨filter_subset _ _, fun h => by simpa using h hc⟩

theorem lev_lt_lev {S : Finset ℕ} {c d : ℕ} (hc : c ∈ S) (h : c < d) : lev S c < lev S d := by
  refine card_lt_card ⟨fun a ha => ?_, fun h' => ?_⟩
  · obtain ⟨h1, h2⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨h1, h2.trans h⟩
  · have := h' (mem_filter.mpr ⟨hc, h⟩)
    simp at this

theorem lev_injOn (S : Finset ℕ) : Set.InjOn (lev S) S := by
  intro c hc d hd h
  rcases lt_trichotomy c d with h' | h' | h'
  · exact absurd h (lev_lt_lev hc h').ne
  · exact h'
  · exact absurd h (lev_lt_lev hd h').ne'

/-- Every smaller number is a level. -/
theorem exists_lev {S : Finset ℕ} {m j : ℕ} (h : j < lev S m) : ∃ c ∈ S, c < m ∧ lev S c = j := by
  have h1 : (S.filter (· < m)).image (lev S) = range (lev S m) := by
    refine eq_of_subset_of_card_le (fun a ha => ?_) ?_
    · obtain ⟨c, hc, rfl⟩ := mem_image.mp ha
      obtain ⟨h1, h2⟩ := mem_filter.mp hc
      exact mem_range.mpr (lev_lt_lev h1 h2)
    · rw [card_range, card_image_of_injOn ((lev_injOn S).mono fun c hc => (mem_filter.mp hc).1)]
      exact le_rfl
  have h2 : j ∈ (S.filter (· < m)).image (lev S) := by rw [h1]; exact mem_range.mpr h
  obtain ⟨c, hc, hj⟩ := mem_image.mp h2
  exact ⟨c, (mem_filter.mp hc).1, (mem_filter.mp hc).2, hj⟩

/-- The colour `c` of the list `S` at time `(m, j)`. -/
def cl (S : Finset ℕ) (m j c : ℕ) : ℕ ⊕ ℕ :=
  if c < m ∨ (c = m ∧ lev S m < j) then Sum.inr (lev S c) else Sum.inl c

theorem cl_injOn (S : Finset ℕ) (m j : ℕ) : Set.InjOn (cl S m j) S := by
  intro c hc d hd h
  unfold cl at h
  split_ifs at h
  · exact lev_injOn S hc hd (Sum.inr.inj h)
  · exact Sum.inl.inj h

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k] {G : SimpleGraph V} {t : ℕ}
  {E : Finset (V × V)} {L : V → Finset ℕ} {lab : V → Fin k → ℕ} {m j : ℕ} {v : V} {η : ℝ}

/-- The lists at time `(m, j)`. -/
def st (L : V → Finset ℕ) (lab : V → Fin k → ℕ) (m j : ℕ) (v : V) (i : Fin k) : ℕ ⊕ ℕ :=
  cl (L v) m j (lab v i)

section Lists

variable (hinj : ∀ v, Function.Injective (lab v)) (himg : ∀ v, univ.image (lab v) = L v)
include himg

theorem lab_mem (v : V) (i : Fin k) : lab v i ∈ L v := himg v ▸ mem_image_of_mem _ (mem_univ i)

theorem exists_lab {c : ℕ} (hc : c ∈ L v) : ∃ i, lab v i = c := by
  rw [← himg v] at hc
  obtain ⟨i, -, hi⟩ := mem_image.mp hc
  exact ⟨i, hi⟩

theorem inl_mem : Sum.inl m ∈ univ.image (st L lab m j v) ↔ m ∈ L v ∧ j ≤ lev (L v) m := by
  rw [mem_image]
  constructor
  · rintro ⟨i, -, h⟩
    unfold st cl at h
    split_ifs at h with h'
    have h1 := Sum.inl.inj h
    rw [h1] at h'
    refine ⟨h1 ▸ lab_mem himg v i, ?_⟩
    by_contra h2
    exact h' (Or.inr ⟨rfl, not_le.mp h2⟩)
  · rintro ⟨h1, h2⟩
    obtain ⟨i, rfl⟩ := exists_lab himg h1
    refine ⟨i, mem_univ _, ?_⟩
    unfold st cl
    exact ite_eq_right (by simp [h2])

theorem inr_mem : Sum.inr j ∈ univ.image (st L lab m j v) ↔ j < lev (L v) m := by
  rw [mem_image]
  constructor
  · rintro ⟨i, -, h⟩
    unfold st cl at h
    split_ifs at h with h'
    have h1 := Sum.inr.inj h
    rcases h' with h' | ⟨h2, h3⟩
    · rw [← h1]; exact lev_lt_lev (lab_mem himg v i) h'
    · rw [h2] at h1; omega
  · intro h
    obtain ⟨c, hc, h1, h2⟩ := exists_lev h
    obtain ⟨i, rfl⟩ := exists_lab himg hc
    exact ⟨i, mem_univ _, by unfold st cl; rw [ite_eq_left (Or.inl h1), h2]⟩

theorem inA_iff : InA (Sum.inl m) (Sum.inr j) (st L lab m j v) ↔ j < lev (L v) m ∧ m ∉ L v := by
  rw [InA, inl_mem himg, inr_mem himg]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 ⟨h, h1.le⟩⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 h.1⟩

theorem inB_iff : InB (Sum.inl m) (Sum.inr j) (st L lab m j v) ↔ lev (L v) m = j ∧ m ∈ L v := by
  rw [InB, inl_mem himg, inr_mem himg]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h2, by omega⟩, by omega⟩

theorem inZ_iff : InZ (Sum.inl m) (Sum.inr j) (st L lab m j v) ↔ j < lev (L v) m ∧ m ∈ L v := by
  rw [InZ, inl_mem himg, inr_mem himg]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h3, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h2, h1.le⟩, h1⟩

/-- **The step in time is the replacement of one colour.** -/
theorem st_succ (v : V) :
    nw (Sum.inl m) (Sum.inr j) (st L lab m j) v = st L lab m (j + 1) v := by
  funext i
  have hi := lab_mem himg v i
  unfold nw
  by_cases h : InB (Sum.inl m) (Sum.inr j) (st L lab m j v)
  · obtain ⟨h1, h2⟩ := (inB_iff himg).mp h
    simp only [h, decide_true, flp, ite_true, st, cl]
    rcases lt_trichotomy (lab v i) m with h3 | h3 | h3
    · have h4 := lev_lt_lev hi h3
      rw [ite_eq_left (Or.inl h3), ite_eq_left (Or.inl h3)]
      exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp; omega)
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), h3, Equiv.swap_apply_left, h1]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact Equiv.swap_apply_of_ne_of_ne (by simp; omega) (by simp)
  · have h2 : ¬ (lev (L v) m = j ∧ m ∈ L v) := fun h' => h ((inB_iff himg).mpr h')
    simp only [h, decide_false, flp, Bool.false_eq_true, ite_false, st, cl]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro (h3 | ⟨h3, h4⟩)
      · exact Or.inl h3
      · exact Or.inr ⟨h3, by omega⟩
    · rintro (h3 | ⟨h3, h4⟩)
      · exact Or.inl h3
      · refine Or.inr ⟨h3, ?_⟩
        have : lev (L v) m ≠ j := fun h' => h2 ⟨h', h3 ▸ hi⟩
        omega

include hinj

theorem st_inj (m j : ℕ) (v : V) : Function.Injective (st L lab m j v) := fun i i' h =>
  hinj v (cl_injOn (L v) m j (lab_mem himg v i) (lab_mem himg v i') h)

end Lists

/-! ### The estimate -/

section Main

variable (hG : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G) (ht : 1 ≤ t)
  (hN : Num k t (3 * t + 3)) (hO : Orients G E) (hk : 64 ≤ k) (hη : 0 < η) (hη1 : η ≤ 1)
  (hinj : ∀ v, Function.Injective (lab v)) (himg : ∀ v, univ.image (lab v) = L v)
include hG ht hN hO hk hη hη1 hinj himg

/-- The colour `m` lies in exactly one of the two lists. -/
def cut (L : V → Finset ℕ) (m : ℕ) (e : V × V) : Prop :=
  (m ∈ L e.1 ∧ m ∉ L e.2) ∨ (m ∉ L e.1 ∧ m ∈ L e.2)

instance (m : ℕ) (e : V × V) : Decidable (cut L m e) := inferInstanceAs (Decidable (_ ∨ _))

/-- The bound for the terms of one edge and one colour. -/
noncomputable def xi (k t : ℕ) : ℝ := 14 * 10 ^ 7 * (Quadratic.rate k * (3 * t + 3 : ℕ))

omit hG ht hN hO hk hη hη1 hinj in
theorem AZ_cut {e : V × V} (h : AZ (Sum.inl m) (Sum.inr j) (st L lab m j) e) : cut L m e := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨((inA_iff himg).mp h1).2, ((inZ_iff himg).mp h2).2⟩
  · exact Or.inl ⟨((inZ_iff himg).mp h1).2, ((inA_iff himg).mp h2).2⟩

/-- The terms of one edge, for all `j` together. -/
theorem sum_sd_le {e : V × V} (he : e ∈ E) {T : Finset (V × V)} (hT : e ∉ T) :
    ∑ j ∈ range k, sd E η (Sum.inl m) (Sum.inr j) (st L lab m j) T e
      ≤ if cut L m e then 12 / (k : ℝ) ^ 2 * xi k t else 0 := by
  classical
  have hr := Quadratic.rate_nonneg k
  split_ifs with hcut
  swap
  · exact (sum_eq_zero fun j _ => sd_eq_zero fun h => hcut (AZ_cut himg h)).le
  have hℓ := fun j => st_inj hinj himg m j
  rw [sum_range fun j => sd E η (Sum.inl m) (Sum.inr j) (st L lab m j) T e]
  have h1 : ∑ j : Fin k, sd E η (Sum.inl m) (Sum.inr (j : ℕ)) (st L lab m j) T e
      = ∑ j ∈ univ.filter (fun j : Fin k => AZ (Sum.inl m) (Sum.inr (j : ℕ)) (st L lab m j) e),
        sd E η (Sum.inl m) (Sum.inr (j : ℕ)) (st L lab m j) T e := by
    rw [sum_filter]
    refine sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rfl
    · exact sd_eq_zero h
  rw [h1, sum_subtype (p := fun j : Fin k => AZ (Sum.inl m) (Sum.inr (j : ℕ)) (st L lab m j) e) _
    (by simp)]
  set J := {j : Fin k // AZ (Sum.inl m) (Sum.inr (j : ℕ)) (st L lab m j) e}
  let sy : J → Finset (V × V) → Bool → V × V → Fin k → Fin k → ℝ := fun j T β =>
    Bt η (Sum.inl m) (Sum.inr (j.1 : ℕ)) (st L lab m j.1)
      (bt (Sum.inl m) (Sum.inr (j.1 : ℕ)) (st L lab m j.1) T β)
  have hBZ : ∀ j : J, ¬ BZ (Sum.inl m) (Sum.inr (j.1 : ℕ)) (st L lab m j.1) e := by
    intro j h
    have h2 := AZ_cut himg j.2
    have h3 : m ∈ L e.1 ∧ m ∈ L e.2 := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨((inB_iff himg).mp h1).2, ((inZ_iff himg).mp h2).2⟩
      · exact ⟨((inZ_iff himg).mp h1).2, ((inB_iff himg).mp h2).2⟩
    rcases h2 with h | h
    · exact h.2 h3.2
    · exact h.1 h3.1
  have hoff : ∀ (j : J) β f, f ≠ e → sy j (insert e T) β f = sy j T β f := by
    intro j β f hf
    simp only [sy, Bt, bt, mem_insert, hf, false_or]
  have hon : ∀ (j : J) β, sy j (insert e T) β e = sy j (insert e T) false e := by
    intro j β
    simp only [sy, Bt, bt, mem_insert, true_or, j.2, and_self, decide_true, Bool.true_or]
  have hsame : ∀ j : J, sy j T false e = sy j T true e := by
    intro j
    simp only [sy, Bt, bt, hT, false_and, decide_false, hBZ j, Bool.and_false, Bool.or_self]
  have hup : ∀ (j : J) β, Function.update (sy j T β) e (sy j (insert e T) false e)
      = sy j (insert e T) β := by
    intro j β
    funext f
    by_cases hf : f = e
    · subst hf; rw [Function.update_self]; exact (hon j β).symm
    · rw [Function.update_of_ne hf, hoff j β f hf]
  have h2 := second_difference hG ht hN hO (J := J) (A := fun j => sy j T false)
    (B := fun j => sy j T true) (M' := fun j => sy j (insert e T) false e)
    (κ := 12 / (k : ℝ) ^ 2) he (fun j f _ => Bt_adm hk hη hη1 (hℓ _) _ f)
    (fun j f _ => Bt_adm hk hη hη1 (hℓ _) _ f) (fun j f _ => Bt_pos hk hη hη1 (hℓ _) _ f)
    (fun j f _ => Bt_pos hk hη hη1 (hℓ _) _ f) (fun j => Bt_adm hk hη hη1 (hℓ _) _ e)
    (fun j => Bt_pos hk hη hη1 (hℓ _) _ e) hsame (fun f _ j j' h h' => ?_) (by positivity)
    fun j => avg₂_Bt_le hk hη hη1 (hℓ _) (sum_abs_flp_Z hk (hℓ _) ?_)
  · simp only [hup] at h2
    exact h2
  · -- an edge is of the kind `B Z` for one `j` only
    have key : ∀ j : J, sy j T false f ≠ sy j T true f →
        (j.1 : ℕ) = min (lev (L f.1) m) (lev (L f.2) m) := by
      intro j h
      have h3 : BZ (Sum.inl m) (Sum.inr (j.1 : ℕ)) (st L lab m j.1) f := by
        by_contra h3
        exact h (by simp only [sy, Bt, bt, h3, decide_false, Bool.and_false])
      rcases h3 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h4 := ((inB_iff himg).mp h1).1
        have h5 := ((inZ_iff himg).mp h2).1
        omega
      · have h4 := ((inZ_iff himg).mp h1).1
        have h5 := ((inB_iff himg).mp h2).1
        omega
    exact Subtype.ext (Fin.ext ((key j h).trans (key j' h').symm))
  · rcases j.2 with h | h
    · exact Or.inr h.2
    · exact Or.inl h.1

omit hG ht hN hO hk hη hη1 hinj in
/-- An edge is of the kind `A B` for one `j` only. -/
theorem sum_AB_le (e : V × V) :
    ∑ j ∈ range k, (if AB (Sum.inl m) (Sum.inr j) (st L lab m j) e then (1 : ℝ) else 0)
      ≤ if cut L m e then 1 else 0 := by
  have h1 : ∀ j, AB (Sum.inl m) (Sum.inr j) (st L lab m j) e →
      cut L m e ∧ j = if m ∈ L e.1 then lev (L e.1) m else lev (L e.2) m := by
    intro j h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨-, a2⟩ := (inA_iff himg).mp h1
      obtain ⟨b1, b2⟩ := (inB_iff himg).mp h2
      exact ⟨Or.inr ⟨a2, b2⟩, by rw [ite_eq_right a2, b1]⟩
    · obtain ⟨b1, b2⟩ := (inB_iff himg).mp h1
      obtain ⟨-, a2⟩ := (inA_iff himg).mp h2
      exact ⟨Or.inl ⟨b2, a2⟩, by rw [ite_eq_left b2, b1]⟩
  split_ifs with h
  · rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have : ((range k).filter fun j => AB (Sum.inl m) (Sum.inr j) (st L lab m j) e).card ≤ 1 :=
      card_le_one.mpr fun j hj j' hj' =>
        (h1 j (mem_filter.mp hj).2).2.trans (h1 j' (mem_filter.mp hj').2).2.symm
    exact_mod_cast this
  · exact (sum_eq_zero fun j _ => ite_eq_right fun h' => h (h1 j h').1).le

/-- The system of lists. -/
noncomputable def sys (η : ℝ) {C : Type} [DecidableEq C] (ℓ : V → Fin k → C) (e : V × V) :
    Fin k → Fin k → ℝ := pm η (ℓ e.1) (ℓ e.2)

/-- The insertion of one colour. -/
theorem insert_colour (hcard : ∀ v, (L v).card = k) {c : ℝ} (hc : 0 ≤ c) (hE : EdgeEstimate E k c)
    (m : ℕ) : FF E (sys η (st L lab (m + 1) 0)) ≤ FF E (sys η (st L lab m 0))
      + (6 / (k : ℝ) ^ 2 * xi k t + c / k * (5 / (k : ℝ) ^ 2)) * ∑ e ∈ E, if cut L m e then 1 else 0 := by
  classical
  obtain ⟨T, hT1, hT2⟩ := exists_exhaustion E
  have hck : 0 ≤ c / k * (5 / (k : ℝ) ^ 2) := by positivity
  have hstep : ∀ j, FF E (sys η (st L lab m (j + 1))) - FF E (sys η (st L lab m j))
      ≤ 1 / 2 * ∑ e ∈ E, sd E η (Sum.inl m) (Sum.inr j) (st L lab m j) (T e) e
        + c / k * (5 / (k : ℝ) ^ 2)
          * ∑ e ∈ E, (if AB (Sum.inl m) (Sum.inr j) (st L lab m j) e then (1 : ℝ) else 0) := by
    intro j
    have h1 := two_move (p := Sum.inl m) (q := Sum.inr j) hk hη hη1 (st_inj hinj himg m j) hE hc hT2
    have h2 : (fun e : V × V => pm η (nw (Sum.inl m) (Sum.inr j) (st L lab m j) e.1)
        (nw (Sum.inl m) (Sum.inr j) (st L lab m j) e.2)) = sys η (st L lab m (j + 1)) := by
      funext e; rw [st_succ himg, st_succ himg]; rfl
    rw [h2] at h1
    change _ ≤ FF E (sys η (st L lab m j)) + _ at h1
    rw [sum_boole]
    linarith
  have hend : st L lab (m + 1) 0 = st L lab m k := by
    funext v i
    have h1 := lab_mem himg v i
    unfold st cl
    refine if_congr ?_ rfl rfl
    constructor
    · rintro (h | h)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
        · exact Or.inl h
        · refine Or.inr ⟨h, ?_⟩
          rw [← h]
          exact (lev_lt h1).trans_eq (hcard v)
      · omega
    · rintro (h | h)
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
  have htel := sum_range_sub (fun j => FF E (sys η (st L lab m j))) k
  have hsum := sum_le_sum fun j (_ : j ∈ range k) => hstep j
  rw [htel, sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm, sum_comm (s := range k)] at hsum
  have h3 := sum_le_sum fun e (he : e ∈ E) =>
    sum_sd_le (m := m) hG ht hN hO hk hη hη1 hinj himg he (hT1 e he)
  have h4 := mul_le_mul_of_nonneg_left (sum_le_sum fun e (_ : e ∈ E) => sum_AB_le (m := m) himg e) hck
  have h5 : ∑ e ∈ E, (if cut L m e then 12 / (k : ℝ) ^ 2 * xi k t else 0)
      = 12 / (k : ℝ) ^ 2 * xi k t * ∑ e ∈ E, if cut L m e then 1 else 0 := by
    rw [mul_sum]; exact sum_congr rfl fun e _ => by split_ifs <;> simp
  rw [h5] at h3
  rw [hend]
  have h6 : 6 / (k : ℝ) ^ 2 * xi k t = 1 / 2 * (12 / (k : ℝ) ^ 2 * xi k t) := by ring
  rw [h6]
  linarith

/-- **The insertion of all colours.** -/
theorem insertion (hcard : ∀ v, (L v).card = k) {c : ℝ} (hc : 0 ≤ c) (hE : EdgeEstimate E k c) :
    FF E (sys η fun (_ : V) (i : Fin k) => (i : ℕ)) ≤ FF E (sys η lab)
      + 2 * (6 / (k : ℝ) ^ 2 * xi k t + c / k * (5 / (k : ℝ) ^ 2))
        * ∑ e ∈ E, ((L e.1 \ L e.2).card : ℝ) := by
  classical
  set κ := 6 / (k : ℝ) ^ 2 * xi k t + c / k * (5 / (k : ℝ) ^ 2) with hκ
  have hκ0 : 0 ≤ κ := by
    have := Quadratic.rate_nonneg k
    unfold xi at hκ
    rw [hκ]; positivity
  have h1 : ∀ n, FF E (sys η (st L lab n 0)) ≤ FF E (sys η (st L lab 0 0))
      + κ * ∑ m ∈ range n, ∑ e ∈ E, if cut L m e then 1 else 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := insert_colour hG ht hN hO hk hη hη1 hinj himg hcard hc hE n
      rw [sum_range_succ]
      linarith
  -- the first lists
  have h0 : sys η (st L lab 0 0) = sys η lab := by
    funext e i j
    have : ∀ v, st L lab 0 0 v = fun i => Sum.inl (lab v i) := fun v => by
      funext i; simp [st, cl]
    simp only [sys, pm, this]
    rw [cm_comp Sum.inl_injective]
  -- the last lists
  obtain ⟨n, hn⟩ : ∃ n, ∀ v, ∀ c ∈ L v, c < n := by
    obtain ⟨n, hn⟩ := (univ.biUnion L).exists_nat_subset_range
    exact ⟨n, fun v c hc => mem_range.mp (hn (mem_biUnion.mpr ⟨v, mem_univ _, hc⟩))⟩
  have hlast : FF E (sys η (st L lab n 0)) = FF E (sys η fun (_ : V) (i : Fin k) => (i : ℕ)) := by
    have hl : ∀ v i, lev (L v) (lab v i) < k := fun v i =>
      (lev_lt (lab_mem himg v i)).trans_eq (hcard v)
    have hτ : ∀ v, Function.Injective fun i : Fin k => (⟨lev (L v) (lab v i), hl v i⟩ : Fin k) :=
      fun v i i' h => hinj v (lev_injOn (L v) (lab_mem himg v i) (lab_mem himg v i') (Fin.mk.inj h))
    refine FF_relabel (fun e _ => pm_adm hk hη.le hη1 Fin.val_injective Fin.val_injective)
      (fun e _ => pm_adm hk hη.le hη1 (st_inj hinj himg n 0 _) (st_inj hinj himg n 0 _))
      (fun e _ => pm_pos hk hη hη1 Fin.val_injective Fin.val_injective)
      (fun v => Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (hτ v))) fun e _ i j => ?_
    simp only [sys, pm]
    congr 2
    rw [← cm_perm, ← cm_comp (C' := ℕ ⊕ ℕ) Sum.inr_injective]
    have : ∀ v, st L lab n 0 v = fun i => Sum.inr (lev (L v) (lab v i)) := fun v => by
      funext i; simp [st, cl, hn v _ (lab_mem himg v i)]
    rw [this, this]
    rfl
  have h2 := h1 n
  rw [hlast, h0] at h2
  suffices h3 : ∑ m ∈ range n, ∑ e ∈ E, (if cut L m e then (1 : ℝ) else 0)
      ≤ 2 * ∑ e ∈ E, ((L e.1 \ L e.2).card : ℝ) by
    linarith [mul_le_mul_of_nonneg_left h3 hκ0]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun e _ => ?_
  -- the number of colours in exactly one of the two lists
  have e1 : (range n).filter (fun m => cut L m e) ⊆ (L e.1 \ L e.2) ∪ (L e.2 \ L e.1) := by
    intro m hm
    rcases (mem_filter.mp hm).2 with h | h
    · exact mem_union_left _ (mem_sdiff.mpr h)
    · exact mem_union_right _ (mem_sdiff.mpr h.symm)
  have e2 := (card_le_card e1).trans (card_union_le _ _)
  have e3 : (L e.2 \ L e.1).card = (L e.1 \ L e.2).card :=
    card_sdiff_comm ((hcard e.2).trans (hcard e.1).symm)
  rw [sum_boole]
  rw [e3, ← two_mul] at e2
  exact_mod_cast e2

end Main

end Outerplanar.Wecc.Dichotomy
