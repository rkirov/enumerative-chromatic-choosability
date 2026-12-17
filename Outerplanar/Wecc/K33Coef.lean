/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.K33Label

/-!
# Coefficient domination for `K₃,₃`, `k ≥ 6`

For a structure `h` and a set `T` of colours let `cT k h T` be the total weight of the label triples
that forbid every colour of `T`. Let `cst` be the constant structure, where the label `y` forbids
the colour `y` in every position. For the structures produced by three `k`-lists
(`Shape`: every colour sits at one label, or at `q y` in position `0` and at `p y` in position `2`)
and `k ≥ 6`,

  `cT k h T ≤ cT k cst T` for `1 ≤ #T ≤ 3` (`cT_le`).

* If the colours of `T` have single and pairwise different labels, this is transport along a
  bijection (`cT_le_of_single`).
* `#T = 1`, `#T = 2`: the union bound over the positions of the colours, with the weights of lines
  (`ln`); five cases.
* `#T = 3`: there are at most six triples. The three weights are at most `1`, `64 / 27`,
  `125 / 27` times `(k - 3)³`, which reduces all `k` to `k = 6`, and there the claim is a finite
  check over the coincidence patterns of the labels (`check3`).

This replaces the 747 polynomials of the paper note.

## Provenance

`ai_research_notes/k24free/FABLE_R19B_K33.md`, §3.3 (Lemma Dom), refereed in
`ai_research_notes/k24free/REFEREE_R19B.md`, §2 (2026-12 AI research collaboration on this
repository). The case division used here is new.

Formalized by Claude.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

namespace Outerplanar.Wecc.ThreeRoot

open Finset

section Coef

variable {Λ Y : Type} [DecidableEq Λ] [DecidableEq Y] [Fintype Λ] [Fintype Y]

/-- The shape of the structures of three lists: the colour `y` sits only at the label `p y`, or
only at `(0, q y)` and `(2, p y)`; colours of the second kind have disjoint labels. -/
structure Shape (h : Fin 3 → Λ → Y → Prop) (p q : Y → Λ) : Prop where
  lab0 : ∀ a y, h 0 a y → a = q y
  lab1 : ∀ a y, h 1 a y → a = p y ∧ p y = q y
  lab2 : ∀ a y, h 2 a y → a = p y
  inj : ∀ i a y y', h i a y → h i a y' → y = y'
  disj : ∀ y y', p y ≠ q y → p y' ≠ q y' → y ≠ y' →
    p y ≠ p y' ∧ p y ≠ q y' ∧ q y ≠ p y' ∧ q y ≠ q y'

/-- The constant structure. -/
def cst (Y : Type) : Fin 3 → Y → Y → Prop := fun _ a y => a = y

open Classical in
/-- The weight of the triples that forbid all of `T`. -/
noncomputable def cT (k : ℕ) (h : Fin 3 → Λ → Y → Prop) (T : Finset Y) : ℝ :=
  ∑ t, if ∀ y ∈ T, Hit h t y then om k t else 0

/-- Monotone comparison of indicator sums. -/
theorem sum_ind_le {ι : Type} [Fintype ι] (f : ι → ℝ) (hf : ∀ t, 0 ≤ f t) (P Q : ι → Prop)
    [DecidablePred P] [DecidablePred Q] (h : ∀ t, P t → Q t) :
    ∑ t, (if P t then f t else 0) ≤ ∑ t, if Q t then f t else 0 := by
  refine Finset.sum_le_sum fun t _ => ?_
  by_cases h1 : P t
  · rw [ite_eq_left h1, ite_eq_left (h t h1)]
  · rw [ite_eq_right h1]; split_ifs; exacts [hf t, le_rfl]

/-- Colours with single, pairwise different labels. -/
theorem cT_le_of_single {k : ℕ} {h : Fin 3 → Λ → Y → Prop} {p q : Y → Λ} (hs : Shape h p q)
    (hc : Fintype.card Y = Fintype.card Λ) {T : Finset Y} (h1 : ∀ y ∈ T, p y = q y)
    (h2 : Set.InjOn p T) : cT k h T ≤ cT k (cst Y) T := by
  classical
  obtain ⟨g, hg⟩ := Set.MapsTo.exists_equiv_extend_of_card_eq (α := Y) (t := (univ : Finset Λ))
    (s := (T : Set Y)) (f := p) (by rw [hc, card_univ]) (fun _ _ => mem_coe.mpr (mem_univ _)) h2
  let e : Y ≃ Λ := g.trans (Equiv.subtypeUnivEquiv fun x => mem_univ x)
  have he : ∀ y ∈ T, e y = p y := fun y hy => hg y hy
  have : cT k (cst Y) T = ∑ t : Λ × Λ × Λ,
      if ∀ y ∈ T, t.1 = p y ∨ t.2.1 = p y ∨ t.2.2 = p y then om k t else 0 := by
    unfold cT
    refine Fintype.sum_equiv (tri e) _ _ fun t => ?_
    rw [om_tri]
    refine if_congr (forall₂_congr fun y hy => ?_) rfl rfl
    simp only [Hit, cst, tri_apply, ← he y hy, e.injective.eq_iff]
  rw [this]
  unfold cT
  refine sum_ind_le _ (om_nonneg k) _ _ fun t ht y hy => ?_
  rcases ht y hy with h0 | h0 | h0
  · exact Or.inl ((hs.lab0 _ _ h0).trans (h1 y hy).symm)
  · exact Or.inr (Or.inl (hs.lab1 _ _ h0).1)
  · exact Or.inr (Or.inr (hs.lab2 _ _ h0))

/-! ### Lines and planes of triples -/

variable {k : ℕ}

/-- The weight of three different labels. -/
noncomputable def wa (k : ℕ) : ℝ := ((k : ℝ) - 3) ^ 3

/-- The weight of a triple with two different labels. -/
noncomputable def wb (k : ℕ) : ℝ := ((k : ℝ) - 2) ^ 3

/-- The weight of a constant triple. -/
noncomputable def wc (k : ℕ) : ℝ := ((k : ℝ) - 1) ^ 3

theorem om_eq (hk : 3 ≤ k) (a b c : Λ) : om k (a, b, c) =
    if a = b then (if b = c then wc k else wb k) else if a = c ∨ b = c then wb k else wa k := by
  simp only [om, mm, wa, wb, wc]
  split_ifs
  · rw [Nat.cast_sub (by omega)]; simp
  · rw [Nat.cast_sub (by omega)]; simp
  · rw [Nat.cast_sub (by omega)]; simp
  · rw [Nat.cast_sub (by omega)]; simp

/-- The weight of a line: two coordinates fixed. -/
noncomputable def ln (k : ℕ) (u v : Λ) : ℝ :=
  if u = v then wc k + ((k : ℝ) - 1) * wb k else 2 * wb k + ((k : ℝ) - 2) * wa k

theorem om_line (hk : 3 ≤ k) (hΛ : Fintype.card Λ = k) (u v : Λ) :
    ∑ x, om k (u, v, x) = ln k u v := by
  unfold ln
  split_ifs with h
  · subst h
    have : ∀ x ∈ (univ : Finset Λ), om k (u, u, x) = wb k + if u = x then wc k - wb k else 0 := by
      intro x _
      rw [om_eq hk]
      split_ifs <;> simp_all
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
    simp [hΛ]; ring
  · have : ∀ x ∈ (univ : Finset Λ), om k (u, v, x) =
        wa k + (if u = x then wb k - wa k else 0) + if v = x then wb k - wa k else 0 := by
      intro x _
      rw [om_eq hk]
      by_cases h1 : u = x
      · subst h1; simp [h, Ne.symm h]
      · by_cases h2 : v = x <;> simp [h, h1, h2]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp [hΛ]; ring

theorem om_rot (a b c : Λ) : om k (a, b, c) = om k (a, c, b) := by
  simp only [om, mm]
  by_cases h1 : a = b <;> by_cases h2 : a = c <;> by_cases h3 : b = c <;> simp_all [eq_comm]

theorem om_rot' (a b c : Λ) : om k (a, b, c) = om k (b, c, a) := by
  simp only [om, mm]
  by_cases h1 : a = b <;> by_cases h2 : a = c <;> by_cases h3 : b = c <;> simp_all [eq_comm]

theorem sum_l01 (hk : 3 ≤ k) (hΛ : Fintype.card Λ = k) (u v : Λ) :
    ∑ t : Λ × Λ × Λ, (if t.1 = u ∧ t.2.1 = v then om k t else 0) = ln k u v := by
  rw [← om_line hk hΛ, Fintype.sum_prod_type, Finset.sum_eq_single u, Fintype.sum_prod_type,
    Finset.sum_eq_single v]
  · simp
  · intro b _ hb; simp [hb]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem sum_l02 (hk : 3 ≤ k) (hΛ : Fintype.card Λ = k) (u v : Λ) :
    ∑ t : Λ × Λ × Λ, (if t.1 = u ∧ t.2.2 = v then om k t else 0) = ln k u v := by
  rw [← om_line hk hΛ, Fintype.sum_prod_type, Finset.sum_eq_single u, Fintype.sum_prod_type]
  · refine Finset.sum_congr rfl fun x _ => ?_
    simp [om_rot u v x]
  · intro b _ hb; simp [hb]
  · simp

theorem sum_l12 (hk : 3 ≤ k) (hΛ : Fintype.card Λ = k) (u v : Λ) :
    ∑ t : Λ × Λ × Λ, (if t.2.1 = u ∧ t.2.2 = v then om k t else 0) = ln k u v := by
  rw [← om_line hk hΛ, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
  · simp [om_rot' x u v]
  · intro b _ hb; simp [hb]
  · simp

theorem sum_pt (a b c : Λ) :
    ∑ t : Λ × Λ × Λ, (if t = (a, b, c) then om k t else 0) = om k (a, b, c) := by
  simp

/-- The weight of a plane: one coordinate fixed. -/
noncomputable def pl (k : ℕ) : ℝ :=
  wc k + 3 * ((k : ℝ) - 1) * wb k + ((k : ℝ) - 1) * ((k : ℝ) - 2) * wa k

theorem sum_pl (hk : 3 ≤ k) (hΛ : Fintype.card Λ = k) (u : Λ) :
    ∑ t : Λ × Λ × Λ, (if t.1 = u then om k t else 0) = pl k := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single u, Fintype.sum_prod_type]
  · simp only [ite_true, om_line hk hΛ]
    have : ∀ v ∈ (univ : Finset Λ), ln k u v = 2 * wb k + ((k : ℝ) - 2) * wa k +
        if u = v then wc k + ((k : ℝ) - 1) * wb k - (2 * wb k + ((k : ℝ) - 2) * wa k) else 0 := by
      intro v _
      unfold ln; split_ifs <;> ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
    simp [hΛ, pl]; ring
  · intro b _ hb; simp [hb]
  · simp

theorem sum_pl' (hk : 3 ≤ k) (hΛ : Fintype.card Λ = k) (u : Λ) :
    ∑ t : Λ × Λ × Λ, (if t.2.1 = u then om k t else 0) = pl k := by
  have h1 := sum_om_coord hΛ (by omega) (fun t => t.1) (fun _ _ => rfl)
    (fun a => if a = u then 1 else 0)
  have h2 := sum_om_coord hΛ (by omega) (fun t => t.2.1) (fun _ _ => rfl)
    (fun a => if a = u then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h1 h2
  rw [h2, ← h1, sum_pl hk hΛ]

theorem sum_pl'' (hk : 3 ≤ k) (hΛ : Fintype.card Λ = k) (u : Λ) :
    ∑ t : Λ × Λ × Λ, (if t.2.2 = u then om k t else 0) = pl k := by
  have h1 := sum_om_coord hΛ (by omega) (fun t => t.1) (fun _ _ => rfl)
    (fun a => if a = u then 1 else 0)
  have h2 := sum_om_coord hΛ (by omega) (fun t => t.2.2) (fun _ _ => rfl)
    (fun a => if a = u then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h1 h2
  rw [h2, ← h1, sum_pl hk hΛ]

/-! ### The constant structure -/

theorem cst_one (hk : 3 ≤ k) (hY : Fintype.card Y = k) (y : Y) :
    3 * pl k - 3 * (wc k + ((k : ℝ) - 1) * wb k) ≤ cT k (cst Y) {y} := by
  classical
  have e1 := sum_pl hk hY y
  have e2 := sum_pl' hk hY y
  have e3 := sum_pl'' hk hY y
  have e4 := sum_l01 hk hY y y
  have e5 := sum_l02 hk hY y y
  have e6 := sum_l12 hk hY y y
  have hl : ln k y y = wc k + ((k : ℝ) - 1) * wb k := by simp [ln]
  rw [hl] at e4 e5 e6
  have : ∑ t : Y × Y × Y, ((if t.1 = y then om k t else 0) + (if t.2.1 = y then om k t else 0)
      + (if t.2.2 = y then om k t else 0) - (if t.1 = y ∧ t.2.1 = y then om k t else 0)
      - (if t.1 = y ∧ t.2.2 = y then om k t else 0)
      - (if t.2.1 = y ∧ t.2.2 = y then om k t else 0)) ≤ cT k (cst Y) {y} := by
    unfold cT
    refine Finset.sum_le_sum fun t _ => ?_
    have h0 := om_nonneg k t
    simp only [mem_singleton, forall_eq, Hit, cst]
    by_cases h1 : t.1 = y <;> by_cases h2 : t.2.1 = y <;> by_cases h3 : t.2.2 = y <;>
      simp [h1, h2, h3] <;> linarith
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at this
  rw [e1, e2, e3, e4, e5, e6] at this
  linarith

theorem cst_two (hk : 3 ≤ k) (hY : Fintype.card Y = k) {y z : Y} (hyz : y ≠ z) :
    6 * wb k + 6 * (((k : ℝ) - 2) * wa k) ≤ cT k (cst Y) {y, z} := by
  classical
  have hzy := hyz.symm
  have hl : ln k y z = 2 * wb k + ((k : ℝ) - 2) * wa k := by simp [ln, hyz]
  have hl' : ln k z y = 2 * wb k + ((k : ℝ) - 2) * wa k := by simp [ln, hzy]
  have o1 : om k (y, y, z) = wb k := by simp [om_eq hk, hyz]
  have o2 : om k (y, z, y) = wb k := by simp [om_eq hk, hyz]
  have o3 : om k (z, y, y) = wb k := by simp [om_eq hk, hzy]
  have o4 : om k (z, z, y) = wb k := by simp [om_eq hk, hzy]
  have o5 : om k (z, y, z) = wb k := by simp [om_eq hk, hzy]
  have o6 : om k (y, z, z) = wb k := by simp [om_eq hk, hyz]
  have : ∑ t : Y × Y × Y, ((if t.1 = y ∧ t.2.1 = z then om k t else 0)
      + (if t.1 = z ∧ t.2.1 = y then om k t else 0)
      + (if t.1 = y ∧ t.2.2 = z then om k t else 0)
      + (if t.1 = z ∧ t.2.2 = y then om k t else 0)
      + (if t.2.1 = y ∧ t.2.2 = z then om k t else 0)
      + (if t.2.1 = z ∧ t.2.2 = y then om k t else 0)
      - (if t = (y, y, z) then om k t else 0) - (if t = (y, z, y) then om k t else 0)
      - (if t = (z, y, y) then om k t else 0) - (if t = (z, z, y) then om k t else 0)
      - (if t = (z, y, z) then om k t else 0) - (if t = (y, z, z) then om k t else 0))
      ≤ cT k (cst Y) {y, z} := by
    unfold cT
    refine Finset.sum_le_sum fun t _ => ?_
    have h0 := om_nonneg k t
    obtain ⟨a, b, c⟩ := t
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, Hit, cst, Prod.mk.injEq]
    generalize om k (a, b, c) = o at h0
    by_cases h1 : a = y
    · by_cases h2 : b = y
      · by_cases h3 : c = y
        · simp [h1, h2, h3, hyz, hzy, h0]
        · by_cases h4 : c = z <;> simp [h1, h2, h3, h4, hyz, hzy]
      · by_cases h2' : b = z
        · by_cases h3 : c = y
          · simp [h1, h2', h3, hyz, hzy]
          · by_cases h4 : c = z <;> simp [h1, h2', h3, h4, hyz, hzy]
        · by_cases h3 : c = y
          · simp [h1, h2, h2', h3, hyz, hzy, h0]
          · by_cases h4 : c = z <;> simp [h1, h2, h2', h3, h4, hyz, hzy]
    · by_cases h1' : a = z
      · by_cases h2 : b = y
        · by_cases h3 : c = y
          · simp [h1', h2, h3, hyz, hzy]
          · by_cases h4 : c = z <;> simp [h1', h2, h3, h4, hyz, hzy]
        · by_cases h3 : c = y
          · by_cases h2' : b = z <;> simp [h1', h2, h2', h3, hyz, hzy]
          · by_cases h2' : b = z <;> by_cases h4 : c = z <;>
              simp [h1', h2, h2', h3, h4, hyz, hzy, h0]
      · by_cases h2 : b = y
        · by_cases h3 : c = y
          · simp [h1, h1', h2, h3, hyz, hzy]
          · by_cases h4 : c = z <;> simp [h1, h1', h2, h3, h4, hyz, hzy]
        · by_cases h3 : c = y
          · by_cases h2' : b = z <;> simp [h1, h1', h2, h2', h3, hyz, hzy]
          · by_cases h2' : b = z <;> by_cases h4 : c = z <;>
              simp [h1, h1', h2, h2', h3, h4, hyz, hzy]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_pt, sum_l01 hk hY, sum_l02 hk hY,
    sum_l12 hk hY, hl, hl', o1, o2, o3, o4, o5, o6] at this
  linarith

theorem cst_three (hk : 3 ≤ k) {y z w : Y} (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
    6 * wa k ≤ cT k (cst Y) {y, z, w} := by
  classical
  have hzy := hyz.symm
  have hwy := hyw.symm
  have hwz := hzw.symm
  let S : Finset (Y × Y × Y) := {(y, z, w), (y, w, z), (z, y, w), (z, w, y), (w, y, z), (w, z, y)}
  have hcard : S.card = 6 := by
    simp [S, hyz, hzy, hyw, hwy, hzw, hwz]
  have h1 : ∀ t ∈ S, om k t = wa k ∧ ∀ x ∈ ({y, z, w} : Finset Y), Hit (cst Y) t x := by
    intro t ht
    simp only [S, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by simp [om_eq hk, hyz, hzy, hyw, hwy, hzw, hwz], by simp [Hit, cst]⟩
  calc 6 * wa k = ∑ t ∈ S, wa k := by rw [Finset.sum_const, hcard]; simp
    _ = ∑ t ∈ S, if ∀ x ∈ ({y, z, w} : Finset Y), Hit (cst Y) t x then om k t else 0 := by
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [ite_eq_left (h1 t ht).2, (h1 t ht).1]
    _ ≤ _ := by
        unfold cT
        refine Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun t _ _ => ?_
        split_ifs
        exacts [om_nonneg _ _, le_rfl]

end Coef

end Outerplanar.Wecc.ThreeRoot
