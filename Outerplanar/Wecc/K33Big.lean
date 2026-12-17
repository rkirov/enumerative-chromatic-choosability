/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Outerplanar.Wecc.K33Dom

/-!
# The one-vertex inequality for `k ≥ 6`

Write `G S = log (w(Y) - w(S))`. For `#E ≤ 3`, `G E = Σ_{T ⊆ E} ι T` with
`ι T = Σ_{S ⊆ T} (-1)^{#T + #S} G S` (`moebius`), and `ι T ≤ 0` for `1 ≤ #T ≤ 3` (`iota_nonpos`;
for three colours this is
`(W-a-b)(W-a-c)(W-b-c) W - (W-a)(W-b)(W-c)(W-a-b-c) = abc (2W-a-b-c) ≥ 0`).
Hence `Σ_t om k t • log (allow h w t) = Σ_T ι T • cT k h T`, and the coefficient domination
`cT_le` compares any structure of `Shape` with the constant structure, for which the one-vertex
inequality is AM–GM and label symmetry (`OV_cst`).

* `OV_of_shape` — the one-vertex inequality for `k ≥ 6`;
* `exists_shape` — unit structures have `Shape`;
* `ovl_big` — `OVL k l` for `k ≥ 6`.

## Provenance

`ai_research_notes/k24free/FABLE_R19B_K33.md`, §3.2 (Lemma M, constant case) and §3.4 (Theorem OV,
`k ≥ 6`), refereed in `ai_research_notes/k24free/REFEREE_R19B.md`, §2, which also gives the
polynomial identity (2026-12 AI research collaboration on this repository).

Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.ThreeRoot

open Finset

/-! ### The constant structure -/

section Constant

variable {Y : Type} [DecidableEq Y] [Fintype Y] {k : ℕ}

theorem card_not_hit (hY : Fintype.card Y = k) (t : Y × Y × Y) :
    (univ.filter fun y => ¬ (t.1 = y ∨ t.2.1 = y ∨ t.2.2 = y)).card = mm k t.1 t.2.1 t.2.2 := by
  obtain ⟨a, b, c⟩ := t
  have h1 : (univ.filter fun y => ¬ (a = y ∨ b = y ∨ c = y)) = univ \ {a, b, c} := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton]
    grind
  simp only
  rw [h1, card_sdiff_of_subset (subset_univ _), card_univ, hY]
  unfold mm
  split_ifs with h3 h4 h4
  · subst h3 h4; simp
  · subst h3; simp [h4]
  · rcases h4 with rfl | rfl
    · rw [Finset.pair_comm b a]; simp [h3]
    · simp [h3]
  · push Not at h4
    rw [card_insert_of_notMem (by simp [h3, h4.1]), card_pair h4.2]

theorem OV_cst (hk : 4 ≤ k) (hY : Fintype.card Y = k) : OV k (cst Y) := by
  classical
  have hcard : ∀ t : Y × Y × Y, (∑ y, if Hit (cst Y) t y then (0 : ℝ) else 1)
      = mm k t.1 t.2.1 t.2.2 := by
    intro t
    rw [← card_not_hit hY t, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : t.1 = y ∨ t.2.1 = y ∨ t.2.2 = y
    · rw [ite_eq_left (show Hit (cst Y) t y from h), ite_eq_right (not_not.mpr h)]
    · rw [ite_eq_right (show ¬ Hit (cst Y) t y from h), ite_eq_left h]
  have hm : ∀ t : Y × Y × Y, (0 : ℝ) < mm k t.1 t.2.1 t.2.2 := fun t => by
    exact_mod_cast mm_pos hk _ _ _
  refine ⟨fun t => ?_, fun w hw => ?_⟩
  · by_contra hcon
    push Not at hcon
    have := hcard t
    rw [Finset.sum_eq_zero fun y _ => ite_eq_left (hcon y)] at this
    exact (hm t).ne this
  -- AM–GM for one triple
  have hone : ∀ t : Y × Y × Y, Real.log (mm k t.1 t.2.1 t.2.2)
      + ∑ y, (if Hit (cst Y) t y then 0 else 1 / (mm k t.1 t.2.1 t.2.2 : ℝ)) * Real.log (w y)
      ≤ Real.log (allow (cst Y) w t) := by
    intro t
    have hsum : ∑ y, (if Hit (cst Y) t y then 0 else 1 / (mm k t.1 t.2.1 t.2.2 : ℝ)) = 1 := by
      have : ∀ y ∈ univ, (if Hit (cst Y) t y then 0 else 1 / (mm k t.1 t.2.1 t.2.2 : ℝ))
          = (if Hit (cst Y) t y then (0 : ℝ) else 1) / mm k t.1 t.2.1 t.2.2 := fun y _ => by
        split_ifs <;> simp
      rw [Finset.sum_congr rfl this, ← Finset.sum_div, hcard, div_self (hm t).ne']
    have hg := gibbs univ (fun y => if Hit (cst Y) t y then 0 else 1 / (mm k t.1 t.2.1 t.2.2 : ℝ))
      (fun y => if Hit (cst Y) t y then 0 else w y)
      (fun y _ => by split_ifs; exacts [le_rfl, (one_div_pos.mpr (hm t)).le]) hsum
      (fun y _ hy => by
        split_ifs at hy ⊢
        · exact absurd hy (lt_irrefl _)
        · exact hw y)
      (fun y _ => by split_ifs; exacts [le_rfl, (hw y).le])
    refine le_trans (le_of_eq ?_) hg
    have hl : Real.log (mm k t.1 t.2.1 t.2.2) = ∑ y, (if Hit (cst Y) t y then 0 else
        1 / (mm k t.1 t.2.1 t.2.2 : ℝ)) * Real.log (mm k t.1 t.2.1 t.2.2) := by
      rw [← Finset.sum_mul, hsum, one_mul]
    nth_rewrite 1 [hl]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs
    · simp
    · rw [Real.log_div (hw y).ne' (one_div_pos.mpr (hm t)).ne', Real.log_div one_ne_zero (hm t).ne']
      simp; ring
  have hcol : ∀ y, ∑ t : Y × Y × Y, om k t * (if Hit (cst Y) t y then 0 else
      1 / (mm k t.1 t.2.1 t.2.2 : ℝ)) = PP k Y / k := by
    intro y
    have h := sum_equivariant (fun y t => om k t * (if Hit (cst Y) t y then 0 else
      1 / (mm k t.1 t.2.1 t.2.2 : ℝ))) (fun e a t => by
        have hi : Hit (cst Y) (tri e t) (e a) ↔ Hit (cst Y) t a := by
          simp only [Hit, cst, tri_apply, e.injective.eq_iff]
        have hm' : mm k (tri e t).1 (tri e t).2.1 (tri e t).2.2 = mm k t.1 t.2.1 t.2.2 :=
          mm_map k e.injective _ _ _
        simp only [om_tri, hi, hm']) y
    have h2 : ∑ b, ∑ t : Y × Y × Y, om k t * (if Hit (cst Y) t b then 0 else
        1 / (mm k t.1 t.2.1 t.2.2 : ℝ)) = PP k Y := by
      rw [Finset.sum_comm]
      unfold PP
      refine Finset.sum_congr rfl fun t _ => ?_
      have : ∀ y ∈ univ, om k t * (if Hit (cst Y) t y then 0 else 1 / (mm k t.1 t.2.1 t.2.2 : ℝ))
          = om k t / mm k t.1 t.2.1 t.2.2 * (if Hit (cst Y) t y then (0 : ℝ) else 1) :=
        fun y _ => by split_ifs <;> ring
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hcard, div_mul_cancel₀ _ (hm t).ne']
    rw [h2, hY] at h
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    rw [← h]; field_simp
  have hall := Finset.sum_le_sum fun t (_ : t ∈ (univ : Finset (Y × Y × Y))) =>
    mul_le_mul_of_nonneg_left (hone t) (om_nonneg k t)
  refine le_trans (le_of_eq ?_) hall
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← hcol y, Finset.sum_mul]
  exact Finset.sum_congr rfl fun t _ => by ring

end Constant

/-! ### The expansion -/

section Expansion

variable {Λ Y : Type} [DecidableEq Λ] [DecidableEq Y] [Fintype Λ] [Fintype Y] {k : ℕ}

/-- The Möbius coefficients of a set function. -/
noncomputable def iota (G : Finset Y → ℝ) (T : Finset Y) : ℝ :=
  ∑ S ∈ T.powerset, (-1) ^ (T.card + S.card) * G S

theorem iota_zero (G : Finset Y → ℝ) : iota G ∅ = G ∅ := by simp [iota]

theorem iota_one (G : Finset Y → ℝ) (a : Y) : iota G {a} = G {a} - G ∅ := by
  rw [iota, ← insert_empty_eq a, Finset.sum_powerset_insert (notMem_empty a)]
  simp; ring

theorem iota_two (G : Finset Y → ℝ) {a b : Y} (hab : a ≠ b) :
    iota G {a, b} = G {a, b} - G {a} - G {b} + G ∅ := by
  have ha : a ∉ ({b} : Finset Y) := by simpa using hab
  rw [iota, Finset.sum_powerset_insert ha, ← insert_empty_eq b,
    Finset.sum_powerset_insert (notMem_empty b), Finset.sum_powerset_insert (notMem_empty b)]
  simp [hab]; ring

theorem iota_three (G : Finset Y → ℝ) {a b c : Y} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    iota G {a, b, c} = G {a, b, c} - G {a, b} - G {a, c} - G {b, c} + G {a} + G {b} + G {c}
      - G ∅ := by
  have ha : a ∉ ({b, c} : Finset Y) := by simp [hab, hac]
  have hb : b ∉ ({c} : Finset Y) := by simpa using hbc
  have hcard : ({a, b, c} : Finset Y).card = 3 := Finset.card_eq_three.mpr
    ⟨a, b, c, hab, hac, hbc, rfl⟩
  have e : (({c} : Finset Y)) = insert c ∅ := (insert_empty_eq c).symm
  rw [iota, hcard, Finset.sum_powerset_insert ha, Finset.sum_powerset_insert hb,
    Finset.sum_powerset_insert hb, e]
  simp only [Finset.sum_powerset_insert (notMem_empty c), Finset.powerset_empty,
    Finset.sum_singleton]
  simp [hab, hac, hbc]
  ring

theorem moebius (G : Finset Y → ℝ) {E : Finset Y} (hE : E.card ≤ 3) :
    G E = ∑ T ∈ E.powerset, iota G T := by
  obtain h | h | h | h : E.card = 0 ∨ E.card = 1 ∨ E.card = 2 ∨ E.card = 3 := by omega
  · rw [Finset.card_eq_zero.mp h]; simp [iota_zero]
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
    rw [← insert_empty_eq a, Finset.sum_powerset_insert (notMem_empty a)]
    simp [iota_zero, iota_one]
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h
    have ha : a ∉ ({b} : Finset Y) := by simpa using hab
    have e : (({b} : Finset Y)) = insert b ∅ := (insert_empty_eq b).symm
    rw [Finset.sum_powerset_insert ha]
    nth_rewrite 2 [e]
    nth_rewrite 2 [e]
    rw [Finset.sum_powerset_insert (notMem_empty b), Finset.sum_powerset_insert (notMem_empty b)]
    simp only [Finset.powerset_empty, Finset.sum_singleton, insert_empty_eq]
    rw [iota_zero, iota_one, iota_one, iota_two G hab]
    ring
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h
    have ha : a ∉ ({b, c} : Finset Y) := by simp [hab, hac]
    have hb : b ∉ ({c} : Finset Y) := by simpa using hbc
    have hp : ∀ f : Finset Y → ℝ, ∑ T ∈ ({c} : Finset Y).powerset, f T = f ∅ + f {c} := by
      intro f
      rw [← insert_empty_eq c, Finset.sum_powerset_insert (notMem_empty c)]
      simp
    rw [Finset.sum_powerset_insert ha, Finset.sum_powerset_insert hb,
      Finset.sum_powerset_insert hb, hp, hp, hp, hp]
    simp only [insert_empty_eq]
    rw [iota_zero, iota_one, iota_one, iota_one, iota_two G hab, iota_two G hac, iota_two G hbc,
      iota_three G hab hac hbc]
    ring

/-- The logarithm of the weight outside `S`. -/
noncomputable def logOut (w : Y → ℝ) (S : Finset Y) : ℝ := Real.log (∑ y, w y - ∑ y ∈ S, w y)

theorem iota_nonpos (w : Y → ℝ) (hw : ∀ y, 0 < w y) (hY : 4 ≤ Fintype.card Y) {T : Finset Y}
    (h1 : 1 ≤ T.card) (h3 : T.card ≤ 3) : iota (logOut w) T ≤ 0 := by
  have hpos : 0 < ∑ y, w y - ∑ y ∈ T, w y := by
    rw [← Finset.sum_sdiff (subset_univ T), add_sub_cancel_right]
    refine Finset.sum_pos (fun y _ => hw y) (Finset.card_pos.mp ?_)
    rw [card_sdiff_of_subset (subset_univ T), card_univ]; omega
  set W := ∑ y, w y with hW
  obtain h | h | h : T.card = 1 ∨ T.card = 2 ∨ T.card = 3 := by omega
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
    rw [iota_one]
    simp only [logOut, ← hW, Finset.sum_singleton, Finset.sum_empty, sub_zero] at hpos ⊢
    have := Real.log_le_log hpos (by linarith [hw a] : W - w a ≤ W)
    linarith
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h
    rw [iota_two _ hab]
    simp only [logOut, ← hW, Finset.sum_singleton, Finset.sum_empty, sub_zero,
      Finset.sum_pair hab] at hpos ⊢
    have ha := hw a
    have hb := hw b
    have p1 : 0 < W - w a := by linarith
    have p2 : 0 < W - w b := by linarith
    have p3 : 0 < W := by linarith
    have := Real.log_le_log (mul_pos hpos p3)
      (by nlinarith [mul_pos ha hb] : (W - (w a + w b)) * W ≤ (W - w a) * (W - w b))
    rw [Real.log_mul hpos.ne' p3.ne', Real.log_mul p1.ne' p2.ne'] at this
    linarith
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h
    have e3 : ∑ y ∈ ({a, b, c} : Finset Y), w y = w a + w b + w c := by
      rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]; ring
    rw [iota_three _ hab hac hbc]
    simp only [logOut, ← hW, Finset.sum_singleton, Finset.sum_empty, sub_zero,
      Finset.sum_pair hab, Finset.sum_pair hac, Finset.sum_pair hbc, e3] at hpos ⊢
    have ha := hw a
    have hb := hw b
    have hc := hw c
    generalize w a = x at *
    generalize w b = y at *
    generalize w c = z at *
    clear_value W
    have q0 : 0 < W := by linarith
    have q1 : 0 < W - x := by linarith
    have q2 : 0 < W - y := by linarith
    have q3 : 0 < W - z := by linarith
    have q4 : 0 < W - (x + y) := by linarith
    have q5 : 0 < W - (x + z) := by linarith
    have q6 : 0 < W - (y + z) := by linarith
    have hid : (W - (x + y)) * (W - (x + z)) * (W - (y + z)) * W
        - (W - (x + y + z)) * (W - x) * (W - y) * (W - z)
        = x * y * z * (W + (W - (x + y + z))) := by ring
    have hnn : 0 < x * y * z * (W + (W - (x + y + z))) := by positivity
    have := Real.log_le_log (mul_pos (mul_pos (mul_pos hpos q1) q2) q3)
      (by linarith : (W - (x + y + z)) * (W - x) * (W - y) * (W - z)
        ≤ (W - (x + y)) * (W - (x + z)) * (W - (y + z)) * W)
    rw [Real.log_mul (mul_pos (mul_pos hpos q1) q2).ne' q3.ne',
      Real.log_mul (mul_pos hpos q1).ne' q2.ne', Real.log_mul hpos.ne' q1.ne',
      Real.log_mul (mul_pos (mul_pos q4 q5) q6).ne' q0.ne', Real.log_mul (mul_pos q4 q5).ne' q6.ne',
      Real.log_mul q4.ne' q5.ne'] at this
    linarith

/-- The expansion of the average of the logarithms. -/
theorem sum_log_allow (h : Fin 3 → Λ → Y → Prop)
    (hinj : ∀ i a y y', h i a y → h i a y' → y = y') (w : Y → ℝ) :
    (∑ t, om k t * Real.log (allow h w t) = ∑ T, iota (logOut w) T * cT k h T) ∧
      ∀ t (T : Finset Y), (∀ y ∈ T, Hit h t y) → T.card ≤ 3 := by
  classical
  have hcard : ∀ t, (univ.filter (Hit h t)).card ≤ 3 := by
    intro t
    have hsub : univ.filter (Hit h t) ⊆ univ.filter (h 0 t.1) ∪
        (univ.filter (h 1 t.2.1) ∪ univ.filter (h 2 t.2.2)) := by
      intro y hy
      simpa [Hit] using hy
    have hle : ∀ i a, (univ.filter (h i a)).card ≤ 1 := fun i a =>
      Finset.card_le_one.mpr fun y hy y' hy' =>
        hinj i a y y' (mem_filter.mp hy).2 (mem_filter.mp hy').2
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 := card_union_le (univ.filter (h 1 t.2.1)) (univ.filter (h 2 t.2.2))
    have := hle 0 t.1
    have := hle 1 t.2.1
    have := hle 2 t.2.2
    omega
  refine ⟨?_, fun t T hT => (card_le_card fun y hy =>
    mem_filter.mpr ⟨mem_univ _, hT y hy⟩).trans (hcard t)⟩
  have hallow : ∀ t, Real.log (allow h w t) = logOut w (univ.filter (Hit h t)) := by
    intro t
    unfold logOut allow
    congr 1
    rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  calc ∑ t, om k t * Real.log (allow h w t)
      = ∑ t, ∑ T, iota (logOut w) T * (if ∀ y ∈ T, Hit h t y then om k t else 0) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hallow, moebius (logOut w) (hcard t), Finset.mul_sum]
        have : (univ.filter (Hit h t)).powerset
            = (univ : Finset (Finset Y)).filter fun T => ∀ y ∈ T, Hit h t y := by
          ext T
          simp [Finset.subset_iff]
        rw [this, Finset.sum_filter]
        refine Finset.sum_congr rfl fun T _ => ?_
        split_ifs <;> ring
    _ = _ := by
        rw [Finset.sum_comm]
        unfold cT
        simp only [Finset.mul_sum]

/-- **The one-vertex inequality for `k ≥ 6`.** -/
theorem OV_of_shape (hk : 6 ≤ k) (hΛ : Fintype.card Λ = k) (hY : Fintype.card Y = k)
    {h : Fin 3 → Λ → Y → Prop} {p q : Y → Λ} (hs : Shape h p q) : OV k h := by
  classical
  have hcst : ∀ i (a y y' : Y), cst Y i a y → cst Y i a y' → y = y' := fun _ _ _ _ h1 h2 =>
    h1.symm.trans h2
  have e : Λ ≃ Y := Fintype.equivOfCardEq (hΛ.trans hY.symm)
  refine ⟨fun t => ?_, fun w hw => ?_⟩
  · by_contra hcon
    push Not at hcon
    have := (sum_log_allow (k := k) h hs.inj (fun _ => 1)).2 t univ fun y _ => hcon y
    rw [card_univ, hY] at this
    omega
  have hc := (OV_cst (by omega) hY).2 w hw
  obtain ⟨e1, c1⟩ := sum_log_allow (k := k) h hs.inj w
  obtain ⟨e2, c2⟩ := sum_log_allow (k := k) (cst Y) hcst w
  have e3 : ∑ t : Λ × Λ × Λ, om k t * Real.log (mm k t.1 t.2.1 t.2.2)
      = ∑ t : Y × Y × Y, om k t * Real.log (mm k t.1 t.2.1 t.2.2) :=
    Fintype.sum_equiv (tri e) _ _ fun t => by
      rw [om_tri]; simp [mm_map k e.injective]
  rw [e3, PP_congr k e]
  refine hc.trans ?_
  rw [e1, e2]
  refine Finset.sum_le_sum fun T _ => ?_
  rcases Nat.eq_zero_or_pos T.card with h0 | h0
  · rw [Finset.card_eq_zero.mp h0]
    have a1 : cT k h ∅ = PP k Λ := by simp [cT, PP]
    have a2 : cT k (cst Y) ∅ = PP k Y := by simp [cT, PP]
    rw [a1, a2, PP_congr k e]
  · by_cases h3 : T.card ≤ 3
    · exact mul_le_mul_of_nonpos_left (cT_le hk hΛ hY hs h0 h3)
        (iota_nonpos w hw (by omega) h0 h3)
    · have a1 : cT k h T = 0 := Finset.sum_eq_zero fun t _ => by
        rw [ite_eq_right fun hh => h3 (c1 t T hh)]
      have a2 : cT k (cst Y) T = 0 := Finset.sum_eq_zero fun t _ => by
        rw [ite_eq_right fun hh => h3 (c2 t T hh)]
      rw [a1, a2]

end Expansion

/-! ### Unit structures have the shape -/

theorem unit_shape (u : U) : ∃ p q : Fin u.cols → Fin u.rows,
    Shape (fun i (a : Fin u.rows) (c : Fin u.cols) => (u.mask i a).testBit c = true) p q := by
  cases u
  case E =>
    exact ⟨(![] : Fin 0 → Fin 1), (![] : Fin 0 → Fin 1), show Shape (Λ := Fin 1) (Y := Fin 0)
      (fun i a c => (U.E.mask i a).testBit c = true) _ _ by constructor <;> decide⟩
  case S =>
    exact ⟨(![0] : Fin 1 → Fin 1), (![0] : Fin 1 → Fin 1), show Shape (Λ := Fin 1) (Y := Fin 1)
      (fun i a c => (U.S.mask i a).testBit c = true) _ _ by constructor <;> decide⟩
  case P0 =>
    exact ⟨(![0, 0] : Fin 2 → Fin 1), (![0, 0] : Fin 2 → Fin 1), show Shape (Λ := Fin 1) (Y := Fin 2)
      (fun i a c => (U.P0.mask i a).testBit c = true) _ _ by constructor <;> decide⟩
  case P1 =>
    exact ⟨(![0, 0] : Fin 2 → Fin 1), (![0, 0] : Fin 2 → Fin 1), show Shape (Λ := Fin 1) (Y := Fin 2)
      (fun i a c => (U.P1.mask i a).testBit c = true) _ _ by constructor <;> decide⟩
  case P2 =>
    exact ⟨(![0, 0] : Fin 2 → Fin 1), (![0, 0] : Fin 2 → Fin 1), show Shape (Λ := Fin 1) (Y := Fin 2)
      (fun i a c => (U.P2.mask i a).testBit c = true) _ _ by constructor <;> decide⟩
  case T =>
    exact ⟨(![0, 0, 0] : Fin 3 → Fin 1), (![0, 0, 0] : Fin 3 → Fin 1), show Shape (Λ := Fin 1) (Y := Fin 3)
      (fun i a c => (U.T.mask i a).testBit c = true) _ _ by constructor <;> decide⟩
  case Bf =>
    exact ⟨(![0] : Fin 1 → Fin 2), (![1] : Fin 1 → Fin 2), show Shape (Λ := Fin 2) (Y := Fin 1)
      (fun i a c => (U.Bf.mask i a).testBit c = true) _ _ by constructor <;> decide⟩
  case Bef =>
    exact ⟨(![0, 0] : Fin 2 → Fin 2), (![0, 1] : Fin 2 → Fin 2), show Shape (Λ := Fin 2) (Y := Fin 2)
      (fun i a c => (U.Bef.mask i a).testBit c = true) _ _ by constructor <;> decide⟩
  case Bfg =>
    exact ⟨(![0, 1] : Fin 2 → Fin 2), (![1, 1] : Fin 2 → Fin 2), show Shape (Λ := Fin 2) (Y := Fin 2)
      (fun i a c => (U.Bfg.mask i a).testBit c = true) _ _ by constructor <;> decide⟩
  case Befg =>
    exact ⟨(![0, 0, 1] : Fin 3 → Fin 2), (![0, 1, 1] : Fin 3 → Fin 2), show Shape (Λ := Fin 2) (Y := Fin 3)
      (fun i a c => (U.Befg.mask i a).testBit c = true) _ _ by constructor <;> decide⟩

theorem exists_shape : ∀ l : List U, ∃ p q : Cols l → Rows l, Shape (hit l) p q
  | [] => ⟨fun c => Fin.elim0 c, fun c => Fin.elim0 c, fun a => Fin.elim0 a, fun a => Fin.elim0 a,
      fun a => Fin.elim0 a, fun _ a => Fin.elim0 a, fun c => Fin.elim0 c⟩
  | u :: l => by
    obtain ⟨p, q, hs⟩ := unit_shape u
    obtain ⟨p', q', hs'⟩ := exists_shape l
    refine ⟨Sum.map p p', Sum.map q q', ?_, ?_, ?_, ?_, ?_⟩
    · rintro (a | a) (c | c) h
      exacts [congrArg Sum.inl (hs.lab0 a c h), h.elim, h.elim, congrArg Sum.inr (hs'.lab0 a c h)]
    · rintro (a | a) (c | c) h
      exacts [⟨congrArg Sum.inl (hs.lab1 a c h).1, congrArg Sum.inl (hs.lab1 a c h).2⟩, h.elim,
        h.elim, ⟨congrArg Sum.inr (hs'.lab1 a c h).1, congrArg Sum.inr (hs'.lab1 a c h).2⟩]
    · rintro (a | a) (c | c) h
      exacts [congrArg Sum.inl (hs.lab2 a c h), h.elim, h.elim, congrArg Sum.inr (hs'.lab2 a c h)]
    · rintro i (a | a) (c | c) (c' | c') h h'
      exacts [congrArg Sum.inl (hs.inj i a c c' h h'), h'.elim, h.elim, h.elim, h.elim, h.elim,
        h'.elim, congrArg Sum.inr (hs'.inj i a c c' h h')]
    · rintro (c | c) (c' | c') h h' hne
      · obtain ⟨d1, d2, d3, d4⟩ := hs.disj c c' (fun e => h (congrArg Sum.inl e))
          (fun e => h' (congrArg Sum.inl e)) (fun e => hne (congrArg Sum.inl e))
        exact ⟨fun e => d1 (Sum.inl_injective e), fun e => d2 (Sum.inl_injective e),
          fun e => d3 (Sum.inl_injective e), fun e => d4 (Sum.inl_injective e)⟩
      · exact ⟨Sum.inl_ne_inr, Sum.inl_ne_inr, Sum.inl_ne_inr, Sum.inl_ne_inr⟩
      · exact ⟨Sum.inr_ne_inl, Sum.inr_ne_inl, Sum.inr_ne_inl, Sum.inr_ne_inl⟩
      · obtain ⟨d1, d2, d3, d4⟩ := hs'.disj c c' (fun e => h (congrArg Sum.inr e))
          (fun e => h' (congrArg Sum.inr e)) (fun e => hne (congrArg Sum.inr e))
        exact ⟨fun e => d1 (Sum.inr_injective e), fun e => d2 (Sum.inr_injective e),
          fun e => d3 (Sum.inr_injective e), fun e => d4 (Sum.inr_injective e)⟩

/-- **The one-vertex inequality for all unit structures, `k ≥ 6`.** -/
theorem ovl_big {k : ℕ} (hk : 6 ≤ k) (l : List U) (hl : nrows l = k) : OVL k l := by
  classical
  intro F _ hF
  have hΛ : Fintype.card (Rows l) = k := by rw [card_Rows, hl]
  have : Nonempty (Rows l) := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨p, q, hs⟩ := exists_shape l
  let r0 : Rows l := Classical.arbitrary _
  refine OV_of_shape hk hΛ (by rw [Fintype.card_sum, card_Cols, hF])
    (p := Sum.elim p fun _ => r0) (q := Sum.elim q fun _ => r0) ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro a (c | c) h
    exacts [hs.lab0 a c h, h.elim]
  · rintro a (c | c) h
    exacts [hs.lab1 a c h, h.elim]
  · rintro a (c | c) h
    exacts [hs.lab2 a c h, h.elim]
  · rintro i a (c | c) (c' | c') h h'
    exacts [congrArg Sum.inl (hs.inj i a c c' h h'), h'.elim, h.elim, h.elim]
  · rintro (c | c) (c' | c') h h' hne
    exacts [hs.disj c c' h h' fun e => hne (congrArg Sum.inl e), absurd rfl h', absurd rfl h,
      absurd rfl h]

end Outerplanar.Wecc.ThreeRoot
