/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.PathNumbering
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Row plans and the coupling of the peeling lemma

A *row plan* (`PlanOK k s t x`) is a nonnegative `k × k` array `x i j` (rows and columns
`0, …, k - 1`) with row sums `s (k - 1)` (row `0`) and `t + k - 2` (other rows) and column sums
`t (k - 1)` (column `0`) and `s + k - 2` (other columns). The constant plan `xC` vanishes on the
diagonal; an *H1 plan* vanishes on `(0, 1)` and on `(i, i)`, `i ≥ 2`; an *H2 plan* on `(1, 0)`
and on `(i, i)`, `i ≥ 2`.

**The pair-row inequality** `PRHyp k s t`: there are an H1 plan and an H2 plan whose entropies
`planEnt` sum to at least twice the entropy `entC k s t = (k - 1) (ent s + ent t)` of `xC`.

* `genPlan` — row plans that are symmetric under permutations of the rows and columns `≥ 2`,
  with their sums (`genPlan_ok`) and entropy (`genPlan_ent`);
* `exists_coupling` — **Steps 1–4 of Lemma P**: under `PRHyp k s t`, for hub lists `S`, `T`, a
  bijection `τ : S → T` fixing `S ∩ T` and the list `L` of the peeled vertex there are a bijection
  `τ' : S → L` fixing `S ∩ L` and a nonnegative array `y c d e` (`c ∈ S`, `d ∈ T`, `e ∈ L`),
  vanishing on `e = d`, with the row sums of the law `λ_τ^R` and the column sums of the law
  `λ_{τ'}^{R'}` (in units of `κ`), and total entropy at least `k · entC k s t`.

## Provenance

`ai_research_notes/k24free/FABLE_SI_PATHS.md`, §3 (the constant chain) and §4 (Lemma P, Steps
1–4; the statement PR), refereed in `ai_research_notes/k24free/REFEREE_SI_PATHS.md` (§2–§3)
(2026-11 AI research collaboration on this repository).

Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc

open Finset Real

/-! ### Row plans -/

/-- The row and column sums of a row plan. -/
def PlanOK (k : ℕ) (s t : ℝ) (x : ℕ → ℕ → ℝ) : Prop :=
  (∀ i j, 0 ≤ x i j) ∧
  (∀ i < k, ∑ j ∈ range k, x i j = if i = 0 then s * ((k : ℝ) - 1) else t + (k : ℝ) - 2) ∧
  (∀ j < k, ∑ i ∈ range k, x i j = if j = 0 then t * ((k : ℝ) - 1) else s + (k : ℝ) - 2)

/-- The entropy of a row plan. -/
noncomputable def planEnt (k : ℕ) (x : ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ range k, ∑ j ∈ range k, negMulLog (x i j)

/-- The entropy of the constant plan. -/
noncomputable def entC (k : ℕ) (s t : ℝ) : ℝ := ((k : ℝ) - 1) * (negMulLog s + negMulLog t)

/-- **The pair-row inequality `PR(k; s, t)`.** -/
def PRHyp (k : ℕ) (s t : ℝ) : Prop :=
  ∃ x₁ x₂ : ℕ → ℕ → ℝ, PlanOK k s t x₁ ∧ x₁ 0 1 = 0 ∧ (∀ i, 2 ≤ i → i < k → x₁ i i = 0) ∧
    PlanOK k s t x₂ ∧ x₂ 1 0 = 0 ∧ (∀ i, 2 ≤ i → i < k → x₂ i i = 0) ∧
    2 * entC k s t ≤ planEnt k x₁ + planEnt k x₂

/-- A row plan symmetric under permutations of the rows and columns `≥ 2`, vanishing on
`(i, i)`, `i ≥ 2`. -/
def genPlan (a00 a01 a0j a10 a11 a1j ai0 ai1 aij : ℝ) (i j : ℕ) : ℝ :=
  if i = 0 then (if j = 0 then a00 else if j = 1 then a01 else a0j)
  else if i = 1 then (if j = 0 then a10 else if j = 1 then a11 else a1j)
  else if j = 0 then ai0 else if j = 1 then ai1 else if j = i then 0 else aij

theorem sum_range_split01 {k : ℕ} (hk : 2 ≤ k) (f : ℕ → ℝ) :
    ∑ j ∈ range k, f j = f 0 + f 1 + ∑ j ∈ Ico 2 k, f j := by
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), sum_eq_sum_Ico_succ_bot (by omega)]
  ring

theorem sum_Ico_const {k : ℕ} (hk : 2 ≤ k) (a : ℝ) : ∑ _j ∈ Ico 2 k, a = ((k : ℝ) - 2) * a := by
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hk]
  simp

theorem sum_Ico_hole {k i : ℕ} (hi : i ∈ Ico 2 k) (a : ℝ) :
    ∑ j ∈ Ico 2 k, (if j = i then 0 else a) = ((k : ℝ) - 3) * a := by
  have h : ∀ j ∈ Ico 2 k, (if j = i then 0 else a) = a - (if i = j then a else 0) := by
    intro j _
    by_cases h : j = i
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [sum_congr rfl h, sum_sub_distrib, sum_ite_eq, ite_eq_left hi,
    sum_Ico_const (by have := (mem_Ico.mp hi); omega)]
  ring

theorem genPlan_row {k : ℕ} (hk : 2 ≤ k) (a00 a01 a0j a10 a11 a1j ai0 ai1 aij : ℝ) (i : ℕ)
    (hi : i < k) :
    ∑ j ∈ range k, genPlan a00 a01 a0j a10 a11 a1j ai0 ai1 aij i j =
      if i = 0 then a00 + a01 + ((k : ℝ) - 2) * a0j
      else if i = 1 then a10 + a11 + ((k : ℝ) - 2) * a1j
      else ai0 + ai1 + ((k : ℝ) - 3) * aij := by
  rw [sum_range_split01 hk]
  by_cases h0 : i = 0
  · subst h0
    have : ∀ j ∈ Ico 2 k, genPlan a00 a01 a0j a10 a11 a1j ai0 ai1 aij 0 j = a0j := by
      intro j hj
      have := (mem_Ico.mp hj).1
      simp [genPlan, show j ≠ 0 by omega, show j ≠ 1 by omega]
    rw [sum_congr rfl this, sum_Ico_const hk]
    simp [genPlan]
  · by_cases h1 : i = 1
    · subst h1
      have : ∀ j ∈ Ico 2 k, genPlan a00 a01 a0j a10 a11 a1j ai0 ai1 aij 1 j = a1j := by
        intro j hj
        have := (mem_Ico.mp hj).1
        simp [genPlan, show j ≠ 0 by omega, show j ≠ 1 by omega]
      rw [sum_congr rfl this, sum_Ico_const hk]
      simp [genPlan]
    · have hiI : i ∈ Ico 2 k := mem_Ico.mpr ⟨by omega, hi⟩
      have : ∀ j ∈ Ico 2 k, genPlan a00 a01 a0j a10 a11 a1j ai0 ai1 aij i j
          = if j = i then 0 else aij := by
        intro j hj
        have := (mem_Ico.mp hj).1
        simp [genPlan, h0, h1, show j ≠ 0 by omega, show j ≠ 1 by omega]
      rw [sum_congr rfl this, sum_Ico_hole hiI]
      simp [genPlan, h0, h1]

theorem genPlan_col {k : ℕ} (hk : 2 ≤ k) (a00 a01 a0j a10 a11 a1j ai0 ai1 aij : ℝ) (j : ℕ)
    (hj : j < k) :
    ∑ i ∈ range k, genPlan a00 a01 a0j a10 a11 a1j ai0 ai1 aij i j =
      if j = 0 then a00 + a10 + ((k : ℝ) - 2) * ai0
      else if j = 1 then a01 + a11 + ((k : ℝ) - 2) * ai1
      else a0j + a1j + ((k : ℝ) - 3) * aij := by
  rw [sum_range_split01 hk]
  by_cases h0 : j = 0
  · subst h0
    have : ∀ i ∈ Ico 2 k, genPlan a00 a01 a0j a10 a11 a1j ai0 ai1 aij i 0 = ai0 := by
      intro i hi
      have := (mem_Ico.mp hi).1
      simp [genPlan, show i ≠ 0 by omega, show i ≠ 1 by omega]
    rw [sum_congr rfl this, sum_Ico_const hk]
    simp [genPlan]
  · by_cases h1 : j = 1
    · subst h1
      have : ∀ i ∈ Ico 2 k, genPlan a00 a01 a0j a10 a11 a1j ai0 ai1 aij i 1 = ai1 := by
        intro i hi
        have := (mem_Ico.mp hi).1
        simp [genPlan, show i ≠ 0 by omega, show i ≠ 1 by omega]
      rw [sum_congr rfl this, sum_Ico_const hk]
      simp [genPlan]
    · have hjI : j ∈ Ico 2 k := mem_Ico.mpr ⟨by omega, hj⟩
      have : ∀ i ∈ Ico 2 k, genPlan a00 a01 a0j a10 a11 a1j ai0 ai1 aij i j
          = if i = j then 0 else aij := by
        intro i hi
        have := (mem_Ico.mp hi).1
        simp [genPlan, h0, h1, show i ≠ 0 by omega, show i ≠ 1 by omega, eq_comm]
      rw [sum_congr rfl this, sum_Ico_hole hjI]
      simp [genPlan, h0, h1]

theorem genPlan_ent {k : ℕ} (hk : 2 ≤ k) (a00 a01 a0j a10 a11 a1j ai0 ai1 aij : ℝ) :
    planEnt k (genPlan a00 a01 a0j a10 a11 a1j ai0 ai1 aij) =
      negMulLog a00 + negMulLog a01 + ((k : ℝ) - 2) * negMulLog a0j
        + (negMulLog a10 + negMulLog a11 + ((k : ℝ) - 2) * negMulLog a1j)
        + ((k : ℝ) - 2) * (negMulLog ai0 + negMulLog ai1 + ((k : ℝ) - 3) * negMulLog aij) := by
  unfold planEnt
  have hrow : ∀ i ∈ range k, ∑ j ∈ range k, negMulLog (genPlan a00 a01 a0j a10 a11 a1j ai0 ai1 aij i j)
      = ∑ j ∈ range k, genPlan (negMulLog a00) (negMulLog a01) (negMulLog a0j) (negMulLog a10)
          (negMulLog a11) (negMulLog a1j) (negMulLog ai0) (negMulLog ai1) (negMulLog aij) i j := by
    intro i _
    refine sum_congr rfl fun j _ => ?_
    unfold genPlan
    split_ifs <;> simp
  rw [sum_congr rfl hrow, sum_range_split01 hk]
  rw [genPlan_row hk _ _ _ _ _ _ _ _ _ 0 (by omega), genPlan_row hk _ _ _ _ _ _ _ _ _ 1 (by omega)]
  have : ∀ i ∈ Ico 2 k, ∑ j ∈ range k, genPlan (negMulLog a00) (negMulLog a01) (negMulLog a0j)
      (negMulLog a10) (negMulLog a11) (negMulLog a1j) (negMulLog ai0) (negMulLog ai1)
      (negMulLog aij) i j = negMulLog ai0 + negMulLog ai1 + ((k : ℝ) - 3) * negMulLog aij := by
    intro i hi
    obtain ⟨h2, hik⟩ := mem_Ico.mp hi
    rw [genPlan_row hk _ _ _ _ _ _ _ _ _ i hik, ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [sum_congr rfl this, sum_Ico_const hk]
  simp

theorem genPlan_ok {k : ℕ} (hk : 2 ≤ k) {s t a00 a01 a0j a10 a11 a1j ai0 ai1 aij : ℝ}
    (h00 : 0 ≤ a00) (h01 : 0 ≤ a01) (h0j : 0 ≤ a0j) (h10 : 0 ≤ a10) (h11 : 0 ≤ a11)
    (h1j : 0 ≤ a1j) (hi0 : 0 ≤ ai0) (hi1 : 0 ≤ ai1) (hij : 0 ≤ aij)
    (r0 : a00 + a01 + ((k : ℝ) - 2) * a0j = s * ((k : ℝ) - 1))
    (r1 : a10 + a11 + ((k : ℝ) - 2) * a1j = t + (k : ℝ) - 2)
    (ri : ai0 + ai1 + ((k : ℝ) - 3) * aij = t + (k : ℝ) - 2)
    (c0 : a00 + a10 + ((k : ℝ) - 2) * ai0 = t * ((k : ℝ) - 1))
    (c1 : a01 + a11 + ((k : ℝ) - 2) * ai1 = s + (k : ℝ) - 2)
    (cj : a0j + a1j + ((k : ℝ) - 3) * aij = s + (k : ℝ) - 2) :
    PlanOK k s t (genPlan a00 a01 a0j a10 a11 a1j ai0 ai1 aij) := by
  refine ⟨fun i j => ?_, fun i hi => ?_, fun j hj => ?_⟩
  · unfold genPlan
    split_ifs <;> first | assumption | exact le_rfl
  · rw [genPlan_row hk _ _ _ _ _ _ _ _ _ i hi]
    split_ifs <;> assumption
  · rw [genPlan_col hk _ _ _ _ _ _ _ _ _ j hj]
    split_ifs <;> assumption

/-- The constant plan. -/
def xC (s t : ℝ) : ℕ → ℕ → ℝ := genPlan 0 s s t 0 1 t 1 1

theorem xC_ok {k : ℕ} (hk : 2 ≤ k) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : PlanOK k s t (xC s t) :=
  genPlan_ok hk le_rfl hs hs ht le_rfl zero_le_one ht zero_le_one zero_le_one
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)

theorem xC_ent {k : ℕ} (hk : 2 ≤ k) (s t : ℝ) : planEnt k (xC s t) = entC k s t := by
  rw [xC, genPlan_ent hk, entC]
  simp only [negMulLog_zero, negMulLog_one]
  ring

theorem xC_diag (s t : ℝ) (i : ℕ) : xC s t i i = 0 := by
  unfold xC genPlan
  split_ifs <;> simp_all

/-! ### Transport along numberings -/

theorem sum_transport_row {k : ℕ} {L : Finset ℕ} {κ : ℕ → ℕ}
    (hκ : Set.BijOn κ (L : Set ℕ) (range k : Set ℕ)) (F : ℕ → ℝ) :
    ∑ e ∈ L, F (κ e) = ∑ j ∈ range k, F j :=
  Finset.sum_nbij κ (fun _ he => hκ.mapsTo he) hκ.injOn hκ.surjOn (fun _ _ => rfl)

theorem sum_transport {k : ℕ} {T L : Finset ℕ} {ρ κ : ℕ → ℕ}
    (hρ : Set.BijOn ρ (T : Set ℕ) (range k : Set ℕ)) (hκ : Set.BijOn κ (L : Set ℕ) (range k : Set ℕ))
    (F : ℕ → ℕ → ℝ) :
    ∑ d ∈ T, ∑ e ∈ L, F (ρ d) (κ e) = ∑ i ∈ range k, ∑ j ∈ range k, F i j := by
  rw [Finset.sum_congr rfl fun d _ => sum_transport_row hκ (F (ρ d))]
  exact sum_transport_row hρ (fun i => ∑ j ∈ range k, F i j)

theorem bijOn_lt {k : ℕ} {T : Finset ℕ} {ρ : ℕ → ℕ} (hρ : Set.BijOn ρ (T : Set ℕ) (range k : Set ℕ))
    {d : ℕ} (hd : d ∈ T) : ρ d < k :=
  mem_range.mp (mem_coe.mp (hρ.mapsTo (mem_coe.mpr hd)))

theorem bijOn_eq_iff {k : ℕ} {T : Finset ℕ} {ρ : ℕ → ℕ}
    (hρ : Set.BijOn ρ (T : Set ℕ) (range k : Set ℕ)) {d r : ℕ} (hd : d ∈ T) (hr : r ∈ T) :
    ρ d = ρ r ↔ d = r :=
  ⟨fun h => hρ.injOn (mem_coe.mpr hd) (mem_coe.mpr hr) h, fun h => h ▸ rfl⟩

/-! ### The coupling -/

/-- **The coupling of Lemma P (Steps 1–4).** -/
theorem exists_coupling {k : ℕ} (hk : 3 ≤ k) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hPR : PRHyp k s t) {S T L : Finset ℕ} (hS : S.card = k) (hT : T.card = k) (hL : L.card = k)
    {τ : ℕ → ℕ} (hτ : Set.BijOn τ (S : Set ℕ) (T : Set ℕ)) (hτI : ∀ c ∈ S, c ∈ T → τ c = c) :
    ∃ τ' : ℕ → ℕ, Set.BijOn τ' (S : Set ℕ) (L : Set ℕ) ∧ (∀ c ∈ S, c ∈ L → τ' c = c) ∧
      ∃ y : ℕ → ℕ → ℕ → ℝ, (∀ c ∈ S, ∀ d e, 0 ≤ y c d e) ∧
        (∀ c ∈ S, ∀ d ∈ T, d ∈ L → y c d d = 0) ∧
        (∀ c ∈ S, ∀ d ∈ T, ∑ e ∈ L, y c d e =
          if d = τ c then s * ((k : ℝ) - 1) else t + (k : ℝ) - 2) ∧
        (∀ c ∈ S, ∀ e ∈ L, ∑ d ∈ T, y c d e =
          if e = τ' c then t * ((k : ℝ) - 1) else s + (k : ℝ) - 2) ∧
        (k : ℝ) * entC k s t ≤ ∑ c ∈ S, ∑ d ∈ T, ∑ e ∈ L, negMulLog (y c d e) := by
  obtain ⟨x₁, x₂, hx₁, hx₁01, hx₁d, hx₂, hx₂10, hx₂d, hPRe⟩ := hPR
  obtain ⟨τ', hτ', hτ'I, hτ'X⟩ := exists_tauP (hS.trans hL.symm) hτ hτI
  set H1 := S.filter fun c => c ∈ L ∧ c ∉ T ∧ τ c ∈ L with hH1
  set H2 := S.filter fun c => c ∉ L ∧ τ c ∉ L ∧ τ' c ∈ T with hH2
  have hcard := card_H1_eq_H2 hτ hτI hτ' hτ'I hτ'X
  rw [← hH1, ← hH2] at hcard
  -- the plan and numbering of each row
  have hrow : ∀ c ∈ S, ∃ (x : ℕ → ℕ → ℝ) (ρ κ : ℕ → ℕ),
      Set.BijOn ρ (T : Set ℕ) (range k : Set ℕ) ∧ Set.BijOn κ (L : Set ℕ) (range k : Set ℕ) ∧
      ρ (τ c) = 0 ∧ κ (τ' c) = 0 ∧ PlanOK k s t x ∧ (∀ d ∈ T, d ∈ L → x (ρ d) (κ d) = 0) ∧
      planEnt k x = if c ∈ H1 then planEnt k x₁ else if c ∈ H2 then planEnt k x₂
        else entC k s t := by
    intro c hc
    have hτc : τ c ∈ T := hτ.mapsTo (mem_coe.mpr hc)
    have hτ'c : τ' c ∈ L := hτ'.mapsTo (mem_coe.mpr hc)
    by_cases h1 : c ∈ H1
    · obtain ⟨-, hcL, hcT, hτcL⟩ := mem_filter.mp h1
      obtain ⟨ρ, κ, hρ, hκ, hρ0, hκ0, hκ1, hfix⟩ := num_H1 hT hL hτc hτcL hcL hcT
      refine ⟨x₁, ρ, κ, hρ, hκ, hρ0, by rw [hτ'I c hc hcL]; exact hκ0, hx₁, fun d hd hdL => ?_,
        by rw [ite_eq_left h1]⟩
      by_cases hdτ : d = τ c
      · subst hdτ; rw [hρ0, hκ1, hx₁01]
      · rw [hfix d hd hdL hdτ]
        refine hx₁d _ ?_ (bijOn_lt hκ hdL)
        have h0 : κ d ≠ 0 := by
          rw [← hfix d hd hdL hdτ, ← hρ0]; exact fun h => hdτ ((bijOn_eq_iff hρ hd hτc).mp h)
        have h1' : κ d ≠ 1 := by
          rw [← hκ1]; exact fun h => hdτ ((bijOn_eq_iff hκ hdL hτcL).mp h)
        omega
    · by_cases h2 : c ∈ H2
      · obtain ⟨-, hcL, hτcL, hτ'cT⟩ := mem_filter.mp h2
        obtain ⟨ρ, κ, hρ, hκ, hρ0, hκ0, hρ1, hfix⟩ := num_H2 hT hL hτc hτcL hτ'c hτ'cT
        refine ⟨x₂, ρ, κ, hρ, hκ, hρ0, hκ0, hx₂, fun d hd hdL => ?_,
          by rw [ite_eq_right h1, ite_eq_left h2]⟩
        by_cases hdτ : d = τ' c
        · subst hdτ; rw [hρ1, hκ0, hx₂10]
        · rw [hfix d hd hdL hdτ]
          refine hx₂d _ ?_ (bijOn_lt hκ hdL)
          have h0 : κ d ≠ 0 := by
            rw [← hκ0]; exact fun h => hdτ ((bijOn_eq_iff hκ hdL hτ'c).mp h)
          have h1' : κ d ≠ 1 := by
            rw [← hfix d hd hdL hdτ, ← hρ1]
            exact fun h => hdτ ((bijOn_eq_iff hρ hd hτ'cT).mp h)
          omega
      · -- a row of constant type
        have hc1 : τ c ∈ L → τ c = τ' c := by
          intro hτcL
          by_cases hcL : c ∈ L
          · by_cases hcT : c ∈ T
            · rw [hτI c hc hcT, hτ'I c hc hcL]
            · exact absurd (mem_filter.mpr ⟨hc, hcL, hcT, hτcL⟩) h1
          · rw [hτ'X c hc hcL hτcL]
        have hc2 : τ' c ∈ T → τ' c = τ c := by
          intro hτ'cT
          by_cases hcL : c ∈ L
          · have hcT : c ∈ T := by rw [← hτ'I c hc hcL]; exact hτ'cT
            rw [hτI c hc hcT, hτ'I c hc hcL]
          · by_cases hτcL : τ c ∈ L
            · rw [hτ'X c hc hcL hτcL]
            · exact absurd (mem_filter.mpr ⟨hc, hcL, hτcL, hτ'cT⟩) h2
        obtain ⟨ρ, κ, hρ, hκ, hρ0, hκ0, hfix⟩ := num_C hT hL hτc hτ'c hc1 hc2
        refine ⟨xC s t, ρ, κ, hρ, hκ, hρ0, hκ0, xC_ok (by omega) hs ht, fun d hd hdL => ?_,
          by rw [ite_eq_right h1, ite_eq_right h2, xC_ent (by omega)]⟩
        rw [hfix d hd hdL, xC_diag]
  choose! x ρ κ hρ hκ hρ0 hκ0 hxok hxz hxent using hrow
  refine ⟨τ', hτ', hτ'I, fun c d e => x c (ρ c d) (κ c e), fun c hc d e => (hxok c hc).1 _ _,
    ?_, ?_, ?_, ?_⟩
  · intro c hc d hd hdL
    exact hxz c hc d hd hdL
  · intro c hc d hd
    simp only
    rw [sum_transport_row (hκ c hc) (fun j => x c (ρ c d) j), (hxok c hc).2.1 _ (bijOn_lt (hρ c hc) hd)]
    have hτc : τ c ∈ T := hτ.mapsTo (mem_coe.mpr hc)
    have : ρ c d = 0 ↔ d = τ c := by rw [← hρ0 c hc]; exact bijOn_eq_iff (hρ c hc) hd hτc
    by_cases h : d = τ c
    · rw [ite_eq_left (this.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (this.mp h')), ite_eq_right h]
  · intro c hc e he
    simp only
    rw [sum_transport_row (hρ c hc) (fun i => x c i (κ c e)), (hxok c hc).2.2 _ (bijOn_lt (hκ c hc) he)]
    have hτ'c : τ' c ∈ L := hτ'.mapsTo (mem_coe.mpr hc)
    have : κ c e = 0 ↔ e = τ' c := by rw [← hκ0 c hc]; exact bijOn_eq_iff (hκ c hc) he hτ'c
    by_cases h : e = τ' c
    · rw [ite_eq_left (this.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (this.mp h')), ite_eq_right h]
  · -- the entropy
    have hE : ∀ c ∈ S, ∑ d ∈ T, ∑ e ∈ L, negMulLog (x c (ρ c d) (κ c e)) = planEnt k (x c) :=
      fun c hc => sum_transport (hρ c hc) (hκ c hc) (fun i j => negMulLog (x c i j))
    rw [sum_congr rfl hE, sum_congr rfl hxent]
    have hdisj : ∀ c ∈ H1, c ∉ H2 := fun c h1 h2 => (mem_filter.mp h2).2.1 (mem_filter.mp h1).2.1
    have hsplit : ∑ c ∈ S, (if c ∈ H1 then planEnt k x₁ else if c ∈ H2 then planEnt k x₂
        else entC k s t) = (H1.card : ℝ) * planEnt k x₁ + (H2.card : ℝ) * planEnt k x₂
          + ((k : ℝ) - H1.card - H2.card) * entC k s t := by
      rw [sum_ite, sum_ite, sum_const, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
        nsmul_eq_mul]
      have e1 : S.filter (fun c => c ∈ H1) = H1 := by
        ext c; simp only [mem_filter, hH1]; tauto
      have e2 : (S.filter (fun c => c ∉ H1)).filter (fun c => c ∈ H2) = H2 := by
        ext c; simp only [mem_filter, hH1, hH2]; tauto
      have e3 := card_filter_add_card_filter_not (s := S) (fun c => c ∈ H1)
      have e4 := card_filter_add_card_filter_not (s := S.filter (fun c => c ∉ H1))
        (fun c => c ∈ H2)
      rw [e1] at e3 ⊢
      rw [e2] at e4 ⊢
      have : (((S.filter (fun c => c ∉ H1)).filter (fun c => c ∉ H2)).card : ℝ)
          = (k : ℝ) - H1.card - H2.card := by
        have : ((S.filter (fun c => c ∉ H1)).filter (fun c => c ∉ H2)).card
            = k - H1.card - H2.card := by omega
        rw [this]
        have hle : H1.card + H2.card ≤ k := by omega
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      rw [this]
      ring
    rw [hsplit, hcard]
    have : (H2.card : ℝ) * (planEnt k x₁ + planEnt k x₂ - 2 * entC k s t) ≥ 0 :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    nlinarith

end Outerplanar.Wecc
