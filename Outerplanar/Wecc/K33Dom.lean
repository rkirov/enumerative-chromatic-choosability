/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.K33Coef
import Outerplanar.Wecc.K33Small

/-!
# Coefficient domination: the comparison

`cT_le`: for `k ≥ 6` and a structure of `Shape`, `cT k h T ≤ cT k (cst Y) T` whenever
`1 ≤ #T ≤ 3`. See `Outerplanar/Wecc/K33Coef.lean` for the outline.

* `cT_one`, `cT_two`, `cT_three` — the three cardinalities;
* `check3` — the finite check behind `cT_three`: six triples of labels, coincidence patterns of
  the six labels `q y, p y` (`y ∈ T`), weights `27`, `64`, `125`, total at most `162 = 6 · 27`.

## Provenance

`ai_research_notes/k24free/FABLE_R19B_K33.md`, §3.3 (Lemma Dom), refereed in
`ai_research_notes/k24free/REFEREE_R19B.md`, §2 (2026-12 AI research collaboration on this
repository). The case division used here is new.

Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.ThreeRoot

open Finset

/-! ### The finite check for three colours -/

/-- Boolean implication. -/
def imp (a b : Bool) : Bool := !a || b

theorem imp_iff {a b : Bool} : imp a b = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> simp [imp]

/-- All triples of Booleans. -/
def allB3 (f : Bool → Bool → Bool → Bool) : Bool :=
  f false false false && f false false true && f false true false && f false true true &&
  f true false false && f true false true && f true true false && f true true true

theorem allB3_iff {f : Bool → Bool → Bool → Bool} :
    allB3 f = true ↔ ∀ a b c, f a b c = true := by
  simp only [allB3, Bool.and_eq_true, Bool.forall_bool]
  tauto

/-- The weight of a triple of label codes at `k = 6`. -/
def g3 (a b c : ℕ) : ℕ :=
  bif a == b then (bif b == c then 125 else 64) else bif a == c || b == c then 64 else 27

/-- One of the six triples. -/
def tm (a b c : Bool) (g : ℕ) : ℕ := bif a && b && c then g else 0

/-- Two colours with two labels each have disjoint labels. -/
def ffok (q p q' p' : ℕ) : Bool :=
  p == q || p' == q' || (p != p' && p != q' && q != p' && q != q')

/-- Colours present in one position have different labels there. -/
def posok (a b c : Bool) (x y z : ℕ) : Bool :=
  !(a && b && x == y) && !(a && c && x == z) && !(b && c && y == z)

/-- The check for one pattern of labels. -/
def vcheck (q1 p1 q2 p2 q3 p3 : ℕ) : Bool :=
  allB3 fun v01 v02 v03 => imp (posok v01 v02 v03 q1 q2 q3) <|
  allB3 fun v11 v12 v13 => imp (posok v11 v12 v13 p1 p2 p3 && imp v11 (p1 == q1) &&
    imp v12 (p2 == q2) && imp v13 (p3 == q3)) <|
  allB3 fun v21 v22 v23 => imp (posok v21 v22 v23 p1 p2 p3) <|
    Nat.ble (tm v01 v12 v23 (g3 q1 p2 p3) + tm v01 v13 v22 (g3 q1 p3 p2) +
      tm v02 v11 v23 (g3 q2 p1 p3) + tm v02 v13 v21 (g3 q2 p3 p1) +
      tm v03 v11 v22 (g3 q3 p1 p2) + tm v03 v12 v21 (g3 q3 p2 p1)) 162

/-- The check over all patterns of six labels, coded by first occurrence. -/
def check3 : Bool :=
  allN (fun p1 => allN (fun q2 => imp (q2 == 2 || q2 == 0 || q2 == p1) <|
    allN (fun p2 => imp (p2 == 3 || p2 == 0 || p2 == p1 || p2 == q2) <| imp (ffok 0 p1 q2 p2) <|
    allN (fun q3 => imp (q3 == 4 || q3 == 0 || q3 == p1 || q3 == q2 || q3 == p2) <|
    allN (fun p3 => imp (p3 == 5 || p3 == 0 || p3 == p1 || p3 == q2 || p3 == p2 || p3 == q3) <|
      imp (ffok 0 p1 q3 p3) <| imp (ffok q2 p2 q3 p3) <| vcheck 0 p1 q2 p2 q3 p3) 6) 5) 4) 3) 2

theorem check3_ok : check3 = true := by decide +kernel

section Dom

variable {Λ Y : Type} [DecidableEq Λ] [DecidableEq Y] [Fintype Λ] [Fintype Y] {k : ℕ}

/-- The code of a label: the index of its first occurrence among six labels. -/
def code (z0 z1 z2 z3 z4 z5 x : Λ) : ℕ :=
  if x = z0 then 0 else if x = z1 then 1 else if x = z2 then 2 else if x = z3 then 3
    else if x = z4 then 4 else if x = z5 then 5 else 6

theorem code_inj (z0 z1 z2 z3 z4 z5 x y : Λ) (hx : code z0 z1 z2 z3 z4 z5 x < 6)
    (h : code z0 z1 z2 z3 z4 z5 x = code z0 z1 z2 z3 z4 z5 y) : x = y := by
  revert h hx
  unfold code
  split_ifs <;> intro hx h <;> first | omega | simp_all

/-- The finite check, for labels of any type. -/
theorem vcheck_of_labels (q1 p1 q2 p2 q3 p3 : Λ)
    (h12 : p1 ≠ q1 → p2 ≠ q2 → p1 ≠ p2 ∧ p1 ≠ q2 ∧ q1 ≠ p2 ∧ q1 ≠ q2)
    (h13 : p1 ≠ q1 → p3 ≠ q3 → p1 ≠ p3 ∧ p1 ≠ q3 ∧ q1 ≠ p3 ∧ q1 ≠ q3)
    (h23 : p2 ≠ q2 → p3 ≠ q3 → p2 ≠ p3 ∧ p2 ≠ q3 ∧ q2 ≠ p3 ∧ q2 ≠ q3) :
    ∃ φ : Λ → ℕ, (∀ x ∈ ({q1, p1, q2, p2, q3, p3} : Finset Λ),
        ∀ y ∈ ({q1, p1, q2, p2, q3, p3} : Finset Λ), φ x = φ y ↔ x = y) ∧
      vcheck (φ q1) (φ p1) (φ q2) (φ p2) (φ q3) (φ p3) = true := by
  set φ := code q1 p1 q2 p2 q3 p3 with hφ
  have c0 : φ q1 = 0 := by simp [hφ, code]
  have c1 : φ p1 = 1 ∨ φ p1 = 0 := by
    by_cases h : p1 = q1
    · right; rw [h, c0]
    · left; simp [hφ, code, h]
  have c2 : φ q2 = 2 ∨ φ q2 = 0 ∨ φ q2 = φ p1 := by
    by_cases h : q2 = q1
    · rw [h]; simp [c0]
    by_cases h' : q2 = p1
    · rw [h']; simp
    left; simp [hφ, code, h, h']
  have c3 : φ p2 = 3 ∨ φ p2 = 0 ∨ φ p2 = φ p1 ∨ φ p2 = φ q2 := by
    by_cases h : p2 = q1
    · rw [h]; simp [c0]
    by_cases h' : p2 = p1
    · rw [h']; simp
    by_cases h'' : p2 = q2
    · rw [h'']; simp
    left; simp [hφ, code, h, h', h'']
  have c4 : φ q3 = 4 ∨ φ q3 = 0 ∨ φ q3 = φ p1 ∨ φ q3 = φ q2 ∨ φ q3 = φ p2 := by
    by_cases h : q3 = q1
    · rw [h]; simp [c0]
    by_cases h' : q3 = p1
    · rw [h']; simp
    by_cases h'' : q3 = q2
    · rw [h'']; simp
    by_cases h3 : q3 = p2
    · rw [h3]; simp
    left; simp [hφ, code, h, h', h'', h3]
  have c5 : φ p3 = 5 ∨ φ p3 = 0 ∨ φ p3 = φ p1 ∨ φ p3 = φ q2 ∨ φ p3 = φ p2 ∨ φ p3 = φ q3 := by
    by_cases h : p3 = q1
    · rw [h]; simp [c0]
    by_cases h' : p3 = p1
    · rw [h']; simp
    by_cases h'' : p3 = q2
    · rw [h'']; simp
    by_cases h3 : p3 = p2
    · rw [h3]; simp
    by_cases h4 : p3 = q3
    · rw [h4]; simp
    left; simp [hφ, code, h, h', h'', h3, h4]
  have hlt : ∀ x ∈ ({q1, p1, q2, p2, q3, p3} : Finset Λ), φ x < 6 := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hinj : ∀ x ∈ ({q1, p1, q2, p2, q3, p3} : Finset Λ),
      ∀ y ∈ ({q1, p1, q2, p2, q3, p3} : Finset Λ), φ x = φ y ↔ x = y := fun x hx y _ =>
    ⟨code_inj _ _ _ _ _ _ x y (hlt x hx), fun h => by rw [h]⟩
  refine ⟨φ, hinj, ?_⟩
  have i1 : ∀ {x y}, x ∈ ({q1, p1, q2, p2, q3, p3} : Finset Λ) →
      y ∈ ({q1, p1, q2, p2, q3, p3} : Finset Λ) → x ≠ y → φ x ≠ φ y := fun hx hy h h' =>
    h ((hinj _ hx _ hy).mp h')
  have ff : ∀ {q p q' p' : Λ}, q ∈ ({q1, p1, q2, p2, q3, p3} : Finset Λ) →
      p ∈ ({q1, p1, q2, p2, q3, p3} : Finset Λ) → q' ∈ ({q1, p1, q2, p2, q3, p3} : Finset Λ) →
      p' ∈ ({q1, p1, q2, p2, q3, p3} : Finset Λ) →
      (p ≠ q → p' ≠ q' → p ≠ p' ∧ p ≠ q' ∧ q ≠ p' ∧ q ≠ q') →
      ffok (φ q) (φ p) (φ q') (φ p') = true := by
    intro q p q' p' hq hp hq' hp' h
    simp only [ffok, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
    by_cases e1 : p = q
    · left; left; rw [e1]
    by_cases e2 : p' = q'
    · left; right; rw [e2]
    obtain ⟨a, b, c, d⟩ := h e1 e2
    exact Or.inr ⟨⟨⟨i1 hp hp' a, i1 hp hq' b⟩, i1 hq hp' c⟩, i1 hq hq' d⟩
  have h := check3_ok
  simp only [check3, allN_iff, imp_iff] at h
  have f1 := ff (q := q1) (p := p1) (q' := q2) (p' := p2) (by simp) (by simp) (by simp) (by simp) h12
  have f2 := ff (q := q1) (p := p1) (q' := q3) (p' := p3) (by simp) (by simp) (by simp) (by simp) h13
  have f3 := ff (q := q2) (p := p2) (q' := q3) (p' := p3) (by simp) (by simp) (by simp) (by simp) h23
  rw [c0] at f1 f2 ⊢
  clear hφ hinj i1 ff hlt
  exact h (φ p1) (by omega) (φ q2) (by omega) (by simpa [or_assoc] using c2) (φ p2) (by omega)
    (by simpa [or_assoc] using c3) f1 (φ q3) (by omega) (by simpa [or_assoc] using c4) (φ p3)
    (by omega) (by simpa [or_assoc] using c5) f2 f3

/-! ### Numerical facts -/

theorem wa_pos (hk : 6 ≤ k) : 0 < wa k := by
  have : (6 : ℝ) ≤ k := by exact_mod_cast hk
  unfold wa; have : (0 : ℝ) < k - 3 := by linarith
  positivity

theorem wb_le (hk : 6 ≤ k) : wb k ≤ wa k / 27 * 64 := by
  have : (6 : ℝ) ≤ k := by exact_mod_cast hk
  have h := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ k - 2)
    (by linarith : (k : ℝ) - 2 ≤ 4 / 3 * (k - 3)) 3
  unfold wa wb
  calc ((k : ℝ) - 2) ^ 3 ≤ (4 / 3 * (k - 3)) ^ 3 := h
    _ = _ := by ring

theorem wc_le (hk : 6 ≤ k) : wc k ≤ wa k / 27 * 125 := by
  have : (6 : ℝ) ≤ k := by exact_mod_cast hk
  have h := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ k - 1)
    (by linarith : (k : ℝ) - 1 ≤ 5 / 3 * (k - 3)) 3
  unfold wa wc
  calc ((k : ℝ) - 1) ^ 3 ≤ (5 / 3 * (k - 3)) ^ 3 := h
    _ = _ := by ring

theorem num_one (hk : 6 ≤ k) : pl k + pl k ≤ 3 * pl k - 3 * (wc k + ((k : ℝ) - 1) * wb k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have : 3 * pl (6 + m) - 3 * (wc (6 + m) + (((6 + m : ℕ) : ℝ) - 1) * wb (6 + m))
      - (pl (6 + m) + pl (6 + m)) = (m : ℝ) ^ 5 + 18 * m ^ 4 + 126 * m ^ 3 + 420 * m ^ 2
        + 633 * m + 290 := by
    unfold pl wa wb wc; push_cast; ring
  have h2 : (0 : ℝ) ≤ (m : ℝ) ^ 5 + 18 * m ^ 4 + 126 * m ^ 3 + 420 * m ^ 2
        + 633 * m + 290 := by positivity
  linarith

theorem num_two_a (hk : 6 ≤ k) : 2 * (wc k + ((k : ℝ) - 1) * wb k)
    ≤ 6 * wb k + 6 * (((k : ℝ) - 2) * wa k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have : 6 * wb (6 + m) + 6 * ((((6 + m : ℕ) : ℝ) - 2) * wa (6 + m))
      - 2 * (wc (6 + m) + (((6 + m : ℕ) : ℝ) - 1) * wb (6 + m))
      = 4 * (m : ℝ) ^ 4 + 48 * m ^ 3 + 204 * m ^ 2 + 340 * m + 142 := by
    unfold wa wb wc; push_cast; ring
  have h2 : (0 : ℝ) ≤ 4 * (m : ℝ) ^ 4 + 48 * m ^ 3 + 204 * m ^ 2 + 340 * m + 142 := by positivity
  linarith

theorem num_two_b (hk : 6 ≤ k) : wc k + 2 * (((k : ℝ) - 1) * wb k) + (2 * wb k
    + ((k : ℝ) - 2) * wa k) ≤ 6 * wb k + 6 * (((k : ℝ) - 2) * wa k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have : 6 * wb (6 + m) + 6 * ((((6 + m : ℕ) : ℝ) - 2) * wa (6 + m))
      - (wc (6 + m) + 2 * ((((6 + m : ℕ) : ℝ) - 1) * wb (6 + m)) + (2 * wb (6 + m)
    + (((6 + m : ℕ) : ℝ) - 2) * wa (6 + m)))
      = 3 * (m : ℝ) ^ 4 + 34 * m ^ 3 + 132 * m ^ 2 + 184 * m + 31 := by
    unfold wa wb wc; push_cast; ring
  have h2 : (0 : ℝ) ≤ 3 * (m : ℝ) ^ 4 + 34 * m ^ 3 + 132 * m ^ 2 + 184 * m + 31 := by positivity
  linarith

theorem num_two_c (hk : 6 ≤ k) : 4 * (2 * wb k + ((k : ℝ) - 2) * wa k)
    ≤ 6 * wb k + 6 * (((k : ℝ) - 2) * wa k) := by
  have h6 : (6 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 := wb_le hk
  have h2 := wa_pos hk
  nlinarith

/-! ### The comparison -/

open Classical in
/-- The union bound. -/
theorem cT_le_sum {ι : Type} (s : Finset ι) {h : Fin 3 → Λ → Y → Prop} {T : Finset Y}
    (P : ι → Λ × Λ × Λ → Prop) (hP : ∀ t, (∀ y ∈ T, Hit h t y) → ∃ i ∈ s, P i t) :
    cT k h T ≤ ∑ i ∈ s, ∑ t, if P i t then om k t else 0 := by
  unfold cT
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun t _ => ?_
  split_ifs with ht
  · obtain ⟨i, hi, hPi⟩ := hP t ht
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i => if P i t then om k t else 0)
      (fun j _ => ?_) hi)
    · rw [ite_eq_left hPi]
    · split_ifs; exacts [om_nonneg _ _, le_rfl]
  · exact Finset.sum_nonneg fun i _ => by split_ifs; exacts [om_nonneg _ _, le_rfl]

open Classical in
/-- The union bound for two events. -/
theorem cT_le_two {h : Fin 3 → Λ → Y → Prop} {T : Finset Y} (P Q : Λ × Λ × Λ → Prop)
    (hP : ∀ t, (∀ y ∈ T, Hit h t y) → P t ∨ Q t) :
    cT k h T ≤ ∑ t, (if P t then om k t else 0) + ∑ t, if Q t then om k t else 0 := by
  have := cT_le_sum (k := k) (univ : Finset Bool) (T := T) (h := h) (fun b => bif b then P else Q)
    (fun t ht => by
      rcases hP t ht with h1 | h1
      exacts [⟨true, mem_univ _, h1⟩, ⟨false, mem_univ _, h1⟩])
  simpa using this

variable {h : Fin 3 → Λ → Y → Prop} {p q : Y → Λ}

/-- The ways in which a triple forbids a colour. -/
theorem Shape.hit_iff (hs : Shape h p q) (t : Λ × Λ × Λ) (y : Y) (hh : Hit h t y) :
    (t.1 = q y ∧ h 0 (q y) y) ∨ (t.2.1 = p y ∧ h 1 (p y) y) ∨ (t.2.2 = p y ∧ h 2 (p y) y) := by
  rcases hh with hh | hh | hh
  · have := hs.lab0 _ _ hh; rw [this] at hh; exact Or.inl ⟨this, hh⟩
  · have := (hs.lab1 _ _ hh).1; rw [this] at hh; exact Or.inr (Or.inl ⟨this, hh⟩)
  · have := hs.lab2 _ _ hh; rw [this] at hh; exact Or.inr (Or.inr ⟨this, hh⟩)

theorem cT_one (hk : 6 ≤ k) (hΛ : Fintype.card Λ = k) (hY : Fintype.card Y = k)
    (hs : Shape h p q) (y : Y) : cT k h {y} ≤ cT k (cst Y) {y} := by
  classical
  by_cases hpq : p y = q y
  · exact cT_le_of_single hs (hY.trans hΛ.symm) (by simpa using hpq) (by simp)
  refine le_trans ?_ ((num_one hk).trans (cst_one (by omega) hY y))
  have hb := cT_le_two (k := k) (h := h) (T := {y}) (fun t => t.1 = q y) (fun t => t.2.2 = p y)
    (fun t ht => by
      rcases hs.hit_iff t y (ht y (by simp)) with h0 | h0 | h0
      · exact Or.inl h0.1
      · exact absurd (hs.lab1 _ _ h0.2).2 hpq
      · exact Or.inr h0.1)
  refine hb.trans (le_of_eq ?_)
  congr 1
  · rw [← sum_pl (by omega) hΛ (q y)]; exact Finset.sum_congr rfl fun t _ => by congr
  · rw [← sum_pl'' (by omega) hΛ (p y)]; exact Finset.sum_congr rfl fun t _ => by congr

/-- Two single colours at the same label. -/
theorem cT_two_same (hk : 6 ≤ k) (hΛ : Fintype.card Λ = k) (hs : Shape h p q) {y z : Y}
    (hyz : y ≠ z) (hy : p y = q y) (hz : p z = q z) (hp : p y = p z) :
    cT k h {y, z} ≤ 2 * (wc k + ((k : ℝ) - 1) * wb k) := by
  classical
  set u := p y with hu
  have hne : ∀ i, h i u y → ¬ h i u z := fun i h1 h2 => hyz (hs.inj i u y z h1 h2)
  have hits : ∀ t : Λ × Λ × Λ, (∀ x ∈ ({y, z} : Finset Y), Hit h t x) →
      ((t.1 = u ∧ h 0 u y) ∨ (t.2.1 = u ∧ h 1 u y) ∨ (t.2.2 = u ∧ h 2 u y)) ∧
      ((t.1 = u ∧ h 0 u z) ∨ (t.2.1 = u ∧ h 1 u z) ∨ (t.2.2 = u ∧ h 2 u z)) := by
    intro t ht
    have h1 := hs.hit_iff t y (ht y (by simp))
    have h2 := hs.hit_iff t z (ht z (by simp))
    rw [← hz, ← hp] at h2
    rw [← hy] at h1
    exact ⟨h1, h2⟩
  have hl : ln k u u = wc k + ((k : ℝ) - 1) * wb k := by simp [ln]
  have s01 := sum_l01 (k := k) (by omega) hΛ u u
  have s02 := sum_l02 (k := k) (by omega) hΛ u u
  have s12 := sum_l12 (k := k) (by omega) hΛ u u
  rw [hl] at s01 s02 s12
  have n0 := hne 0
  have n1 := hne 1
  have n2 := hne 2
  rw [two_mul]
  by_cases v0 : h 0 u y <;> by_cases v1 : h 1 u y
  · -- `z` sits in position `2` only
    nth_rewrite 1 [← s02]
    rw [← s12]
    refine (cT_le_two (fun t => t.1 = u ∧ t.2.2 = u) (fun t => t.2.1 = u ∧ t.2.2 = u)
      fun t ht => ?_).trans (le_of_eq (by congr!))
    obtain ⟨a, b⟩ := hits t ht
    clear * - a b n0 n1 n2 v0 v1
    tauto
  · by_cases v2 : h 2 u y
    · nth_rewrite 1 [← s01]
      rw [← s12]
      refine (cT_le_two (fun t => t.1 = u ∧ t.2.1 = u) (fun t => t.2.1 = u ∧ t.2.2 = u)
        fun t ht => ?_).trans (le_of_eq (by congr!))
      obtain ⟨a, b⟩ := hits t ht
      clear * - a b n0 n1 n2 v0 v1 v2
      tauto
    · nth_rewrite 1 [← s01]
      rw [← s02]
      refine (cT_le_two (fun t => t.1 = u ∧ t.2.1 = u) (fun t => t.1 = u ∧ t.2.2 = u)
        fun t ht => ?_).trans (le_of_eq (by congr!))
      obtain ⟨a, b⟩ := hits t ht
      clear * - a b n0 n1 n2 v0 v1 v2
      tauto
  · by_cases v2 : h 2 u y
    · nth_rewrite 1 [← s01]
      rw [← s02]
      refine (cT_le_two (fun t => t.1 = u ∧ t.2.1 = u) (fun t => t.1 = u ∧ t.2.2 = u)
        fun t ht => ?_).trans (le_of_eq (by congr!))
      obtain ⟨a, b⟩ := hits t ht
      clear * - a b n0 n1 n2 v0 v1 v2
      tauto
    · nth_rewrite 1 [← s01]
      rw [← s12]
      refine (cT_le_two (fun t => t.1 = u ∧ t.2.1 = u) (fun t => t.2.1 = u ∧ t.2.2 = u)
        fun t ht => ?_).trans (le_of_eq (by congr!))
      obtain ⟨a, b⟩ := hits t ht
      clear * - a b n0 n1 n2 v0 v1 v2
      tauto
  · nth_rewrite 1 [← s02]
    rw [← s12]
    refine (cT_le_two (fun t => t.1 = u ∧ t.2.2 = u) (fun t => t.2.1 = u ∧ t.2.2 = u)
      fun t ht => ?_).trans (le_of_eq (by congr!))
    obtain ⟨a, b⟩ := hits t ht
    clear * - a b n0 n1 n2 v0 v1
    tauto

open Classical in
/-- The union bound for three events, two of which overlap in one triple. -/
theorem cT_le_overlap {T : Finset Y} (P Q R : Λ × Λ × Λ → Prop) (s : Λ × Λ × Λ) (hPs : P s)
    (hQs : Q s) (hP : ∀ t, (∀ y ∈ T, Hit h t y) → P t ∨ Q t ∨ R t) :
    cT k h T ≤ ∑ t, (if P t then om k t else 0) + ∑ t, (if Q t then om k t else 0) +
      ∑ t, (if R t then om k t else 0) - om k s := by
  rw [← sum_pt s.1 s.2.1 s.2.2]
  unfold cT
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  have h0 := om_nonneg k t
  by_cases hts : t = s
  · subst hts
    simp only [hPs, hQs, ite_true]
    split_ifs <;> linarith
  · rw [ite_eq_right (show ¬ t = (s.1, s.2.1, s.2.2) from hts)]
    by_cases ht : ∀ y ∈ T, Hit h t y
    · rw [ite_eq_left ht]
      rcases hP t ht with h1 | h1 | h1 <;> rw [ite_eq_left h1] <;> split_ifs <;> linarith
    · rw [ite_eq_right ht]
      split_ifs <;> linarith

/-- A colour with two labels and a single colour. -/
theorem cT_two_mixed (hk : 6 ≤ k) (hΛ : Fintype.card Λ = k) (hs : Shape h p q) {y z : Y}
    (hyz : y ≠ z) (hy : p y ≠ q y) (hz : p z = q z) :
    cT k h {y, z} ≤ 6 * wb k + 6 * (((k : ℝ) - 2) * wa k) := by
  classical
  have hits : ∀ t : Λ × Λ × Λ, (∀ x ∈ ({y, z} : Finset Y), Hit h t x) →
      ((t.1 = q y ∧ h 0 (q y) y) ∨ (t.2.2 = p y ∧ h 2 (p y) y)) ∧
      ((t.1 = p z ∧ h 0 (p z) z) ∨ t.2.1 = p z ∨ (t.2.2 = p z ∧ h 2 (p z) z)) := by
    intro t ht
    have h1 := hs.hit_iff t y (ht y (by simp))
    have h2 := hs.hit_iff t z (ht z (by simp))
    rw [← hz] at h2
    constructor
    · rcases h1 with h1 | h1 | h1
      exacts [Or.inl h1, absurd (hs.lab1 _ _ h1.2).2 hy, Or.inr h1]
    · rcases h2 with h2 | h2 | h2
      exacts [Or.inl h2, Or.inr (Or.inl h2.1), Or.inr (Or.inr h2)]
  have hne : ∀ i a, h i a y → ¬ h i a z := fun i a h1 h2 => hyz (hs.inj i a y z h1 h2)
  have n0 := hne 0 (q y)
  have n2 := hne 2 (p y)
  have hw := wa_pos hk
  have hwb : 0 ≤ wb k := by
    have : (6 : ℝ) ≤ k := by exact_mod_cast hk
    unfold wb; have : (0 : ℝ) ≤ k - 2 := by linarith
    positivity
  have h6 : (6 : ℝ) ≤ k := by exact_mod_cast hk
  have hlN : ∀ u v : Λ, u ≠ v → ln k u v = 2 * wb k + ((k : ℝ) - 2) * wa k := fun u v h => by
    simp [ln, h]
  have hlE : ∀ u : Λ, ln k u u = wc k + ((k : ℝ) - 1) * wb k := fun u => by simp [ln]
  have hN0 : 0 ≤ 2 * wb k + ((k : ℝ) - 2) * wa k := by
    have : 0 ≤ ((k : ℝ) - 2) * wa k := mul_nonneg (by linarith) hw.le
    linarith
  have nb := num_two_b hk
  have nc := num_two_c hk
  by_cases e1 : p z = q y
  · rw [e1] at hits
    by_cases v : h 0 (q y) y
    · refine le_trans (cT_le_overlap (fun t => t.1 = q y ∧ t.2.1 = q y)
        (fun t => t.1 = q y ∧ t.2.2 = q y) (fun t => t.2.1 = q y ∧ t.2.2 = p y)
        (q y, q y, q y) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ fun t ht => ?_) ?_
      · obtain ⟨a, b⟩ := hits t ht
        have : t.2.2 = q y → t.2.2 = p y → False := fun a b => hy (b.symm.trans a)
        clear * - a b n0 v this
        tauto
      · have s1 := sum_l01 (k := k) (by omega) hΛ (q y) (q y)
        have s2 := sum_l02 (k := k) (by omega) hΛ (q y) (q y)
        have s3 := sum_l12 (k := k) (by omega) hΛ (q y) (p y)
        rw [hlE] at s1 s2
        rw [hlN _ _ (Ne.symm hy)] at s3
        have o : om k (q y, q y, q y) = wc k := by simp [om_eq (by omega : 3 ≤ k)]
        rw [o]
        refine le_trans (le_of_eq ?_) nb
        calc _ = (wc k + ((k : ℝ) - 1) * wb k) + (wc k + ((k : ℝ) - 1) * wb k)
              + (2 * wb k + ((k : ℝ) - 2) * wa k) - wc k := by
              rw [← s1, ← s3]
              nth_rewrite 2 [s1]
              rw [← s2]
              congr!
          _ = _ := by ring
    · refine le_trans (cT_le_two (fun t => t.1 = q y ∧ t.2.2 = p y)
        (fun t => t.2.1 = q y ∧ t.2.2 = p y) fun t ht => ?_) ?_
      · obtain ⟨a, b⟩ := hits t ht
        have : t.2.2 = q y → t.2.2 = p y → False := fun a b => hy (b.symm.trans a)
        clear * - a b v this
        tauto
      · have s1 := sum_l02 (k := k) (by omega) hΛ (q y) (p y)
        have s2 := sum_l12 (k := k) (by omega) hΛ (q y) (p y)
        rw [hlN _ _ (Ne.symm hy)] at s1 s2
        calc _ = (2 * wb k + ((k : ℝ) - 2) * wa k) + (2 * wb k + ((k : ℝ) - 2) * wa k) := by
              rw [← s1]
              nth_rewrite 2 [s1]
              rw [← s2]
              congr!
          _ ≤ _ := by linarith
  by_cases e2 : p z = p y
  · rw [e2] at hits
    by_cases v : h 2 (p y) y
    · refine le_trans (cT_le_overlap (fun t => t.1 = p y ∧ t.2.2 = p y)
        (fun t => t.2.1 = p y ∧ t.2.2 = p y) (fun t => t.1 = q y ∧ t.2.1 = p y)
        (p y, p y, p y) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ fun t ht => ?_) ?_
      · obtain ⟨a, b⟩ := hits t ht
        have : t.1 = q y → t.1 = p y → False := fun a b => hy (b.symm.trans a)
        clear * - a b n2 v this
        tauto
      · have s1 := sum_l02 (k := k) (by omega) hΛ (p y) (p y)
        have s2 := sum_l12 (k := k) (by omega) hΛ (p y) (p y)
        have s3 := sum_l01 (k := k) (by omega) hΛ (q y) (p y)
        rw [hlE] at s1 s2
        rw [hlN _ _ (Ne.symm hy)] at s3
        have o : om k (p y, p y, p y) = wc k := by simp [om_eq (by omega : 3 ≤ k)]
        rw [o]
        refine le_trans (le_of_eq ?_) nb
        calc _ = (wc k + ((k : ℝ) - 1) * wb k) + (wc k + ((k : ℝ) - 1) * wb k)
              + (2 * wb k + ((k : ℝ) - 2) * wa k) - wc k := by
              rw [← s1, ← s3]
              nth_rewrite 2 [s1]
              rw [← s2]
              congr!
          _ = _ := by ring
    · refine le_trans (cT_le_two (fun t => t.1 = q y ∧ t.2.1 = p y)
        (fun t => t.1 = q y ∧ t.2.2 = p y) fun t ht => ?_) ?_
      · obtain ⟨a, b⟩ := hits t ht
        have : t.1 = q y → t.1 = p y → False := fun a b => hy (b.symm.trans a)
        clear * - a b v this
        tauto
      · have s1 := sum_l01 (k := k) (by omega) hΛ (q y) (p y)
        have s2 := sum_l02 (k := k) (by omega) hΛ (q y) (p y)
        rw [hlN _ _ (Ne.symm hy)] at s1 s2
        calc _ = (2 * wb k + ((k : ℝ) - 2) * wa k) + (2 * wb k + ((k : ℝ) - 2) * wa k) := by
              rw [← s1]
              nth_rewrite 2 [s1]
              rw [← s2]
              congr!
          _ ≤ _ := by linarith
  · refine le_trans (cT_le_sum (univ : Finset (Fin 4)) (fun i t => match i with
      | 0 => t.1 = q y ∧ t.2.1 = p z
      | 1 => t.1 = q y ∧ t.2.2 = p z
      | 2 => t.1 = p z ∧ t.2.2 = p y
      | 3 => t.2.1 = p z ∧ t.2.2 = p y) fun t ht => ?_) ?_
    · obtain ⟨a, b⟩ := hits t ht
      rcases a with ⟨a, -⟩ | ⟨a, -⟩ <;> rcases b with ⟨b, -⟩ | b | ⟨b, -⟩
      · exact absurd (b.symm.trans a) e1
      · exact ⟨0, mem_univ _, a, b⟩
      · exact ⟨1, mem_univ _, a, b⟩
      · exact ⟨2, mem_univ _, b, a⟩
      · exact ⟨3, mem_univ _, b, a⟩
      · exact absurd (b.symm.trans a) e2
    · have s0 := sum_l01 (k := k) (by omega) hΛ (q y) (p z)
      have s1 := sum_l02 (k := k) (by omega) hΛ (q y) (p z)
      have s2 := sum_l02 (k := k) (by omega) hΛ (p z) (p y)
      have s3 := sum_l12 (k := k) (by omega) hΛ (p z) (p y)
      rw [hlN _ _ (Ne.symm e1)] at s0 s1
      rw [hlN _ _ e2] at s2 s3
      refine le_trans (le_of_eq ?_) nc
      rw [Fin.sum_univ_four]
      have e : 4 * (2 * wb k + ((k : ℝ) - 2) * wa k) = (2 * wb k + ((k : ℝ) - 2) * wa k) +
        (2 * wb k + ((k : ℝ) - 2) * wa k) + (2 * wb k + ((k : ℝ) - 2) * wa k) +
        (2 * wb k + ((k : ℝ) - 2) * wa k) := by ring
      rw [e]
      refine congrArg₂ _ (congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_) ?_
      · rw [← s0]; congr!
      · rw [← s1]; congr!
      · rw [← s2]; congr!
      · rw [← s3]; congr!

/-- Two colours with two labels each. -/
theorem cT_two_double (hk : 6 ≤ k) (hΛ : Fintype.card Λ = k) (hs : Shape h p q) {y z : Y}
    (hyz : y ≠ z) (hy : p y ≠ q y) (hz : p z ≠ q z) :
    cT k h {y, z} ≤ 6 * wb k + 6 * (((k : ℝ) - 2) * wa k) := by
  classical
  obtain ⟨d1, d2, d3, d4⟩ := hs.disj y z hy hz hyz
  have hits : ∀ t : Λ × Λ × Λ, (∀ x ∈ ({y, z} : Finset Y), Hit h t x) →
      (t.1 = q y ∧ t.2.2 = p z) ∨ (t.1 = q z ∧ t.2.2 = p y) := by
    intro t ht
    rcases hs.hit_iff t y (ht y (by simp)) with h1 | h1 | h1
    · rcases hs.hit_iff t z (ht z (by simp)) with h2 | h2 | h2
      · exact absurd (h1.1.symm.trans h2.1) d4
      · exact absurd (hs.lab1 _ _ h2.2).2 hz
      · exact Or.inl ⟨h1.1, h2.1⟩
    · exact absurd (hs.lab1 _ _ h1.2).2 hy
    · rcases hs.hit_iff t z (ht z (by simp)) with h2 | h2 | h2
      · exact Or.inr ⟨h2.1, h1.1⟩
      · exact absurd (hs.lab1 _ _ h2.2).2 hz
      · exact absurd (h1.1.symm.trans h2.1) d1
  have hlN : ∀ u v : Λ, u ≠ v → ln k u v = 2 * wb k + ((k : ℝ) - 2) * wa k := fun u v h => by
    simp [ln, h]
  have s1 := sum_l02 (k := k) (by omega) hΛ (q y) (p z)
  have s2 := sum_l02 (k := k) (by omega) hΛ (q z) (p y)
  rw [hlN _ _ d3] at s1
  rw [hlN _ _ (Ne.symm d2)] at s2
  have hN0 : 0 ≤ 2 * wb k + ((k : ℝ) - 2) * wa k := by
    rw [← s1]
    exact Finset.sum_nonneg fun t _ => by split_ifs; exacts [om_nonneg _ _, le_rfl]
  have nc := num_two_c hk
  refine (cT_le_two _ _ hits).trans ?_
  calc _ = (2 * wb k + ((k : ℝ) - 2) * wa k) + (2 * wb k + ((k : ℝ) - 2) * wa k) := by
        rw [← s1]
        nth_rewrite 2 [s1]
        rw [← s2]
        congr!
    _ ≤ _ := by linarith

theorem cT_two (hk : 6 ≤ k) (hΛ : Fintype.card Λ = k) (hY : Fintype.card Y = k)
    (hs : Shape h p q) {y z : Y} (hyz : y ≠ z) : cT k h {y, z} ≤ cT k (cst Y) {y, z} := by
  classical
  have hc := cst_two (k := k) (by omega) hY hyz
  by_cases hy : p y = q y <;> by_cases hz : p z = q z
  · by_cases hp : p y = p z
    · exact (cT_two_same hk hΛ hs hyz hy hz hp).trans ((num_two_a hk).trans hc)
    · refine cT_le_of_single hs (hY.trans hΛ.symm) ?_ ?_
      · intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · intro a ha b hb hab
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        exacts [rfl, absurd hab hp, absurd hab.symm hp, rfl]
  · rw [Finset.pair_comm] at hc ⊢
    exact (cT_two_mixed hk hΛ hs hyz.symm hz hy).trans hc
  · exact (cT_two_mixed hk hΛ hs hyz hy hz).trans hc
  · exact (cT_two_double hk hΛ hs hyz hy hz).trans hc

theorem cT_three (hk : 6 ≤ k) (hs : Shape h p q) {y z w : Y} (hyz : y ≠ z) (hyw : y ≠ w)
    (hzw : z ≠ w) : cT k h {y, z, w} ≤ cT k (cst Y) {y, z, w} := by
  classical
  refine le_trans ?_ (cst_three (k := k) (by omega) hyz hyw hzw)
  obtain ⟨φ, hφ, hv⟩ := vcheck_of_labels (q y) (p y) (q z) (p z) (q w) (p w)
    (fun a b => hs.disj y z a b hyz) (fun a b => hs.disj y w a b hyw)
    (fun a b => hs.disj z w a b hzw)
  have hom : ∀ a ∈ ({q y, p y, q z, p z, q w, p w} : Finset Λ),
      ∀ b ∈ ({q y, p y, q z, p z, q w, p w} : Finset Λ),
      ∀ c ∈ ({q y, p y, q z, p z, q w, p w} : Finset Λ),
      om k (a, b, c) ≤ wa k / 27 * (g3 (φ a) (φ b) (φ c) : ℕ) := by
    intro a ha b hb c hc
    have hw := wa_pos hk
    have e1 := hφ a ha b hb
    have e2 := hφ b hb c hc
    have e3 := hφ a ha c hc
    rw [om_eq (by omega)]
    simp only [g3, Bool.cond_eq_ite, beq_iff_eq, Bool.or_eq_true, e1, e2, e3]
    split_ifs
    · exact_mod_cast wc_le hk
    · exact_mod_cast wb_le hk
    · exact_mod_cast wb_le hk
    · push_cast; linarith
  -- the six triples
  let V : Fin 3 → Λ → Y → Bool := fun i a x => decide (h i a x)
  have hb : cT k h {y, z, w} ≤ ∑ i : Fin 6, ∑ t : Λ × Λ × Λ, if (match i with
      | 0 => t = (q y, p z, p w) ∧ (V 0 (q y) y && V 1 (p z) z && V 2 (p w) w) = true
      | 1 => t = (q y, p w, p z) ∧ (V 0 (q y) y && V 1 (p w) w && V 2 (p z) z) = true
      | 2 => t = (q z, p y, p w) ∧ (V 0 (q z) z && V 1 (p y) y && V 2 (p w) w) = true
      | 3 => t = (q z, p w, p y) ∧ (V 0 (q z) z && V 1 (p w) w && V 2 (p y) y) = true
      | 4 => t = (q w, p y, p z) ∧ (V 0 (q w) w && V 1 (p y) y && V 2 (p z) z) = true
      | 5 => t = (q w, p z, p y) ∧ (V 0 (q w) w && V 1 (p z) z && V 2 (p y) y) = true : Prop)
      then om k t else 0 := by
    refine (cT_le_sum (univ : Finset (Fin 6)) _ fun t ht => ?_)
    have h1 := hs.hit_iff t y (ht y (by simp))
    have h2 := hs.hit_iff t z (ht z (by simp))
    have h3 := hs.hit_iff t w (ht w (by simp))
    obtain ⟨a, b, c⟩ := t
    have key : ∀ {i a a' x x'}, x ≠ x' → h i a x → h i a' x' → ∀ {s : Λ}, s = a → s = a' →
        False := by
      intro i a a' x x' hne h1 h2 s e1 e2
      subst e1; subst e2; exact hne (hs.inj _ _ _ _ h1 h2)
    simp only [V, Bool.and_eq_true, decide_eq_true_eq]
    rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩ | ⟨a2, b2⟩
    · exact (key hyz b1 b2 a1 a2).elim
    · rcases h3 with ⟨a3, b3⟩ | ⟨a3, b3⟩ | ⟨a3, b3⟩
      · exact (key hyw b1 b3 a1 a3).elim
      · exact (key hzw b2 b3 a2 a3).elim
      · exact ⟨0, mem_univ _, by simp only at a1 a2 a3; rw [a1, a2, a3], ⟨b1, b2⟩, b3⟩
    · rcases h3 with ⟨a3, b3⟩ | ⟨a3, b3⟩ | ⟨a3, b3⟩
      · exact (key hyw b1 b3 a1 a3).elim
      · exact ⟨1, mem_univ _, by simp only at a1 a2 a3; rw [a1, a2, a3], ⟨b1, b3⟩, b2⟩
      · exact (key hzw b2 b3 a2 a3).elim
    · rcases h3 with ⟨a3, b3⟩ | ⟨a3, b3⟩ | ⟨a3, b3⟩
      · exact (key hzw b2 b3 a2 a3).elim
      · exact (key hyw b1 b3 a1 a3).elim
      · exact ⟨2, mem_univ _, by simp only at a1 a2 a3; rw [a1, a2, a3], ⟨b2, b1⟩, b3⟩
    · exact (key hyz b1 b2 a1 a2).elim
    · rcases h3 with ⟨a3, b3⟩ | ⟨a3, b3⟩ | ⟨a3, b3⟩
      · exact ⟨4, mem_univ _, by simp only at a1 a2 a3; rw [a1, a2, a3], ⟨b3, b1⟩, b2⟩
      · exact (key hyw b1 b3 a1 a3).elim
      · exact (key hzw b2 b3 a2 a3).elim
    · rcases h3 with ⟨a3, b3⟩ | ⟨a3, b3⟩ | ⟨a3, b3⟩
      · exact (key hzw b2 b3 a2 a3).elim
      · exact ⟨3, mem_univ _, by simp only at a1 a2 a3; rw [a1, a2, a3], ⟨b2, b3⟩, b1⟩
      · exact (key hyw b1 b3 a1 a3).elim
    · rcases h3 with ⟨a3, b3⟩ | ⟨a3, b3⟩ | ⟨a3, b3⟩
      · exact ⟨5, mem_univ _, by simp only at a1 a2 a3; rw [a1, a2, a3], ⟨b3, b2⟩, b1⟩
      · exact (key hzw b2 b3 a2 a3).elim
      · exact (key hyw b1 b3 a1 a3).elim
    · exact (key hyz b1 b2 a1 a2).elim
  refine hb.trans ?_
  have hone : ∀ a ∈ ({q y, p y, q z, p z, q w, p w} : Finset Λ),
      ∀ b ∈ ({q y, p y, q z, p z, q w, p w} : Finset Λ),
      ∀ c ∈ ({q y, p y, q z, p z, q w, p w} : Finset Λ), ∀ v1 v2 v3 : Bool,
      ∑ t : Λ × Λ × Λ, (if t = (a, b, c) ∧ (v1 && v2 && v3) = true then om k t else 0)
        ≤ wa k / 27 * (tm v1 v2 v3 (g3 (φ a) (φ b) (φ c)) : ℕ) := by
    intro a ha b hb c hc v1 v2 v3
    unfold tm
    cases hvv : (v1 && v2 && v3)
    · simp
    · simpa using hom a ha b hb c hc
  -- the finite check
  have hS : tm (V 0 (q y) y) (V 1 (p z) z) (V 2 (p w) w) (g3 (φ (q y)) (φ (p z)) (φ (p w))) +
      tm (V 0 (q y) y) (V 1 (p w) w) (V 2 (p z) z) (g3 (φ (q y)) (φ (p w)) (φ (p z))) +
      tm (V 0 (q z) z) (V 1 (p y) y) (V 2 (p w) w) (g3 (φ (q z)) (φ (p y)) (φ (p w))) +
      tm (V 0 (q z) z) (V 1 (p w) w) (V 2 (p y) y) (g3 (φ (q z)) (φ (p w)) (φ (p y))) +
      tm (V 0 (q w) w) (V 1 (p y) y) (V 2 (p z) z) (g3 (φ (q w)) (φ (p y)) (φ (p z))) +
      tm (V 0 (q w) w) (V 1 (p z) z) (V 2 (p y) y) (g3 (φ (q w)) (φ (p z)) (φ (p y))) ≤ 162 := by
    simp only [vcheck, allB3_iff, imp_iff] at hv
    have hpos : ∀ i (l : Y → Λ), (∀ x, l x = q x ∨ l x = p x) →
        posok (V i (l y) y) (V i (l z) z) (V i (l w) w) (φ (l y)) (φ (l z)) (φ (l w)) = true := by
      intro i l hl
      have hm : ∀ x ∈ ({y, z, w} : Finset Y), l x ∈ ({q y, p y, q z, p z, q w, p w} : Finset Λ) := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> rcases hl _ with e | e <;> rw [e] <;> simp
      have hh : ∀ x ∈ ({y, z, w} : Finset Y), ∀ x' ∈ ({y, z, w} : Finset Y), x ≠ x' →
          ¬ ((h i (l x) x ∧ h i (l x') x') ∧ φ (l x) = φ (l x')) := by
        rintro x hx x' hx' hne ⟨⟨h1, h2⟩, h3⟩
        rw [(hφ _ (hm x hx) _ (hm x' hx')).mp h3] at h1
        exact hne (hs.inj _ _ _ _ h1 h2)
      simp only [posok, V, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
        decide_eq_true_eq, beq_iff_eq]
      exact ⟨⟨hh y (by simp) z (by simp) hyz, hh y (by simp) w (by simp) hyw⟩,
        hh z (by simp) w (by simp) hzw⟩
    have h1 : ∀ x, V 1 (p x) x = true → (φ (p x) == φ (q x)) = true := by
      intro x hx
      rw [beq_iff_eq, (hs.lab1 _ _ (of_decide_eq_true hx)).2]
    refine Nat.le_of_ble_eq_true (hv _ _ _ (hpos 0 q fun _ => Or.inl rfl) _ _ _ ?_ _ _ _
      (hpos 2 p fun _ => Or.inr rfl))
    simp only [Bool.and_eq_true, imp_iff]
    exact ⟨⟨⟨hpos 1 p fun _ => Or.inr rfl, h1 y⟩, h1 z⟩, h1 w⟩
  have hSr := (Nat.cast_le (α := ℝ)).mpr hS
  push_cast at hSr
  have hw : 0 ≤ wa k / 27 := by have := wa_pos hk; positivity
  have hfin := mul_le_mul_of_nonneg_left hSr hw
  rw [Fin.sum_univ_six]
  have m1 : q y ∈ ({q y, p y, q z, p z, q w, p w} : Finset Λ) := by simp
  have m2 : p y ∈ ({q y, p y, q z, p z, q w, p w} : Finset Λ) := by simp
  have m3 : q z ∈ ({q y, p y, q z, p z, q w, p w} : Finset Λ) := by simp
  have m4 : p z ∈ ({q y, p y, q z, p z, q w, p w} : Finset Λ) := by simp
  have m5 : q w ∈ ({q y, p y, q z, p z, q w, p w} : Finset Λ) := by simp
  have m6 : p w ∈ ({q y, p y, q z, p z, q w, p w} : Finset Λ) := by simp
  have k0 := hone _ m1 _ m4 _ m6 (V 0 (q y) y) (V 1 (p z) z) (V 2 (p w) w)
  have k1 := hone _ m1 _ m6 _ m4 (V 0 (q y) y) (V 1 (p w) w) (V 2 (p z) z)
  have k2 := hone _ m3 _ m2 _ m6 (V 0 (q z) z) (V 1 (p y) y) (V 2 (p w) w)
  have k3 := hone _ m3 _ m6 _ m2 (V 0 (q z) z) (V 1 (p w) w) (V 2 (p y) y)
  have k4 := hone _ m5 _ m2 _ m4 (V 0 (q w) w) (V 1 (p y) y) (V 2 (p z) z)
  have k5 := hone _ m5 _ m4 _ m2 (V 0 (q w) w) (V 1 (p z) z) (V 2 (p y) y)
  have kk := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add k0 k1) k2) k3) k4) k5
  refine (le_of_eq ?_).trans (kk.trans ?_)
  · congr!
  · linarith

/-- **Coefficient domination.** -/
theorem cT_le (hk : 6 ≤ k) (hΛ : Fintype.card Λ = k) (hY : Fintype.card Y = k)
    (hs : Shape h p q) {T : Finset Y} (h1 : 1 ≤ T.card) (h3 : T.card ≤ 3) :
    cT k h T ≤ cT k (cst Y) T := by
  obtain h | h | h : T.card = 1 ∨ T.card = 2 ∨ T.card = 3 := by omega
  · obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp h
    exact cT_one hk hΛ hY hs y
  · obtain ⟨y, z, hyz, rfl⟩ := Finset.card_eq_two.mp h
    exact cT_two hk hΛ hY hs hyz
  · obtain ⟨y, z, w, hyz, hyw, hzw, rfl⟩ := Finset.card_eq_three.mp h
    exact cT_three hk hs hyz hyw hzw

end Dom

end Outerplanar.Wecc.ThreeRoot
