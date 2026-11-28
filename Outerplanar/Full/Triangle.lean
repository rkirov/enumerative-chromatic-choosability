/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.Graph
import Outerplanar.PathSum

/-!
# The four-state automaton on triangles (component C1)

Component C1 of the full outerplanar 3-ECC proof (agy, 2026-11-28 interactive session;
`ai_research_notes/OUTERPLANAR_FULL_3ECC_2026-11-28.md`, refereed CORRECT in
`ai_research_notes/coord/tasks/R10-ref-logic/REPORT.md`):

* `tri_floor_dom` — **Lemma A1(1)**: two sides in `D1 ∪ DX` give D1 on the base. The note
  certifies this by 156 exact checks; here it follows from the floor `Floor` common to D1 and DX
  (every cell at least `2/3`, and at least `1` off the seventh cell), counting the colours of the
  middle list that differ from both ends;
* `hexB_tri` — the six-family bound multiplies over a triangle: for every root six-family there
  are child six-families whose product bounds it (`Matched.extend`; the six-family is
  Bradshaw–Masařík–Stacho, J. Graph Theory 101(4) (2022), Theorem 3.2);
* `tri_closed` — the triangle closure of the automaton, given the step `TriWeakStep` out of W
  next to a D1 or DX side (the note's C6-T1, a finite check on the concrete W).

Formal statements new to this project; formalized by Claude.
-/

namespace Outerplanar.Full

open Finset

variable {S T : Finset ℕ} {W : ℕ → ℕ → ℝ} {A : ℝ}
  {Wk : Finset ℕ → Finset ℕ → (ℕ → ℕ → ℝ) → ℝ → Prop}

/-- A triangle sums over the colour of its apex. -/
theorem faceSum_tri_eq (Li : Fin 1 → Finset ℕ) (E : Fin 2 → ℕ → ℕ → ℝ) (c d : ℕ) :
    faceSum Li (fun _ _ => 1) E c d = ∑ g ∈ Li 0, E 0 c g * E 1 g d := by
  rw [faceSum_succ]
  refine sum_congr rfl fun g _ => ?_
  congr 1
  simp [faceSum, pathCol, Fin.tail, Fin.snoc]

/-! ### Lemma A1(1) -/

/-- The floor common to D1 and DX: every cell at least `2/3`, and at least `1` off the seventh
cell. -/
def Floor (S T : Finset ℕ) (W : ℕ → ℕ → ℝ) (A : ℝ) : Prop :=
  ∀ c ∈ S, ∀ d ∈ T, c ≠ d → 2 / 3 * A ≤ W c d ∧ (c ∈ T ∨ d ∈ S → A ≤ W c d)

theorem Dominant.floor (h : Dominant S T W A) (hA : 0 ≤ A) : Floor S T W A :=
  fun c hc d hd hcd => ⟨by nlinarith [h c hc d hd hcd], fun _ => h c hc d hd hcd⟩

theorem dxMin_ge_one' {c d : ℕ} (h : c ∈ T ∨ d ∈ S) : 1 ≤ dxMin S T c d := by
  unfold dxMin
  split_ifs with h1 h2
  · norm_num
  · rcases h with h | h
    · exact absurd h h2.1
    · exact absurd h h2.2
  · exact le_rfl

theorem DomX.floor (h : DomX S T W A) (hA : 0 ≤ A) : Floor S T W A := by
  intro c hc d hd hcd
  have hW := h.2 c hc d hd hcd
  refine ⟨le_trans ?_ hW, fun h' => le_trans ?_ hW⟩
  · have := dxMin_ge (S := S) (T := T) (c := c) (d := d)
    nlinarith
  · have := dxMin_ge_one' (S := S) (T := T) h'
    nlinarith

/-- **Lemma A1(1)**: two sides with the floor of D1 and DX give D1 on the base of a triangle. -/
theorem tri_floor_dom {Lu Lv : Finset ℕ} {Li : Fin 1 → Finset ℕ} (hLi : (Li 0).card = 3)
    {E : Fin 2 → ℕ → ℕ → ℝ} (hE0 : ∀ j c d, 0 ≤ E j c d) {A0 A1 : ℝ} (hA0 : 0 ≤ A0)
    (hA1 : 0 ≤ A1) (h0 : Floor Lu (Li 0) (E 0) A0) (h1 : Floor (Li 0) Lv (E 1) A1) :
    Dominant Lu Lv (faceSum Li (fun _ _ => 1) E) (A0 * A1) := by
  intro c hc d hd hcd
  rw [faceSum_tri_eq]
  set L := Li 0 with hL
  have hs : ∀ g ∈ (L.erase c).erase d, (A0 * (if c ∈ L then 1 else 2 / 3)) *
      (A1 * (if d ∈ L then 1 else 2 / 3)) ≤ E 0 c g * E 1 g d := by
    intro g hg
    have hgd := (mem_erase.mp hg).1
    have hg' := (mem_erase.mp hg).2
    have hgc := (mem_erase.mp hg').1
    have hgL := (mem_erase.mp hg').2
    have k0 : A0 * (if c ∈ L then 1 else 2 / 3) ≤ E 0 c g := by
      obtain ⟨f1, f2⟩ := h0 c hc g hgL (Ne.symm hgc)
      split_ifs with hcL
      · rw [mul_one]; exact f2 (Or.inl hcL)
      · linarith
    have k1 : A1 * (if d ∈ L then 1 else 2 / 3) ≤ E 1 g d := by
      obtain ⟨f1, f2⟩ := h1 g hgL d hd hgd
      split_ifs with hdL
      · rw [mul_one]; exact f2 (Or.inr hdL)
      · linarith
    exact mul_le_mul k0 k1 (by split_ifs <;> positivity) (hE0 0 c g)
  have hsum : ∑ g ∈ (L.erase c).erase d, E 0 c g * E 1 g d ≤ ∑ g ∈ L, E 0 c g * E 1 g d :=
    sum_le_sum_of_subset_of_nonneg ((erase_subset _ _).trans (erase_subset _ _))
      fun g _ _ => mul_nonneg (hE0 _ _ _) (hE0 _ _ _)
  refine le_trans ?_ ((card_nsmul_le_sum _ _ _ hs).trans hsum)
  rw [nsmul_eq_mul]
  have hAA := mul_nonneg hA0 hA1
  by_cases hcL : c ∈ L <;> by_cases hdL : d ∈ L
  · have hdc : d ∈ L.erase c := mem_erase.mpr ⟨Ne.symm hcd, hdL⟩
    rw [card_erase_of_mem hdc, card_erase_of_mem hcL, hLi]
    simp only [hcL, hdL, ite_true]
    norm_num
  · rw [erase_eq_of_notMem (fun h => hdL (mem_erase.mp h).2), card_erase_of_mem hcL, hLi]
    simp only [hcL, hdL, ite_true, ite_false]
    norm_num
    nlinarith
  · have hdc : d ∈ L.erase c := mem_erase.mpr ⟨Ne.symm hcd, hdL⟩
    rw [card_erase_of_mem hdc, erase_eq_of_notMem hcL, hLi]
    simp only [hcL, hdL, ite_true, ite_false]
    norm_num
    nlinarith
  · rw [erase_eq_of_notMem (fun h => hdL (mem_erase.mp h).2), erase_eq_of_notMem hcL, hLi]
    simp only [hcL, hdL, ite_false]
    norm_num
    nlinarith

/-! ### The six-family bound over a triangle -/

/-- **A triangle multiplies the six-family bounds of its two sides.** -/
theorem hexB_tri {Lu Lv : Finset ℕ} {Li : Fin 1 → Finset ℕ} (hLi : (Li 0).card = 3)
    {E : Fin 2 → ℕ → ℕ → ℝ} (hE0 : ∀ j c d, 0 ≤ E j c d) {A0 A1 B0 B1 : ℝ}
    (hB1 : 0 ≤ B1) (h0 : HexB Lu (Li 0) (E 0) A0 B0)
    (h1 : HexB (Li 0) Lv (E 1) A1 B1) :
    HexB Lu Lv (faceSum Li (fun _ _ => 1) E) (A0 * A1) (B0 * B1) := by
  intro p q hm hpq
  obtain ⟨g, hgm, hgp, hgq, hm0, hm1⟩ := hm.extend hLi hpq
  have k0 := h0 p g hm0.symm fun i => (hgp i).symm
  have k1 := h1 g q hm1 hgq
  have hP0 : 0 ≤ ∏ i, E 0 (p i) (g i) := prod_nonneg fun _ _ => hE0 _ _ _
  calc B0 * B1 * (A0 * A1) ^ 6 = (B0 * A0 ^ 6) * (B1 * A1 ^ 6) := by ring
    _ ≤ (∏ i, E 0 (p i) (g i)) * ∏ i, E 1 (g i) (q i) :=
        mul_le_mul k0 k1 (by positivity) hP0
    _ = ∏ i, E 0 (p i) (g i) * E 1 (g i) (q i) := (Finset.prod_mul_distrib).symm
    _ ≤ _ := Finset.prod_le_prod₀ (fun i _ => mul_nonneg (hE0 _ _ _) (hE0 _ _ _))
        fun i _ => tri_term_le Li E hE0 _ _ (hgm i)

/-! ### The triangle closure -/

/-- **The step out of W on triangles** (the note's C6-T1): a side in W next to a side in D1 or
DX. A finite check on the concrete W; kept as a hypothesis here. -/
def TriWeakStep (Wk : Finset ℕ → Finset ℕ → (ℕ → ℕ → ℝ) → ℝ → Prop) : Prop :=
  ∀ (Lu Lv : Finset ℕ) (Li : Fin 1 → Finset ℕ), Lu.card = 3 → Lv.card = 3 → (Li 0).card = 3 →
    ∀ (E : Fin 2 → ℕ → ℕ → ℝ), (∀ j c d, 0 ≤ E j c d) → ∀ (A0 A1 : ℝ), 0 < A0 → 0 < A1 →
    (((Dominant Lu (Li 0) (E 0) A0 ∨ DomX Lu (Li 0) (E 0) A0) ∧ Wk (Li 0) Lv (E 1) A1) ∨
      (Wk Lu (Li 0) (E 0) A0 ∧ (Dominant (Li 0) Lv (E 1) A1 ∨ DomX (Li 0) Lv (E 1) A1))) →
    AutoCls Wk Lu Lv (faceSum Li (fun _ _ => 1) E) (A0 * A1)

/-- **The triangle closure of the automaton** (component C1), given the step out of W. -/
theorem tri_closed (hW : WeakSpec Wk) (hT1 : TriWeakStep Wk) :
    (autoSys hW).RuleSound ATag.auto 1 fun _ => ATag.auto := by
  intro Lu Lv Li hLu hLv hLi E hE0 A hA hE
  change ∀ j, AutoCls Wk _ _ (E j) (A j) at hE
  change AutoCls Wk Lu Lv (faceSum Li (fun _ _ => 1) E) (faceConst3 1 * ∏ j, A j)
  rw [faceConst3_one, one_mul, Fin.prod_univ_two]
  obtain ⟨l0, l1, l2, l3⟩ := pathList_tri Lu Lv Li
  have h0 : AutoCls Wk Lu (Li 0) (E 0) (A 0) := by have := hE 0; rwa [l0, l1] at this
  have h1 : AutoCls Wk (Li 0) Lv (E 1) (A 1) := by have := hE 1; rwa [l2, l3] at this
  have hL := hLi 0
  have hA0 := (hA 0).le
  have hA1 := (hA 1).le
  have x0 : HexB Lu (Li 0) (E 0) (A 0) 1 := Hex.hexB (h0.hex hW hLu hL hA0)
  have x1 : HexB (Li 0) Lv (E 1) (A 1) 1 := Hex.hexB (h1.hex hW hL hLv hA1)
  have s3 : ∀ {B0 B1 : ℝ}, 0 ≤ B1 → 3 ≤ B0 * B1 → HexB Lu (Li 0) (E 0) (A 0) B0 →
      HexB (Li 0) Lv (E 1) (A 1) B1 → AutoCls Wk Lu Lv (faceSum Li (fun _ _ => 1) E) (A 0 * A 1) :=
    fun hB1 hB k0 k1 => Or.inr (Or.inr (Or.inr
      ((hexB_tri hL hE0 hB1 k0 k1).anti (mul_nonneg hA0 hA1) hB)))
  rcases h0 with d0 | x0' | w0 | s0
  · rcases h1 with d1 | x1' | w1 | s1
    · exact Or.inl (tri_floor_dom hL hE0 hA0 hA1 (Dominant.floor d0 hA0) (Dominant.floor d1 hA1))
    · exact Or.inl (tri_floor_dom hL hE0 hA0 hA1 (Dominant.floor d0 hA0) (x1'.floor hA1))
    · exact hT1 Lu Lv Li hLu hLv hL E hE0 _ _ (hA 0) (hA 1) (Or.inl ⟨Or.inl d0, w1⟩)
    · exact s3 (by norm_num) (by norm_num) x0 s1
  · rcases h1 with d1 | x1' | w1 | s1
    · exact Or.inl (tri_floor_dom hL hE0 hA0 hA1 (x0'.floor hA0) (Dominant.floor d1 hA1))
    · exact Or.inl (tri_floor_dom hL hE0 hA0 hA1 (x0'.floor hA0) (x1'.floor hA1))
    · exact hT1 Lu Lv Li hLu hLv hL E hE0 _ _ (hA 0) (hA 1) (Or.inl ⟨Or.inr x0', w1⟩)
    · exact s3 (by norm_num) (by norm_num) x0 s1
  · rcases h1 with d1 | x1' | w1 | s1
    · exact hT1 Lu Lv Li hLu hLv hL E hE0 _ _ (hA 0) (hA 1) (Or.inr ⟨w0, Or.inl d1⟩)
    · exact hT1 Lu Lv Li hLu hLv hL E hE0 _ _ (hA 0) (hA 1) (Or.inr ⟨w0, Or.inr x1'⟩)
    · exact s3 (by norm_num) (by norm_num) (hW.hex _ _ _ _ hA0 w0) (hW.hex _ _ _ _ hA1 w1)
    · exact s3 (by norm_num) (by norm_num) x0 s1
  · exact s3 (by norm_num) (by norm_num) s0 x1

end Outerplanar.Full
