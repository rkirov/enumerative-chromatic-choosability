/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.LongPath
import Outerplanar.Full.WVert
import Outerplanar.Full.Vertex

/-!
# Long faces with one W side: the analytic tail (milestone M8)

Component C9 of `ai_research_notes/OUTERPLANAR_FULL_3ECC_2026-11-28.md`, the analytic part: a face
whose sides are all D1 or DX except one side `p`, with `p` sides before it and `q = m - p` after it.
If `p ≥ 4` and `(p, q) ≠ (4, 0)`, then `K^p ≥ kmin p · J`, the capacity of `K^q` is `2^{3q}`, and the
column marginal of the W side has product at least `20/9` (`WSq.colVert20`); hence

  `∏_{M₀} N_out ≥ (2 · kmin p · 2^q / d)⁶ · (20/9)² ≥ (40/43)⁶ · (20/9)² > 3`

on every root six-family (`d = faceConst3 m`). Symmetrically if `q ≥ 4`, `(q, p) ≠ (4, 0)`, with the
row marginal.

* `pathList_card3` — every list of the face has three colours;
* `tail_finish` — the arithmetic of the last step;
* **`c9_tail`** — the tail: the root edge is in S(3).

The automaton proof and component C9 are agy's (2026-11-28 interactive session); the tail bound was
re-derived exactly by the referee (`coord/tasks/R10-ref-logic/REPORT.md`, §5 C9). Formal statements
new to this project; formalized by Claude.
-/

namespace Outerplanar.Full

open Finset

theorem pathList_card3 {m : ℕ} {Lu Lv : Finset ℕ} {Li : Fin m → Finset ℕ} (hLu : Lu.card = 3)
    (hLv : Lv.card = 3) (hLi : ∀ j, (Li j).card = 3) (i : Fin (m + 2)) :
    (pathList Lu Lv Li i).card = 3 := by
  refine Fin.cases hLu (fun i => ?_) i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simpa [pathList] using hLv
  · simpa [pathList] using hLi i

/-- The last step of the tail. -/
theorem tail_finish {K Y C d : ℝ} (hY : 0 ≤ Y) (hd : 0 ≤ d) (hC : 160 / 9 ≤ C)
    (h : 40 * d ≤ 43 * (2 * K * Y)) : 3 * d ^ 6 ≤ K ^ 6 * (Y ^ 3 * C) ^ 2 := by
  have h1 : (40 / 43 * d) ^ 6 ≤ (2 * K * Y) ^ 6 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 6
  have h2 : (Y ^ 3 * (160 / 9)) ^ 2 ≤ (Y ^ 3 * C) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hC (by positivity)) 2
  calc 3 * d ^ 6 ≤ (40 / 43) ^ 6 * (20 / 9) ^ 2 * d ^ 6 :=
        mul_le_mul_of_nonneg_right tail_const (by positivity)
    _ = (40 / 43 * d) ^ 6 * (20 / 9) ^ 2 := by ring
    _ ≤ (2 * K * Y) ^ 6 * (20 / 9) ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = K ^ 6 * (Y ^ 3 * (160 / 9)) ^ 2 := by ring
    _ ≤ K ^ 6 * (Y ^ 3 * C) ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **Component C9, the analytic tail.** -/
theorem c9_tail {m : ℕ} {Lu Lv : Finset ℕ} {Li : Fin m → Finset ℕ} (hLu : Lu.card = 3)
    (hLv : Lv.card = 3) (hLi : ∀ j, (Li j).card = 3) {E : Fin (m + 1) → ℕ → ℕ → ℝ}
    (hE0 : ∀ j c d, 0 ≤ E j c d) {A : Fin (m + 1) → ℝ} (hA : ∀ j, 0 < A j) (p : Fin (m + 1))
    (hrow : 20 / 9 ≤ ∏ c ∈ pathList Lu Lv Li p.castSucc,
      rowM (pathList Lu Lv Li p.succ) (E p) (A p) c)
    (hcol : 20 / 9 ≤ ∏ d ∈ pathList Lu Lv Li p.succ,
      rowM (pathList Lu Lv Li p.castSucc) (fun d c => E p c d) (A p) d)
    (hK : ∀ j, j ≠ p →
      KDom (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j))
    (htail : (4 ≤ p.val ∧ ¬ (p.val = 4 ∧ m - p.val = 0)) ∨
      (4 ≤ m - p.val ∧ ¬ (m - p.val = 4 ∧ p.val = 0))) :
    HexB Lu Lv (faceSum Li (fun _ _ => 1) E) (faceConst3 m * ∏ j, A j) 3 := by
  set S := pathList Lu Lv Li p.castSucc with hSd
  set T := pathList Lu Lv Li p.succ with hTd
  have hS : S.card = 3 := pathList_card3 hLu hLv hLi _
  have hT : T.card = 3 := pathList_card3 hLu hLv hLi _
  obtain ⟨ζ, hζ, hζm⟩ := exists_enum hS
  obtain ⟨ζ', hζ', hζm'⟩ := exists_enum hT
  have hAp := hA p
  set Wt : Fin 3 → Fin 3 → ℝ := fun x y => E p (ζ x) (ζ' y) / A p with hWt
  have hW0 : ∀ x y, 0 ≤ Wt x y := fun x y => div_nonneg (hE0 _ _ _) hAp.le
  obtain ⟨α, β, hα, hβ, hαm, hβm, hb⟩ := path_w m Lu Lv Li hLu hLv hLi E hE0 A (fun j => (hA j).le)
    p Wt hW0 ζ ζ' hζ hζ' hζm hζm' (fun x y => by rw [hWt]; field_simp; exact le_rfl) hK
  -- the marginals of the W side in the enumerations `ζ`, `ζ'`
  have hcolS : ∀ y, 2 * rowM S (fun d c => E p c d) (A p) (ζ' y) ≤ ∑ x, Wt x y := by
    intro y
    rw [rowM_enum hS hζ hζm, show ∀ z : ℝ, 2 * (z / (2 * A p)) = z / A p from fun z => by
      field_simp, hWt, ← sum_div]
    refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) hAp.le
    split_ifs
    · exact hE0 _ _ _
    · exact le_rfl
  have hrowS : ∀ x, 2 * rowM T (E p) (A p) (ζ x) ≤ ∑ y, Wt x y := by
    intro x
    rw [rowM_enum hT hζ' hζm', show ∀ z : ℝ, 2 * (z / (2 * A p)) = z / A p from fun z => by
      field_simp, hWt, ← sum_div]
    refine div_le_div_of_nonneg_right (sum_le_sum fun y _ => ?_) hAp.le
    split_ifs
    · exact hE0 _ _ _
    · exact le_rfl
  have hC : 160 / 9 ≤ ∏ y, ∑ x, Wt x y := by
    have e : ∏ y, 2 * rowM S (fun d c => E p c d) (A p) (ζ' y)
        = 8 * ∏ d ∈ T, rowM S (fun d c => E p c d) (A p) d := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← image_enum hT hζ' hζm',
        prod_image fun x _ y _ e => hζ' e]
      norm_num
    calc (160 / 9 : ℝ) = 8 * (20 / 9) := by norm_num
      _ ≤ 8 * ∏ d ∈ T, rowM S (fun d c => E p c d) (A p) d :=
          mul_le_mul_of_nonneg_left hcol (by norm_num)
      _ = _ := e.symm
      _ ≤ _ := prod_le_prod₀ (fun y _ => mul_nonneg zero_le_two
          (rowM_nonneg hAp.le (fun c d => hE0 p d c) _)) fun y _ => hcolS y
  have hR : 160 / 9 ≤ ∏ x, ∑ y, Wt x y := by
    have e : ∏ x, 2 * rowM T (E p) (A p) (ζ x) = 8 * ∏ c ∈ S, rowM T (E p) (A p) c := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← image_enum hS hζ hζm,
        prod_image fun x _ y _ e => hζ e]
      norm_num
    calc (160 / 9 : ℝ) = 8 * (20 / 9) := by norm_num
      _ ≤ 8 * ∏ c ∈ S, rowM T (E p) (A p) c := mul_le_mul_of_nonneg_left hrow (by norm_num)
      _ = _ := e.symm
      _ ≤ _ := prod_le_prod₀ (fun x _ => mul_nonneg zero_le_two
          (rowM_nonneg hAp.le (fun c d => hE0 p c d) _)) fun x _ => hrowS x
  have hd0 : 0 ≤ faceConst3 m := (faceConst3_pos m).le
  have hmq : p.val + (m - p.val) = m := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp p.isLt)
  refine hexB_of_idx hLu hLv hα hβ hαm hβm fun σ hσ => ?_
  have main : 3 * faceConst3 m ^ 6 ≤ ∏ k, wpath p.val (m - p.val) Wt (gp σ k).1 (gp σ k).2 := by
    rcases htail with ⟨h4, h40⟩ | ⟨h4, h40⟩
    · refine le_trans ?_ (tail_col p.val (m - p.val) hW0 hσ.1)
      rw [pow_mul']
      have := tail_arith h4 h40
      rw [hmq] at this
      exact tail_finish (by positivity) hd0 hC this
    · refine le_trans ?_ (tail_row p.val (m - p.val) hW0 σ)
      rw [pow_mul']
      have := tail_arith h4 h40
      rw [add_comm, hmq] at this
      exact tail_finish (by positivity) hd0 hR this
  have hP0 : 0 ≤ ∏ j, A j := prod_nonneg fun j _ => (hA j).le
  calc 3 * (faceConst3 m * ∏ j, A j) ^ 6
      = (∏ j, A j) ^ 6 * (3 * faceConst3 m ^ 6) := by ring
    _ ≤ (∏ j, A j) ^ 6 * ∏ k, wpath p.val (m - p.val) Wt (gp σ k).1 (gp σ k).2 :=
        mul_le_mul_of_nonneg_left main (pow_nonneg hP0 6)
    _ = ∏ k, (∏ j, A j) * wpath p.val (m - p.val) Wt (gp σ k).1 (gp σ k).2 := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    _ ≤ _ := prod_le_prod₀ (fun k _ => mul_nonneg hP0 (wpath_nonneg hW0 _ _))
        fun k _ => hb _ _

end Outerplanar.Full
