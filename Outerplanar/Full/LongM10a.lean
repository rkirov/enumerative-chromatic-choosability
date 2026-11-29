/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.LongClosed
import Outerplanar.HexEven

/-!
# Loaded long faces through the hexagon closures (milestone M10a)

Component C8.3 of the automaton proof for a long face (`m ≥ 3` interior vertices) with two or more
loaded sides, and with one S(3) side on an odd face. The long-face blueprint
(`ai_research_notes/OUTERPLANAR_LONG_FACES_LEAN_BLUEPRINT_2026-11-28.md`, L10.1–L10.5, round R14;
refereed correct in round R15) observes that the holonomy machinery of the note is not needed:
rescale every side from `S(B)` with constant `A` to the hexagon bound with constant `A · B^{1/6}`,
apply the closures `hexOddClosed` (odd faces) and `hexEvenSix` (even faces, factor `56/59`), and read
the result back as `S(∏ B)`. The margins `(200/81)² ≥ 3`, `(56/59)⁶ (200/81)² ≥ 3` and `3` are exact.

* `HexB.hex_root` — `S(B)` at `A` is the hexagon bound at `A · B^{1/6}`;
* `hexB_oddFace`, `hexB_evenFace` — the closures for `S(B_j)` sides;
* **`longLoaded2`** — `LongLoaded2Hyp`; **`longOddOneS`** — `LongOddOneSHyp`;
  **`longM10a`** — `LongM10aHyp`.

The automaton proof is agy's (2026-11-28 interactive session); the six-families are
Bradshaw–Masařík–Stacho (J. Graph Theory 2022, Theorem 3.2). The rescaling argument is new in the
R14 blueprint; formalized by Claude.
-/

namespace Outerplanar.Full

open Finset

/-- **L10.1.** The state `S(B)` with constant `A` gives the hexagon bound with constant
`A · B^{1/6}`. -/
theorem HexB.hex_root {S T : Finset ℕ} {W : ℕ → ℕ → ℝ} {A B : ℝ} (h : HexB S T W A B)
    (hB : 0 ≤ B) : Hex S T W (A * B ^ (((6 : ℕ) : ℝ)⁻¹)) := by
  intro p q hm hpq
  rw [mul_pow, Real.rpow_inv_natCast_pow hB (by norm_num)]
  linarith [h p q hm hpq]

private theorem prod_root_pow {n : ℕ} (B : Fin n → ℝ) (hB : ∀ j, 0 < B j) :
    (∏ j, B j ^ (((6 : ℕ) : ℝ)⁻¹)) ^ 6 = ∏ j, B j := by
  rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl fun j _ => Real.rpow_inv_natCast_pow (hB j).le (by norm_num)

/-- **L10.2, odd faces.** -/
theorem hexB_oddFace (m : ℕ) (hodd : Odd m) (h3 : 3 ≤ m) (Lu Lv : Finset ℕ)
    (Li : Fin m → Finset ℕ) (hLu : Lu.card = 3) (hLv : Lv.card = 3) (hLi : ∀ j, (Li j).card = 3)
    (E : Fin (m + 1) → ℕ → ℕ → ℝ) (hE0 : ∀ j c d, 0 ≤ E j c d) (A : Fin (m + 1) → ℝ)
    (hA : ∀ j, 0 < A j) (B : Fin (m + 1) → ℝ) (hB : ∀ j, 0 < B j)
    (hE : ∀ j, HexB (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j) (B j)) :
    HexB Lu Lv (faceSum Li (fun _ _ => 1) E) (faceConst3 m * ∏ j, A j) (∏ j, B j) := by
  have h := hexOddClosed m hodd h3 Lu Lv Li hLu hLv hLi E hE0
    (fun j => A j * B j ^ (((6 : ℕ) : ℝ)⁻¹))
    (fun j => mul_pos (hA j) (Real.rpow_pos_of_pos (hB j) _)) fun j => (hE j).hex_root (hB j).le
  intro p q hm hpq
  refine le_trans (le_of_eq ?_) (h p q hm hpq)
  have hr := prod_root_pow B hB
  rw [Finset.prod_mul_distrib]
  generalize ∏ j, B j ^ (((6 : ℕ) : ℝ)⁻¹) = R at hr ⊢
  rw [← hr]
  ring

/-- **L10.2, even faces** (the factor `56/59` of `hexEvenSix`). -/
theorem hexB_evenFace (m : ℕ) (hev : Even m) (h4 : 4 ≤ m) (Lu Lv : Finset ℕ)
    (Li : Fin m → Finset ℕ) (hLv : Lv.card = 3) (hLi : ∀ j, (Li j).card = 3)
    (E : Fin (m + 1) → ℕ → ℕ → ℝ) (hE0 : ∀ j c d, 0 ≤ E j c d) (A : Fin (m + 1) → ℝ)
    (hA : ∀ j, 0 < A j) (B : Fin (m + 1) → ℝ) (hB : ∀ j, 0 < B j)
    (hE : ∀ j, HexB (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j) (B j)) :
    HexB Lu Lv (faceSum Li (fun _ _ => 1) E) (faceConst3 m * ∏ j, A j)
      ((56 / 59) ^ 6 * ∏ j, B j) := by
  have h := hexEvenSix m hev h4 Lu Lv Li hLv hLi E hE0
    (fun j => A j * B j ^ (((6 : ℕ) : ℝ)⁻¹))
    (fun j => mul_pos (hA j) (Real.rpow_pos_of_pos (hB j) _)) fun j => (hE j).hex_root (hB j).le
  intro p q hm hpq
  refine le_trans (le_of_eq ?_) (h p q hm hpq)
  have hr := prod_root_pow B hB
  rw [Finset.prod_mul_distrib]
  generalize ∏ j, B j ^ (((6 : ℕ) : ℝ)⁻¹) = R at hr ⊢
  rw [← hr]
  ring

private theorem face_A_nonneg (m : ℕ) (A : Fin (m + 1) → ℝ) (hA : ∀ j, 0 < A j) :
    0 ≤ faceConst3 m * ∏ j, A j :=
  (mul_pos (faceConst3_pos m) (Finset.prod_pos fun j _ => hA j)).le

/-- **L10.4 `longLoaded2`**: a long face with two loaded sides (each in W or S(3)), every side in
the union class, lands in S(3). -/
theorem longLoaded2 : LongLoaded2Hyp := by
  intro m hm Lu Lv Li hLu hLv hLi E hE0 A hA hE j₁ j₂ hne h₁ h₂
  set c : ℝ := 200 / 81 with hc
  set B : Fin (m + 1) → ℝ := fun j => (if j = j₁ then c else 1) * (if j = j₂ then c else 1)
    with hBdef
  have hBpos : ∀ j, 0 < B j := fun j => by
    simp only [hBdef]; split_ifs <;> norm_num [hc]
  have hprod : ∏ j, B j = c ^ 2 := by
    simp only [hBdef, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hload : ∀ j, (WSq (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j) ∨
      HexB (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j) 3) →
      HexB (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j) c := by
    intro j h
    rcases h with h | h
    · exact wSq_spec.hex _ _ _ _ (hA j).le h
    · exact h.anti (hA j).le (by norm_num [hc])
  have hside : ∀ j,
      HexB (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j) (B j) := by
    intro j
    by_cases e1 : j = j₁
    · subst e1
      have : B j = c := by simp [hBdef, hne]
      rw [this]; exact hload _ h₁
    · by_cases e2 : j = j₂
      · subst e2
        have : B j = c := by simp [hBdef, e1]
        rw [this]; exact hload _ h₂
      · have : B j = 1 := by simp [hBdef, e1, e2]
        rw [this]
        exact Hex.hexB ((hE j).hex wSq_spec (pathList_card3 hLu hLv hLi _)
          (pathList_card3 hLu hLv hLi _) (hA j).le)
  rcases Nat.even_or_odd m with hev | hodd
  · have h4 : 4 ≤ m := by obtain ⟨r, hr⟩ := hev; omega
    refine (hexB_evenFace m hev h4 Lu Lv Li hLv hLi E hE0 A hA B hBpos hside).anti
      (face_A_nonneg m A hA) ?_
    rw [hprod, hc]; norm_num
  · refine (hexB_oddFace m hodd hm Lu Lv Li hLu hLv hLi E hE0 A hA B hBpos hside).anti
      (face_A_nonneg m A hA) ?_
    rw [hprod, hc]; norm_num

/-- **L10.5 `longOddOneS`**: an odd long face with one S(3) side, every side in the union class,
lands in S(3). -/
theorem longOddOneS : LongOddOneSHyp := by
  intro m hodd hm Lu Lv Li hLu hLv hLi E hE0 A hA hE k hk
  set B : Fin (m + 1) → ℝ := fun j => if j = k then 3 else 1 with hBdef
  have hBpos : ∀ j, 0 < B j := fun j => by
    simp only [hBdef]; split_ifs <;> norm_num
  have hprod : ∏ j, B j = 3 := by
    simp [hBdef, Finset.prod_ite_eq']
  have hside : ∀ j,
      HexB (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j) (B j) := by
    intro j
    by_cases e : j = k
    · subst e
      have : B j = 3 := by simp [hBdef]
      rw [this]; exact hk
    · have : B j = 1 := by simp [hBdef, e]
      rw [this]
      exact Hex.hexB ((hE j).hex wSq_spec (pathList_card3 hLu hLv hLi _)
        (pathList_card3 hLu hLv hLi _) (hA j).le)
  have := hexB_oddFace m hodd hm Lu Lv Li hLu hLv hLi E hE0 A hA B hBpos hside
  rwa [hprod] at this

/-- **Milestone M10a.** -/
theorem longM10a : LongM10aHyp := ⟨longLoaded2, longOddOneS⟩

end Outerplanar.Full
