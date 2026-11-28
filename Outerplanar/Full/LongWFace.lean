/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.LongWSound

/-!
# Long faces with one W side: the small pairs on faces (milestone M8)

* `C9PairCov p q` — the finite statement for the pair `(p, q)`: for every W code and root matching,
  the bare check passes and a record serves;
* **`c9_small`** — a face whose sides are D1 or DX except one W side, with `p` sides before it and
  `q = m - p` after it, gives S(3) on its root edge if `C9PairCov p q` holds. The W side is read in
  the frame of its W-square (the enumerations of `WSq`), the other sides aligned outward from it
  (`path_w`); a dominant middle side gives the bare check, an S(3) middle side a record
  (`checkC_sound`).

Component C9 of `ai_research_notes/OUTERPLANAR_FULL_3ECC_2026-11-28.md` (agy, 2026-11-28
interactive session). Formal statements new to this project; formalized by Claude.
-/

namespace Outerplanar.Full

open Finset

/-- **The finite statement for a small pair.** -/
def C9PairCov (p q : ℕ) : Prop :=
  ∀ c ∈ wCodes, ∀ s0 : Fin 6, bareC p q c s0 = true ∧
    ∃ g : CRec, checkC g = true ∧ servesC g p q c s0 = true

/-- **Component C9, the small pairs.** -/
theorem c9_small {m : ℕ} {Lu Lv : Finset ℕ} {Li : Fin m → Finset ℕ} (hLu : Lu.card = 3)
    (hLv : Lv.card = 3) (hLi : ∀ j, (Li j).card = 3) {E : Fin (m + 1) → ℕ → ℕ → ℝ}
    (hE0 : ∀ j c d, 0 ≤ E j c d) {A : Fin (m + 1) → ℝ} (hA : ∀ j, 0 < A j) (p : Fin (m + 1))
    (hW : WSq (pathList Lu Lv Li p.castSucc) (pathList Lu Lv Li p.succ) (E p) (A p))
    (hK : ∀ j, j ≠ p →
      KDom (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j))
    (hcov : C9PairCov p.val (m - p.val)) :
    HexB Lu Lv (faceSum Li (fun _ _ => 1) E) (faceConst3 m * ∏ j, A j) 3 := by
  obtain ⟨c, L0, L1, α, γ0, γ1, β, E1, A1, hc, -, -, hα, hβ, hαm, hβm, -, hγ0, hγ1, hm0, hm1,
    hp, hA1, hE10, hmid, hF⟩ := hW
  set X : Fin 3 → Fin 3 → ℝ := fun s t => E1 (γ0 s) (γ1 t) with hXd
  have hX0 : ∀ s t, 0 ≤ X s t := fun s t => hE10 _ _
  have hmid' := WSq.middle hγ0 hγ1 hm0 hm1 hp hmid
  set Wt : Fin 3 → Fin 3 → ℝ := fun x y =>
    if c.E x y = true then 0 else wsum c X x y / (3 * A1) with hWt
  have hW0 : ∀ x y, 0 ≤ Wt x y := fun x y => by
    simp only [hWt]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (wsum_nonneg hX0 _ _) (by positivity)
  have hWp : ∀ x y, A p * Wt x y ≤ E p (α x) (β y) := fun x y => by
    simp only [hWt]
    split_ifs with h
    · rw [mul_zero]; exact hE0 _ _ _
    · have := hF x y (by simpa using h)
      calc A p * (wsum c X x y / (3 * A1)) = A p / (3 * A1) * wsum c X x y := by ring
        _ ≤ _ := this
  obtain ⟨α', β', hα', hβ', hα'm, hβ'm, hb⟩ := path_w m Lu Lv Li hLu hLv hLi E hE0 A
    (fun j => (hA j).le) p Wt hW0 α β hα hβ hαm hβm hWp hK
  set q := m - p.val with hq
  have hmq : p.val + q = m := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp p.isLt)
  set V : Cell → ℝ := fun z => X z.1 z.2 / A1 with hV
  have hV0 : ∀ z, 0 ≤ V z := fun z => div_nonneg (hX0 _ _) hA1.le
  refine hexB_of_idx hLu hLv hα' hβ' hα'm hβ'm fun σ hσ => ?_
  obtain ⟨s0, rfl⟩ := exists_perms6 σ hσ.1
  obtain ⟨hbare, g, hg, hsv⟩ := hcov c hc s0
  set Fk : Fin 6 → ℝ := fun k =>
    ∑ z : Cell, (t1 p.val q c (gp (perms6 s0) k).1 (gp (perms6 s0) k).2 z : ℝ) * V z with hFk
  have hFk0 : ∀ k, 0 ≤ Fk k := fun k => sum_nonneg fun z _ => mul_nonneg (Nat.cast_nonneg _) (hV0 z)
  have hfc : (fcOf (p.val + q) : ℝ) = faceConst3 m := by rw [fcOf_cast, hmq]
  have main : 3 * (3 * faceConst3 m) ^ 6 ≤ ∏ k, Fk k := by
    rcases hmid' with hX | hX
    · -- a dominant middle side: the bare check
      have hq1 : ∀ k, (q1 p.val q c (gp (perms6 s0) k).1 (gp (perms6 s0) k).2 : ℝ) ≤ Fk k := by
        intro k
        have hn : ∀ z : Cell, (nbd c.d1 z.1 z.2 : ℝ) ≤ V z := fun z => by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (nbd_le_one c.d1 z.1 z.2) with h | h
          · rw [h, Nat.cast_zero]; exact hV0 z
          · rw [h, Nat.cast_one, hV, le_div_iff₀ hA1, one_mul]
            exact hX z.1 z.2 (diagP_false h)
        have e : (q1 p.val q c (gp (perms6 s0) k).1 (gp (perms6 s0) k).2 : ℝ)
            = ∑ z : Cell, (t1 p.val q c (gp (perms6 s0) k).1 (gp (perms6 s0) k).2 z : ℝ) *
              (nbd c.d1 z.1 z.2 : ℝ) := by
          simp only [q1, Fintype.sum_prod_type, Fin.sum_univ_three]; push_cast; ring
        rw [e]
        exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hn z) (Nat.cast_nonneg _)
      have hb' := Nat.ble_eq.mp hbare
      have hb'' : (3 * (3 * fcOf (p.val + q)) ^ 6 : ℝ) ≤ q1prod p.val q c (perms6 s0) := by
        exact_mod_cast hb'
      rw [hfc] at hb''
      refine hb''.trans ?_
      have e : (q1prod p.val q c (perms6 s0) : ℝ)
          = ∏ k, (q1 p.val q c (gp (perms6 s0) k).1 (gp (perms6 s0) k).2 : ℝ) := by
        simp only [q1prod, Fin.prod_univ_six]; push_cast; ring
      rw [e]
      exact prod_le_prod₀ (fun k _ => Nat.cast_nonneg _) fun k _ => hq1 k
    · -- an S(3) middle side: a record
      obtain ⟨hgp, hgq, hgw, hgs, hRn, hmu⟩ := servesC_spec hsv
      have hld : ∀ f, g.mu f ≠ 0 → 3 ≤ ∏ k, V (gp (perms6 f) k) := by
        intro f hf
        have h3 := hX _ (compat_of_muCompat hmu f hf)
        have e : ∏ k, V (gp (perms6 f) k) = (∏ k, X (gp (perms6 f) k).1 (gp (perms6 f) k).2) / A1 ^ 6 := by
          simp only [hV]
          rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
        rw [e, le_div_iff₀ (by positivity)]
        exact h3
      have key := checkC_sound hg V hV0 3 (by norm_num) hld Fk (fun i => by
        rw [hgp, hgq, hgw, hgs])
      have hR : (1 : ℝ) ≤ (g.Rn : ℝ) / g.Rd := by
        have hRd : (0 : ℝ) < g.Rd := by
          have := checkC_Rd hg; exact_mod_cast this
        rw [le_div_iff₀ hRd, one_mul]; exact_mod_cast hRn
      have hkc : (kcC g : ℝ) = (3 * faceConst3 m) ^ 6 := by
        rw [← hfc]; simp only [kcC, hgp, hgq]; push_cast; ring
      rw [hkc] at key
      calc 3 * (3 * faceConst3 m) ^ 6 ≤ (g.Rn : ℝ) / g.Rd * 3 * (3 * faceConst3 m) ^ 6 := by
            have : (0 : ℝ) ≤ 3 * (3 * faceConst3 m) ^ 6 := by
              have := (faceConst3_pos m).le; positivity
            nlinarith
        _ ≤ _ := key
  have hP0 : 0 ≤ ∏ j, A j := prod_nonneg fun j _ => (hA j).le
  have hwp : ∀ k, (∏ j, A j) * (Fk k / 3) ≤
      faceSum Li (fun _ _ => 1) E (α' (gp (perms6 s0) k).1) (β' (gp (perms6 s0) k).2) := by
    intro k
    have := hb (gp (perms6 s0) k).1 (gp (perms6 s0) k).2
    rw [hWt, wpath_t1] at this
    exact this
  calc 3 * (faceConst3 m * ∏ j, A j) ^ 6
      = ((∏ j, A j) / 3) ^ 6 * (3 * (3 * faceConst3 m) ^ 6) := by ring
    _ ≤ ((∏ j, A j) / 3) ^ 6 * ∏ k, Fk k :=
        mul_le_mul_of_nonneg_left main (by positivity)
    _ = ∏ k, (∏ j, A j) * (Fk k / 3) := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_div_distrib,
          prod_const, card_univ, Fintype.card_fin]
        ring
    _ ≤ _ := prod_le_prod₀ (fun k _ => mul_nonneg hP0 (div_nonneg (hFk0 k) (by norm_num)))
        fun k _ => hwp k

end Outerplanar.Full
