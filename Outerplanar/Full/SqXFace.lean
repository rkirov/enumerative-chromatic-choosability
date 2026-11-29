/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.SqXFrame
import Outerplanar.Full.Triangle

/-!
# Composite records on faces (milestone M7)

The faces of the steps out of W (agy, 2026-11-28 interactive session;
`ai_research_notes/OUTERPLANAR_FULL_3ECC_2026-11-28.md`, component C6) in a *frame*: enumerations of
the lists around the face, each side read as a table in their indices.

* **`tri_frame`** — a triangle in a frame `ζ₀, ζ₁, ζ₂` (read as a square whose third side is the
  identity): if both sides are unloaded, a verdict on the exact output gives D1, DX or S(3); else
  serving records for every root matching compatible with the root pattern give S(3);
* **`sq_frame`** — the same for a square in a frame `ζ₀, …, ζ₃`;
* `sideOK_mm`, `sideOK_ld`, `sideOK_wsq` — what the states give: a D1 or DX side in an aligned frame,
  a side in S(B) in an aligned frame, and a W side in the frame of its own W-square.

The six-families are Bradshaw–Masařík–Stacho (J. Graph Theory 2022, Theorem 3.2). Formal
statements new to this project; formalized by Claude.
-/

namespace Outerplanar.Full

open Finset

variable {Wk : Finset ℕ → Finset ℕ → (ℕ → ℕ → ℝ) → ℝ → Prop}

/-- The identity table. -/
noncomputable def idT : Fin 3 → Fin 3 → ℝ := fun x y => if x = y then 1 else 0

theorem sideOK_id : SideOK sID idT 1 (fun _ => 1) 1 := by
  refine ⟨fun x y => by unfold idT; split_ifs <;> norm_num, fun _ => zero_le_one, ?_⟩
  simp only [sID, show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 1 by decide,
    show (4 : Fin 5) ≠ 2 by decide, show (4 : Fin 5) ≠ 3 by decide, if_false, one_mul]
  intro x y; exact le_rfl

theorem ldk_sID : ldk sID = false := by decide

theorem sclX_sID : sclX sID = 1 := by decide

/-- The product of the loaded bounds. -/
noncomputable def ldB (ks : Fin 3 → XSide) (B : Fin 3 → ℝ) : ℝ :=
  ∏ j, if ldk (ks j) = true then B j else 1

/-- **A triangle in a frame.** -/
theorem tri_frame {Lu Lv : Finset ℕ} {Li : Fin 1 → Finset ℕ} (hLu : Lu.card = 3)
    (hLv : Lv.card = 3) (hLi : (Li 0).card = 3) {E : Fin 2 → ℕ → ℕ → ℝ}
    (hE0 : ∀ j c d, 0 ≤ E j c d) {A0 A1 : ℝ} (hA0 : 0 < A0) (hA1 : 0 < A1)
    {ζ0 ζ1 ζ2 : Fin 3 → ℕ} (h0 : Function.Injective ζ0) (h1 : Function.Injective ζ1)
    (h2 : Function.Injective ζ2) (m0 : ∀ a, ζ0 a ∈ Lu) (m1 : ∀ a, ζ1 a ∈ Li 0)
    (m2 : ∀ a, ζ2 a ∈ Lv) (k0 k1 : XSide) (V0 V1 : Cell → ℝ) (B0 B1 : ℝ) (hB0 : 0 ≤ B0)
    (hB1 : 0 ≤ B1) (hok0 : SideOK k0 (fun x y => E 0 (ζ0 x) (ζ1 y)) A0 V0 B0)
    (hok1 : SideOK k1 (fun x y => E 1 (ζ1 x) (ζ2 y)) A1 V1 B1)
    (hbare : ldk k0 = false → ldk k1 = false →
      verdictX (eqPat ζ0 ζ2) (xTab k0 k1 sID) (kX 1 k0 k1 sID) = true)
    (hrec : (ldk k0 = true ∨ ldk k1 = true) → ∃ Rn Rd : ℕ, 0 < Rd ∧
      3 ≤ (Rn : ℝ) / Rd * ldB ![k0, k1, sID] ![B0, B1, 1] ∧
      ∀ s0 : Fin 6, compatB (perms6 s0) (eqPat ζ0 ζ2) = true →
        ∃ g : XRec, checkX g = true ∧ servesX g ![k0, k1, sID] 1 s0 Rn Rd = true) :
    AutoCls Wk Lu Lv (faceSum Li (fun _ _ => 1) E) (A0 * A1) := by
  set G : Fin 3 → Fin 3 → Fin 3 → ℝ :=
    ![fun x y => E 0 (ζ0 x) (ζ1 y), fun x y => E 1 (ζ1 x) (ζ2 y), idT] with hG
  set A : Fin 3 → ℝ := ![A0, A1, 1] with hA
  have hAp : ∀ j, 0 < A j := fun j => by fin_cases j <;> simp [hA, hA0, hA1]
  have hok : ∀ j, SideOK (![k0, k1, sID] j) (G j) (A j) (![V0, V1, fun _ => 1] j)
      (![B0, B1, 1] j) := fun j => by
    fin_cases j
    exacts [hok0, hok1, sideOK_id]
  have hface : ∀ a b, sqH G a b = faceSum Li (fun _ _ => 1) E (ζ0 a) (ζ2 b) := fun a b => by
    rw [faceSum_tri_eq, sum_enum hLi h1 m1]
    unfold sqH
    refine sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single b]
    · simp [hG, idT]
    · intro u _ hu; simp [hG, idT, hu]
    · simp
  have hprod : ∏ j, A j = A0 * A1 := by simp [hA, Fin.prod_univ_three]
  by_cases hl : ldk k0 = true ∨ ldk k1 = true
  · obtain ⟨Rn, Rd, hRd, h3, hs⟩ := hrec hl
    right; right; right
    refine hexB_of_idx hLu hLv h0 h2 m0 m2 fun σ hσ => ?_
    obtain ⟨s0, rfl⟩ := exists_perms6 σ hσ.1
    obtain ⟨g, hg, hsv⟩ := hs s0 (compatB_of_compat hσ)
    have key := xrec_face hg hsv hRd G A hAp _ ![B0, B1, 1]
      (fun j => by fin_cases j <;> simp [hB0, hB1]) hok
    simp only [hface, hprod, Nat.cast_one, one_mul] at key
    refine le_trans ?_ key
    have hP : 0 ≤ (A0 * A1) ^ 6 := by positivity
    unfold ldB at h3
    nlinarith
  · push_neg at hl
    have hl0 : ldk k0 = false := by simpa using hl.1
    have hl1 : ldk k1 = false := by simpa using hl.2
    have hv := hbare hl0 hl1
    have hks : ∀ j, ldk (![k0, k1, sID] j) = false := fun j => by
      fin_cases j
      exacts [hl0, hl1, ldk_sID]
    have hq := xQ_face hks G A hAp _ _ hok
    refine autoCls_of_verdictX hLu hLv h0 h2 m0 m2 (mul_pos hA0 hA1)
      (Nat.mul_pos Nat.one_pos (Nat.mul_pos (Nat.mul_pos (by exact_mod_cast sclX_pos k0)
        (by exact_mod_cast sclX_pos k1)) (by exact_mod_cast sclX_pos sID))) (fun a b => ?_) hv
    have := hq a b
    rw [hface, hprod] at this
    simp only [kX, Nat.cast_mul, Nat.cast_one, one_mul, xTab]
    simpa using this

/-- **A square in a frame.** -/
theorem sq_frame {Lu Lv : Finset ℕ} {Li : Fin 2 → Finset ℕ} (hLu : Lu.card = 3)
    (hLv : Lv.card = 3) (hLi : ∀ j, (Li j).card = 3) {E : Fin 3 → ℕ → ℕ → ℝ}
    (hE0 : ∀ j c d, 0 ≤ E j c d) {A : Fin 3 → ℝ} (hA : ∀ j, 0 < A j)
    {ζ0 ζ1 ζ2 ζ3 : Fin 3 → ℕ} (h0 : Function.Injective ζ0) (h1 : Function.Injective ζ1)
    (h2 : Function.Injective ζ2) (h3 : Function.Injective ζ3) (m0 : ∀ a, ζ0 a ∈ Lu)
    (m1 : ∀ a, ζ1 a ∈ Li 0) (m2 : ∀ a, ζ2 a ∈ Li 1) (m3 : ∀ a, ζ3 a ∈ Lv)
    (ks : Fin 3 → XSide) (V : Fin 3 → Cell → ℝ) (B : Fin 3 → ℝ) (hB : ∀ j, 0 ≤ B j)
    (hok : ∀ j, SideOK (ks j) (tbl3 E ζ0 ζ1 ζ2 ζ3 j) (A j) (V j) (B j))
    (hbare : (∀ j, ldk (ks j) = false) →
      verdictX (eqPat ζ0 ζ3) (xTab (ks 0) (ks 1) (ks 2)) (kX 3 (ks 0) (ks 1) (ks 2)) = true)
    (hrec : (∃ j, ldk (ks j) = true) → ∃ Rn Rd : ℕ, 0 < Rd ∧ 3 ≤ (Rn : ℝ) / Rd * ldB ks B ∧
      ∀ s0 : Fin 6, compatB (perms6 s0) (eqPat ζ0 ζ3) = true →
        ∃ g : XRec, checkX g = true ∧ servesX g ks 3 s0 Rn Rd = true) :
    AutoCls Wk Lu Lv (faceSum Li (fun _ _ => 1) E) (faceConst3 2 * ∏ j, A j) := by
  have hface : ∀ a b, sqH (tbl3 E ζ0 ζ1 ζ2 ζ3) a b = faceSum Li (fun _ _ => 1) E (ζ0 a) (ζ3 b) :=
    fun a b => (faceSum_tbl3 hLi h1 h2 m1 m2 E a b).symm
  have h3c : faceConst3 2 = 3 := by norm_num [faceConst3]
  rw [h3c]
  have hP0 : 0 < ∏ j, A j := prod_pos fun j _ => hA j
  by_cases hl : ∃ j, ldk (ks j) = true
  · obtain ⟨Rn, Rd, hRd, hR3, hs⟩ := hrec hl
    right; right; right
    refine hexB_of_idx hLu hLv h0 h3 m0 m3 fun σ hσ => ?_
    obtain ⟨s0, rfl⟩ := exists_perms6 σ hσ.1
    obtain ⟨g, hg, hsv⟩ := hs s0 (compatB_of_compat hσ)
    have key := xrec_face hg hsv hRd _ A hA V B hB hok
    simp only [hface, Nat.cast_ofNat] at key
    refine le_trans ?_ key
    have hP : 0 ≤ (3 * ∏ j, A j) ^ 6 := by positivity
    unfold ldB at hR3
    nlinarith
  · push_neg at hl
    have hks : ∀ j, ldk (ks j) = false := fun j => by simpa using hl j
    have hv := hbare hks
    have hq := xQ_face hks _ A hA V B hok
    refine autoCls_of_verdictX hLu hLv h0 h3 m0 m3 (by positivity)
      (Nat.mul_pos (by norm_num) (Nat.mul_pos (Nat.mul_pos (by exact_mod_cast sclX_pos (ks 0))
        (by exact_mod_cast sclX_pos (ks 1))) (by exact_mod_cast sclX_pos (ks 2)))) (fun a b => ?_) hv
    have := hq a b
    rw [hface] at this
    simp only [kX, Nat.cast_mul, Nat.cast_ofNat, xTab]
    calc 3 * (∏ j, A j) / (3 * ((sclX (ks 0) : ℝ) * sclX (ks 1) * sclX (ks 2))) *
          (xQ (ks 0) (ks 1) (ks 2) a b : ℝ)
        = (∏ j, A j) / ((sclX (ks 0) : ℝ) * sclX (ks 1) * sclX (ks 2)) *
          (xQ (ks 0) (ks 1) (ks 2) a b : ℝ) := by
          rw [mul_div_mul_left _ _ (by norm_num : (3 : ℝ) ≠ 0)]
      _ ≤ _ := this

/-! ### What the states give -/

/-- The mode of a tag. -/
def tmode (t : Bool) : Fin 3 := if t = true then 1 else 0

theorem decide_tmode (t : Bool) : decide (tmode t = 1) = t := by cases t <;> decide

/-- **A D1 or DX side in an aligned frame.** -/
theorem sideOK_mm {S T : Finset ℕ} {F : ℕ → ℕ → ℝ} {A : ℝ} (hS : S.card = 3) (hT : T.card = 3)
    {ζ ζ' : Fin 3 → ℕ} (hζ : Function.Injective ζ) (hζ' : Function.Injective ζ')
    (hm : ∀ a, ζ a ∈ S) (hm' : ∀ b, ζ' b ∈ T) (hal : ∀ s a, ζ' s = ζ a → a = s) (hA : 0 < A)
    (hF0 : ∀ x y, 0 ≤ F x y) (h : Dominant S T F A ∨ DomX S T F A) :
    ∃ t ∈ tags (codeOf ζ ζ'), (t = false → Dominant S T F A) ∧
      SideOK (sMM (tmode t) (codeOf ζ ζ')) (fun x y => F (ζ x) (ζ' y)) A (fun _ => 1) 1 := by
  obtain ⟨t, ht, hD, hb⟩ := edge_tag hS hT hζ hζ' hm hm' hal hA.le hF0 h
  refine ⟨t, ht, hD, fun x y => hF0 _ _, fun _ => zero_le_one, ?_⟩
  simp only [sMM, if_true]
  intro x y
  cases t <;> exact hb x y

/-- **A side in S(B) in an aligned frame.** -/
theorem sideOK_ld {S T : Finset ℕ} {F : ℕ → ℕ → ℝ} {A B : ℝ} {ζ ζ' : Fin 3 → ℕ}
    (hζ : Function.Injective ζ) (hζ' : Function.Injective ζ') (hm : ∀ a, ζ a ∈ S)
    (hm' : ∀ b, ζ' b ∈ T) (hal : ∀ s a, ζ' s = ζ a → a = s) (hA : 0 < A)
    (hF0 : ∀ x y, 0 ≤ F x y) (h : HexB S T F A B) :
    SideOK (sLD (codeOf ζ ζ')) (fun x y => F (ζ x) (ζ' y)) A (fun c => F (ζ c.1) (ζ' c.2) / A) B := by
  refine ⟨fun x y => hF0 _ _, fun c => div_nonneg (hF0 _ _) hA.le, ?_⟩
  simp only [sLD, show (1 : Fin 5) ≠ 0 by decide, if_false, if_true]
  refine ⟨fun _ => trivial, fun σ hσ => ?_⟩
  have hX := h.idx hζ hζ' hm hm'
  rw [eqPat_aligned hal] at hX
  have k := hX σ hσ
  rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, le_div_iff₀ (by positivity)]
  exact k

/-- **A W side in the frame of its W-square**: its enumerations `α, β` have the root pattern of
the W code, and the side is a bare W side (dominant middle) or an expanded one (S(3) middle). -/
theorem WSq.frame {S T : Finset ℕ} {F : ℕ → ℕ → ℝ} {A : ℝ} (h : WSq S T F A) (hA : 0 < A)
    (hF0 : ∀ x y, 0 ≤ F x y) :
    ∃ c ∈ wCodes, ∃ α β : Fin 3 → ℕ, Function.Injective α ∧ Function.Injective β ∧
      (∀ a, α a ∈ S) ∧ (∀ b, β b ∈ T) ∧ eqPat α β = c.E ∧
      (SideOK (sWB c) (fun x y => F (α x) (β y)) A (fun _ => 1) 1 ∨
        ∃ V, SideOK (sWX c) (fun x y => F (α x) (β y)) A V 3) := by
  obtain ⟨c, L0, L1, α, γ0, γ1, β, E1, A1, hc, hS, hT, hα, hβ, hαm, hβm, hE, hγ0, hγ1, hm0, hm1,
    hp, hA1, hE10, hmid, hF⟩ := h
  refine ⟨c, hc, α, β, hα, hβ, hαm, hβm, hE, ?_⟩
  set X : Fin 3 → Fin 3 → ℝ := fun s t => E1 (γ0 s) (γ1 t) with hX
  have hX0 : ∀ s t, 0 ≤ X s t := fun s t => hE10 _ _
  have hk : 0 ≤ A / (3 * A1) := by positivity
  rcases WSq.middle hγ0 hγ1 hm0 hm1 hp hmid with hd | hx
  · left
    refine ⟨fun x y => hF0 _ _, fun _ => zero_le_one, ?_⟩
    simp only [sWB, show (3 : Fin 5) ≠ 0 by decide, show (3 : Fin 5) ≠ 1 by decide,
      show (3 : Fin 5) ≠ 2 by decide, if_false, if_true]
    intro x y hxy
    have e1 := hF x y hxy
    have e2 := wsum_ge_dom hA1.le hX0 hd x y
    calc A / 3 * (wcnt c x y : ℝ) = A / (3 * A1) * (A1 * wcnt c x y) := by field_simp
      _ ≤ A / (3 * A1) * wsum c X x y := mul_le_mul_of_nonneg_left e2 hk
      _ ≤ _ := e1
  · right
    refine ⟨fun st => X st.1 st.2 / A1, fun x y => hF0 _ _,
      fun st => div_nonneg (hX0 _ _) hA1.le, ?_⟩
    simp only [sWX, show (2 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 1 by decide, if_false,
      if_true]
    refine ⟨fun x y hxy => ?_, fun σ hσ => ?_⟩
    · refine le_trans (le_of_eq ?_) (hF x y hxy)
      unfold wsum
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun t _ => ?_
      field_simp
    · have k := hx σ hσ
      rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, le_div_iff₀ (by positivity)]
      exact k

end Outerplanar.Full
