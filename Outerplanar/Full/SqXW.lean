/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.SqXIdx

/-!
# Squares with a W side: the two frames (milestone M7)

For the steps out of W on squares (agy, 2026-11-28 interactive session;
`ai_research_notes/OUTERPLANAR_FULL_3ECC_2026-11-28.md`, components C6-T2/T3). A square with a side
`p` in W is read in two frames:

* the **W frame** (`exists_frame`): the lists of side `p` enumerated as in the W-square of the side
  (`WSq.frame`), the other lists aligned outward; side `p` is then a 2-face composite;
* the **aligned frame** `ζ ∘ ρ` behind side `p`, `ρ = rhoW c` (`eqPat_rho`): all sides aligned, side
  `p` a loaded side with the six-family bound of W.

**`sqW_frames`**: if the composite records cover the W frame, or the square records cover the
aligned frame (whichever a finite check finds), the square closes. `WSq.frame2` adds the bound
`51/20` for a W side with an S(3) middle (W_1L), from records on the W-squares themselves
(`h1Slice`).

The automaton proof is agy's; formal statements new to this project; formalized by Claude.
-/

namespace Outerplanar.Full

open Finset

variable {Wk : Finset ℕ → Finset ℕ → (ℕ → ℕ → ℝ) → ℝ → Prop}

/-! ### The lists and frames of a square -/

/-- The four lists of a square. -/
def sqL (Lu Lv : Finset ℕ) (Li : Fin 2 → Finset ℕ) : Fin 4 → Finset ℕ := ![Lu, Li 0, Li 1, Lv]

theorem pathList_sqL (Lu Lv : Finset ℕ) (Li : Fin 2 → Finset ℕ) (k : Fin 4) :
    pathList Lu Lv Li k = sqL Lu Lv Li k := by
  obtain ⟨l0, l1, l2, l3, l4, l5⟩ := pathList_two Lu Lv Li
  fin_cases k
  exacts [l0, l1, l3, l5]

theorem zeta4_eq (ζ : Fin 4 → Fin 3 → ℕ) : zeta4 (ζ 0) (ζ 1) (ζ 2) (ζ 3) = ζ := by
  funext k; fin_cases k <;> rfl

theorem tbl3_frame (E : Fin 3 → ℕ → ℕ → ℝ) (ζ : Fin 4 → Fin 3 → ℕ) (j : Fin 3) :
    tbl3 E (ζ 0) (ζ 1) (ζ 2) (ζ 3) j = fun x y => E j (ζ j.castSucc x) (ζ j.succ y) := by
  funext x y; rw [tbl3_eq, zeta4_eq]

/-- **The W frame**: the lists of side `p` enumerated by `α`, `β`, the other lists aligned. -/
theorem exists_frame (p : Fin 3) {L : Fin 4 → Finset ℕ} (hL : ∀ k, (L k).card = 3)
    {α β : Fin 3 → ℕ} (hα : Function.Injective α) (hβ : Function.Injective β)
    (hαm : ∀ a, α a ∈ L p.castSucc) (hβm : ∀ b, β b ∈ L p.succ) :
    ∃ ζ : Fin 4 → Fin 3 → ℕ, (∀ k, Function.Injective (ζ k)) ∧ (∀ k a, ζ k a ∈ L k) ∧
      ζ p.castSucc = α ∧ ζ p.succ = β ∧
      ∀ j : Fin 3, j ≠ p → ∀ s a, ζ j.succ s = ζ j.castSucc a → a = s := by
  fin_cases p
  · obtain ⟨γ2, h2, m2, a2⟩ := exists_aligned (hL 2) hβ
    obtain ⟨γ3, h3, m3, a3⟩ := exists_aligned (hL 3) h2
    refine ⟨![α, β, γ2, γ3], fun k => ?_, fun k a => ?_, rfl, rfl, fun j hj => ?_⟩
    · fin_cases k <;> simpa
    · fin_cases k
      exacts [hαm a, hβm a, m2 a, m3 a]
    · fin_cases j
      · exact absurd rfl hj
      · exact a2
      · exact a3
  · obtain ⟨γ0, h0, m0, a0⟩ := exists_aligned (hL 0) hα
    obtain ⟨γ3, h3, m3, a3⟩ := exists_aligned (hL 3) hβ
    refine ⟨![γ0, α, β, γ3], fun k => ?_, fun k a => ?_, rfl, rfl, fun j hj => ?_⟩
    · fin_cases k <;> simpa
    · fin_cases k
      exacts [m0 a, hαm a, hβm a, m3 a]
    · fin_cases j
      · exact fun s a e => (a0 a s e.symm).symm
      · exact absurd rfl hj
      · exact a3
  · obtain ⟨γ1, h1, m1, a1⟩ := exists_aligned (hL 1) hα
    obtain ⟨γ0, h0, m0, a0⟩ := exists_aligned (hL 0) h1
    refine ⟨![γ0, γ1, α, β], fun k => ?_, fun k a => ?_, rfl, rfl, fun j hj => ?_⟩
    · fin_cases k <;> simpa
    · fin_cases k
      exacts [m0 a, m1 a, hαm a, hβm a]
    · fin_cases j
      · exact fun s a e => (a0 a s e.symm).symm
      · exact fun s a e => (a1 a s e.symm).symm
      · exact absurd rfl hj

/-! ### Unloaded sides with a fixed tag -/

theorem sideOK_dom {S T : Finset ℕ} {F : ℕ → ℕ → ℝ} {A : ℝ} {ζ ζ' : Fin 3 → ℕ}
    (hm : ∀ a, ζ a ∈ S) (hm' : ∀ b, ζ' b ∈ T) (hal : ∀ s a, ζ' s = ζ a → a = s)
    (hF0 : ∀ x y, 0 ≤ F x y) (h : Dominant S T F A) :
    SideOK (sMM 0 (codeOf ζ ζ')) (fun x y => F (ζ x) (ζ' y)) A (fun _ => 1) 1 := by
  have hp := eqPat_aligned hal
  refine ⟨fun x y => hF0 _ _, fun _ => zero_le_one, ?_⟩
  simp only [sMM, if_true]
  intro s u
  show A * (m12 false (codeOf ζ ζ') s u : ℝ) / 12 ≤ F (ζ s) (ζ' u)
  rw [m12_false]
  split_ifs with h1
  · simpa using hF0 _ _
  · have hne : eqPat ζ ζ' s u = false := by rw [hp]; exact diagP_false_of h1
    have := Dominant.idx h hm hm' s u hne
    norm_num
    exact this

theorem sideOK_dx {S T : Finset ℕ} {F : ℕ → ℕ → ℝ} {A : ℝ} (hS : S.card = 3) (hT : T.card = 3)
    {ζ ζ' : Fin 3 → ℕ} (hζ : Function.Injective ζ) (hζ' : Function.Injective ζ')
    (hm : ∀ a, ζ a ∈ S) (hm' : ∀ b, ζ' b ∈ T) (hal : ∀ s a, ζ' s = ζ a → a = s) (hA : 0 < A)
    (hF0 : ∀ x y, 0 ≤ F x y) (h : DomX S T F A) :
    true ∈ tags (codeOf ζ ζ') ∧
      SideOK (sMM 1 (codeOf ζ ζ')) (fun x y => F (ζ x) (ζ' y)) A (fun _ => 1) 1 := by
  have hp := eqPat_aligned hal
  set d := codeOf ζ ζ'
  have hX := DomX.idx h hS hT hζ hζ' hm hm'
  rw [hp] at hX
  have h2 : nTrue d = 2 := by
    have := hX.1
    simp only [rowHit_diagP] at this
    rwa [card_filter_eq_nTrue] at this
  refine ⟨by simp [tags, h2], fun x y => hF0 _ _, fun _ => zero_le_one, ?_⟩
  simp only [sMM, if_true]
  intro s u
  show A * (m12 true d s u : ℝ) / 12 ≤ F (ζ s) (ζ' u)
  by_cases h1 : s = u ∧ d s = true
  · have : m12 true d s u = 0 := by unfold m12; rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
    rw [this]; simpa using hF0 _ _
  · have k1 := m12_true_le d h1
    have k2 := hX.2 s u (diagP_false_of h1)
    calc A * (m12 true d s u : ℝ) / 12 ≤ A * (12 * dxIdx (diagP d) s u) / 12 := by
          have := hA.le; gcongr
      _ = A * dxIdx (diagP d) s u := by ring
      _ ≤ _ := k2

theorem codeOf_of_eqPat {ζ ζ' : Fin 3 → ℕ} {d : Fin 3 → Bool} (h : eqPat ζ ζ' = diagP d) :
    codeOf ζ ζ' = d := by
  funext a
  have := congrFun (congrFun h a) a
  simpa [eqPat, codeOf, diagP] using this

/-! ### The bound of W_1L -/

/-- **The records of the bound `51/20` of W_1L**: for every W code and every root matching of its
pattern, a record at ratio `17/20` on the W-square with an S(3) middle. -/
def h1Slice (recs : List XRec) : Bool :=
  wCodes.all fun c => allFin6 fun s0 => !compatB (perms6 s0) c.E ||
    recs.any fun g => servesX g ![sMM 0 c.d0, sLD c.d1, sMM 0 c.d2] 3 s0 17 20

theorem sqH_wsum (c : SqCode) (X : Fin 3 → Fin 3 → ℝ) (a b : Fin 3) :
    sqH ![fun x y => (nbd c.d0 x y : ℝ), X, fun x y => (nbd c.d2 x y : ℝ)] a b = wsum c X a b := by
  simp [sqH, wsum]

theorem sideOK_nbd (d : Fin 3 → Bool) :
    SideOK (sMM 0 d) (fun x y => (nbd d x y : ℝ)) 1 (fun _ => 1) 1 := by
  refine ⟨fun x y => Nat.cast_nonneg _, fun _ => zero_le_one, ?_⟩
  simp only [sMM, if_true]
  intro x y
  show 1 * (m12 false d x y : ℝ) / 12 ≤ nbd d x y
  unfold m12 nbd
  split_ifs <;> simp_all

/-- **A W side in the frame of its W-square, with the bound of W_1L.** -/
theorem WSq.frame2 (hcov : ∃ recs : List XRec, (recs.all checkX && h1Slice recs) = true)
    {S T : Finset ℕ} {F : ℕ → ℕ → ℝ} {A : ℝ} (h : WSq S T F A) (hA : 0 < A)
    (hF0 : ∀ x y, 0 ≤ F x y) :
    ∃ c ∈ wCodes, ∃ α β : Fin 3 → ℕ, Function.Injective α ∧ Function.Injective β ∧
      (∀ a, α a ∈ S) ∧ (∀ b, β b ∈ T) ∧ eqPat α β = c.E ∧
      (SideOK (sWB c) (fun x y => F (α x) (β y)) A (fun _ => 1) 1 ∨
        (∃ V, SideOK (sWX c) (fun x y => F (α x) (β y)) A V 3) ∧ HexB S T F A (51 / 20)) := by
  obtain ⟨recs, hrecs⟩ := hcov
  simp only [Bool.and_eq_true, List.all_eq_true] at hrecs
  obtain ⟨hchk, hsl⟩ := hrecs
  have h' := h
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
    refine ⟨⟨fun st => X st.1 st.2 / A1, fun x y => hF0 _ _,
      fun st => div_nonneg (hX0 _ _) hA1.le, ?_⟩, ?_⟩
    · simp only [sWX, show (2 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 1 by decide, if_false,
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
    · refine hexB_of_idx hS hT hα hβ hαm hβm fun σ hσ => ?_
      rw [hE] at hσ
      obtain ⟨s0, rfl⟩ := exists_perms6 σ hσ.1
      have hs := List.all_eq_true.mp hsl c hc
      have := allFin6_spec hs s0
      rw [compatB_of_compat hσ, Bool.not_true, Bool.false_or] at this
      obtain ⟨g, hg, hsv⟩ := List.any_eq_true.mp this
      have hok : ∀ j, SideOK (![sMM 0 c.d0, sLD c.d1, sMM 0 c.d2] j)
          (![fun x y => (nbd c.d0 x y : ℝ), X, fun x y => (nbd c.d2 x y : ℝ)] j) (![1, A1, 1] j)
          (![fun _ => 1, fun st => X st.1 st.2 / A1, fun _ => 1] j) (![1, 3, 1] j) := by
        intro j
        fin_cases j
        · exact sideOK_nbd c.d0
        · show SideOK (sLD c.d1) X A1 (fun st => X st.1 st.2 / A1) 3
          refine ⟨hX0, fun st => div_nonneg (hX0 _ _) hA1.le, ?_⟩
          simp only [sLD, show (1 : Fin 5) ≠ 0 by decide, if_false, if_true]
          refine ⟨fun _ => trivial, fun τ hτ => ?_⟩
          have k := hx τ hτ
          rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin,
            le_div_iff₀ (by positivity)]
          exact k
        · exact sideOK_nbd c.d2
      have key := xrec_face (hchk g hg) hsv (by norm_num) _ ![1, A1, 1]
        (fun j => by fin_cases j <;> simp [hA1]) _ ![1, 3, 1]
        (fun j => by fin_cases j <;> norm_num) hok
      simp only [sqH_wsum] at key
      have hl : ldB ![sMM 0 c.d0, sLD c.d1, sMM 0 c.d2] ![1, 3, 1] = 3 := by
        simp [ldB, Fin.prod_univ_three, ldk, sMM, sLD]
      unfold ldB at hl
      rw [hl] at key
      simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_mul, mul_one] at key
      have hcell : ∀ k, A / (3 * A1) * wsum c X (gp (perms6 s0) k).1 (gp (perms6 s0) k).2
          ≤ F (α (gp (perms6 s0) k).1) (β (gp (perms6 s0) k).2) := fun k =>
        hF _ _ (compat_cell hσ k)
      have hw0 : ∀ k, 0 ≤ A / (3 * A1) * wsum c X (gp (perms6 s0) k).1 (gp (perms6 s0) k).2 :=
        fun k => mul_nonneg hk (wsum_nonneg hX0 _ _)
      calc 51 / 20 * A ^ 6 = (A / (3 * A1)) ^ 6 * ((17 : ℝ) / 20 * 3 * (3 * A1) ^ 6) := by
            field_simp; ring
        _ ≤ (A / (3 * A1)) ^ 6 * ∏ k, wsum c X (gp (perms6 s0) k).1 (gp (perms6 s0) k).2 := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hk 6)
            convert key using 2 <;> push_cast <;> ring
        _ = ∏ k, A / (3 * A1) * wsum c X (gp (perms6 s0) k).1 (gp (perms6 s0) k).2 := by
            rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
        _ ≤ _ := prod_le_prod₀ (fun k _ => hw0 k) fun k _ => hcell k

/-! ### The two frames -/

/-- The kind of a side other than the W side: loaded (S(B)) or unloaded with tag `tg j`. -/
def kO (isLd tg : Fin 3 → Bool) (j : Fin 3) (d : Fin 3 → Bool) : XSide :=
  if isLd j = true then sLD d else sMM (tmode (tg j)) d

/-- The sides of a frame: `kW` at `p`, the others by `kO` from their codes. -/
def ksW (p : Fin 3) (kW : XSide) (isLd tg : Fin 3 → Bool) (ζ : Fin 4 → Fin 3 → ℕ) :
    Fin 3 → XSide := fun j => if j = p then kW else kO isLd tg j (codeOf (ζ j.castSucc) (ζ j.succ))

/-- The bounds of a frame. -/
noncomputable def BsW (p : Fin 3) (BW : ℝ) (isLd : Fin 3 → Bool) (Bo : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun j => if j = p then BW else if isLd j = true then Bo j else 1

/-- The aligned frame behind side `p`. -/
def zetaL (p : Fin 3) (ρ : Fin 3 → Fin 3) (ζ : Fin 4 → Fin 3 → ℕ) : Fin 4 → Fin 3 → ℕ :=
  fun k => if k.val ≤ p.val then ζ k else ζ k ∘ ρ

/-- **Records cover a frame**, on every root matching of its root pattern. -/
def RecOK (ks : Fin 3 → XSide) (B : Fin 3 → ℝ) (E : BMat) : Prop :=
  ∃ Rn Rd : ℕ, 0 < Rd ∧ 3 ≤ (Rn : ℝ) / Rd * ldB ks B ∧
    ∀ s0 : Fin 6, compatB (perms6 s0) E = true →
      ∃ g : XRec, checkX g = true ∧ servesX g ks 3 s0 Rn Rd = true

theorem sideOther {S T : Finset ℕ} (hS : S.card = 3) (hT : T.card = 3) {F : ℕ → ℕ → ℝ} {A Bj : ℝ}
    (hA : 0 < A) (hF0 : ∀ x y, 0 ≤ F x y) {ζ ζ' : Fin 3 → ℕ} (hζ : Function.Injective ζ)
    (hζ' : Function.Injective ζ') (hm : ∀ a, ζ a ∈ S) (hm' : ∀ b, ζ' b ∈ T)
    (hal : ∀ s a, ζ' s = ζ a → a = s) (isLd tg : Fin 3 → Bool) (j : Fin 3)
    (hst : (isLd j = true → HexB S T F A Bj) ∧ (isLd j = false → tg j = false → Dominant S T F A) ∧
      (isLd j = false → tg j = true → DomX S T F A)) :
    ∃ V, SideOK (kO isLd tg j (codeOf ζ ζ')) (fun x y => F (ζ x) (ζ' y)) A V
      (if isLd j = true then Bj else 1) := by
  unfold kO
  cases hl : isLd j
  · simp only [Bool.false_eq_true, if_false]
    cases ht : tg j
    · exact ⟨_, sideOK_dom hm hm' hal hF0 (hst.2.1 hl ht)⟩
    · exact ⟨_, (sideOK_dx hS hT hζ hζ' hm hm' hal hA hF0 (hst.2.2 hl ht)).2⟩
  · simp only [if_true]
    exact ⟨_, sideOK_ld hζ hζ' hm hm' hal hA hF0 (hst.1 hl)⟩

/-- **A square with a W side `p`, in its W frame and in the aligned frame behind `p`.** -/
theorem sqW_frames (p : Fin 3) {Lu Lv : Finset ℕ} {Li : Fin 2 → Finset ℕ} (hLu : Lu.card = 3)
    (hLv : Lv.card = 3) (hLi : ∀ j, (Li j).card = 3) {E : Fin 3 → ℕ → ℕ → ℝ}
    (hE0 : ∀ j c d, 0 ≤ E j c d) {A : Fin 3 → ℝ} (hA : ∀ j, 0 < A j)
    {c : SqCode} (hc : c ∈ wCodes) {ζ : Fin 4 → Fin 3 → ℕ} (hζ : ∀ k, Function.Injective (ζ k))
    (hζm : ∀ k a, ζ k a ∈ sqL Lu Lv Li k) (hζp : eqPat (ζ p.castSucc) (ζ p.succ) = c.E)
    (hal : ∀ j : Fin 3, j ≠ p → ∀ s a, ζ j.succ s = ζ j.castSucc a → a = s)
    (kW : XSide) (VW : Cell → ℝ) (BW : ℝ) (hBW : 0 ≤ BW)
    (hkW : SideOK kW (fun x y => E p (ζ p.castSucc x) (ζ p.succ y)) (A p) VW BW)
    (BL : ℝ) (hBL0 : 0 ≤ BL)
    (hBL : HexB (sqL Lu Lv Li p.castSucc) (sqL Lu Lv Li p.succ) (E p) (A p) BL)
    (isLd tg : Fin 3 → Bool) (Bo : Fin 3 → ℝ) (hBo : ∀ j, 0 ≤ Bo j)
    (hst : ∀ j, j ≠ p →
      (isLd j = true → HexB (sqL Lu Lv Li j.castSucc) (sqL Lu Lv Li j.succ) (E j) (A j) (Bo j)) ∧
      (isLd j = false → tg j = false →
        Dominant (sqL Lu Lv Li j.castSucc) (sqL Lu Lv Li j.succ) (E j) (A j)) ∧
      (isLd j = false → tg j = true →
        DomX (sqL Lu Lv Li j.castSucc) (sqL Lu Lv Li j.succ) (E j) (A j)))
    (hcov : ((∀ j, ldk (ksW p kW isLd tg ζ j) = false) →
        verdictX (eqPat (ζ 0) (ζ 3)) (xTab (ksW p kW isLd tg ζ 0) (ksW p kW isLd tg ζ 1)
          (ksW p kW isLd tg ζ 2))
          (kX 3 (ksW p kW isLd tg ζ 0) (ksW p kW isLd tg ζ 1) (ksW p kW isLd tg ζ 2)) = true) ∧
      ((∃ j, ldk (ksW p kW isLd tg ζ j) = true) →
        RecOK (ksW p kW isLd tg ζ) (BsW p BW isLd Bo) (eqPat (ζ 0) (ζ 3)) ∨
        RecOK (ksW p (sLD (rowHit c.E)) isLd tg (zetaL p (rhoW c) ζ)) (BsW p BL isLd Bo)
          (eqPat (zetaL p (rhoW c) ζ 0) (zetaL p (rhoW c) ζ 3)))) :
    AutoCls Wk Lu Lv (faceSum Li (fun _ _ => 1) E) (faceConst3 2 * ∏ j, A j) := by
  have hcard : ∀ k, (sqL Lu Lv Li k).card = 3 := fun k => by
    fin_cases k
    exacts [hLu, hLi 0, hLi 1, hLv]
  have hBs : ∀ BW' : ℝ, 0 ≤ BW' → ∀ j, 0 ≤ BsW p BW' isLd Bo j := fun BW' h j => by
    unfold BsW; split_ifs; exacts [h, hBo j, zero_le_one]
  -- the sides of a frame
  have frameOK : ∀ (η : Fin 4 → Fin 3 → ℕ), (∀ k, Function.Injective (η k)) →
      (∀ k a, η k a ∈ sqL Lu Lv Li k) →
      (∀ j : Fin 3, j ≠ p → ∀ s a, η j.succ s = η j.castSucc a → a = s) →
      ∀ (kW' : XSide) (VW' : Cell → ℝ) (BW' : ℝ),
      SideOK kW' (fun x y => E p (η p.castSucc x) (η p.succ y)) (A p) VW' BW' →
      ∃ V : Fin 3 → Cell → ℝ, ∀ j, SideOK (ksW p kW' isLd tg η j)
        (tbl3 E (η 0) (η 1) (η 2) (η 3) j) (A j) (V j) (BsW p BW' isLd Bo j) := by
    intro η hη hηm hηa kW' VW' BW' hk
    have ho : ∀ j, j ≠ p → ∃ V, SideOK (kO isLd tg j (codeOf (η j.castSucc) (η j.succ)))
        (fun x y => E j (η j.castSucc x) (η j.succ y)) (A j) V
        (if isLd j = true then Bo j else 1) := fun j hj =>
      sideOther (hcard _) (hcard _) (hA j) (hE0 j) (hη _) (hη _) (hηm _) (hηm _) (hηa j hj)
        isLd tg j (hst j hj)
    choose! V hV using ho
    refine ⟨fun j => if j = p then VW' else V j, fun j => ?_⟩
    rw [tbl3_frame]
    by_cases hj : j = p
    · subst hj
      simp only [ksW, BsW, if_true]
      exact hk
    · simp only [ksW, BsW, hj, if_false]
      exact hV j hj
  have m0 : ∀ a, ζ 0 a ∈ Lu := hζm 0
  have m1 : ∀ a, ζ 1 a ∈ Li 0 := hζm 1
  have m2 : ∀ a, ζ 2 a ∈ Li 1 := hζm 2
  have m3 : ∀ a, ζ 3 a ∈ Lv := hζm 3
  obtain ⟨VA, hVA⟩ := frameOK ζ hζ hζm hal kW VW BW hkW
  by_cases hl : ∃ j, ldk (ksW p kW isLd tg ζ j) = true
  · rcases hcov.2 hl with hR | hR
    · exact sq_frame hLu hLv hLi hE0 hA (hζ 0) (hζ 1) (hζ 2) (hζ 3) m0 m1 m2 m3 _ VA _
        (hBs BW hBW) hVA (fun h => absurd hl (by rintro ⟨j, hj⟩; rw [h j] at hj; exact absurd hj (by decide))) (fun _ => hR)
    · -- the aligned frame
      set ρ := rhoW c with hρ
      have hρi : Function.Injective ρ := rhoW_inj c
      set η := zetaL p ρ ζ with hη
      have hηi : ∀ k, Function.Injective (η k) := fun k => by
        simp only [hη, zetaL]
        split_ifs
        exacts [hζ k, (hζ k).comp hρi]
      have hηm : ∀ k a, η k a ∈ sqL Lu Lv Li k := fun k a => by
        simp only [hη, zetaL]
        split_ifs
        exacts [hζm k a, hζm k (ρ a)]
      have hp1 : η p.castSucc = ζ p.castSucc := by
        simp [hη, zetaL]
      have hp2 : η p.succ = ζ p.succ ∘ ρ := by
        simp [hη, zetaL]
      have hpat : eqPat (η p.castSucc) (η p.succ) = diagP (rowHit c.E) := by
        rw [hp1, hp2]; exact eqPat_rho hc hζp
      have hηa : ∀ j : Fin 3, j ≠ p → ∀ s a, η j.succ s = η j.castSucc a → a = s := by
        intro j hj s a e
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with h | h
        · have e1 : η j.succ = ζ j.succ := by
            simp only [hη, zetaL, Fin.val_succ]; rw [if_pos (by omega)]
          have e2 : η j.castSucc = ζ j.castSucc := by
            simp only [hη, zetaL, Fin.coe_castSucc]; rw [if_pos (by omega)]
          rw [e1, e2] at e
          exact hal j hj s a e
        · have e1 : η j.succ = ζ j.succ ∘ ρ := by
            simp only [hη, zetaL, Fin.val_succ]; rw [if_neg (by omega)]
          have e2 : η j.castSucc = ζ j.castSucc ∘ ρ := by
            simp only [hη, zetaL, Fin.coe_castSucc]; rw [if_neg (by omega)]
          rw [e1, e2] at e
          exact hρi (hal j hj (ρ s) (ρ a) e)
      have hkL : SideOK (sLD (rowHit c.E)) (fun x y => E p (η p.castSucc x) (η p.succ y)) (A p)
          (fun c' => E p (η p.castSucc c'.1) (η p.succ c'.2) / A p) BL := by
        have := sideOK_ld (hηi _) (hηi _) (hηm _) (hηm _) (aligned_of_diag hpat) (hA p) (hE0 p) hBL
        rwa [codeOf_of_eqPat hpat] at this
      obtain ⟨VL, hVL⟩ := frameOK η hηi hηm hηa _ _ BL hkL
      refine sq_frame hLu hLv hLi hE0 hA (hηi 0) (hηi 1) (hηi 2) (hηi 3) (hηm 0) (hηm 1) (hηm 2)
        (hηm 3) _ VL _ (hBs BL hBL0) hVL (fun h => ?_) (fun _ => hR)
      have := h p
      simp [ksW, ldk, sLD] at this
  · push_neg at hl
    have hl' : ∀ j, ldk (ksW p kW isLd tg ζ j) = false := fun j => by simpa using hl j
    exact sq_frame hLu hLv hLi hE0 hA (hζ 0) (hζ 1) (hζ 2) (hζ 3) m0 m1 m2 m3 _ VA _
      (hBs BW hBW) hVA (fun _ => hcov.1 hl') (fun ⟨j, hj⟩ => absurd hj (by rw [hl' j]; simp))

end Outerplanar.Full
