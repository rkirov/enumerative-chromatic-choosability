/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.SqXT23Defs

/-!
# The steps out of W on squares (milestone M7, T2 and T3)

* **`sqT2_close`** — a square with one side in W and the other two in D1 or DX closes
  (component C6-T2), given the finite checks `h1Slice`, `t2Aln`, `t2Adp`;
* **`sqT3_close`** — a square with a side in D1 or DX, a side in W and a side in S(200/81) closes
  (component C6-T3), given `h1Slice`, `t3Aln`, `t3Adp`.

Both go through `sqW_frames`. The automaton proof and its 2-face composites are agy's (2026-11-28
interactive session); formal statements new to this project; formalized by Claude.
-/

namespace Outerplanar.Full

open Finset

/-! ### Positions -/

theorem ldkMM (m : Fin 3) (d : Fin 3 → Bool) : ldk (sMM m d) = false := by simp [ldk, sMM]
theorem ldkWB (c : SqCode) : ldk (sWB c) = false := by simp [ldk, sWB]
theorem ldkWX (c : SqCode) : ldk (sWX c) = true := by simp [ldk, sWX]
theorem ldkLD (d : Fin 3 → Bool) : ldk (sLD d) = true := by simp [ldk, sLD]

theorem oth_ne (p : Fin 3) : oth p 0 ≠ p ∧ oth p 1 ≠ p ∧ oth p 0 ≠ oth p 1 := by
  fin_cases p <;> decide

theorem oth_cases (p j : Fin 3) (h : j ≠ p) : j = oth p 0 ∨ j = oth p 1 := by
  fin_cases p <;> fin_cases j <;> simp_all [oth] <;> decide

theorem place_p {α : Type} (p : Fin 3) (k a b : α) : place p k a b p = k := by simp [place]
theorem place_0 {α : Type} (p : Fin 3) (k a b : α) : place p k a b (oth p 0) = a := by
  simp [place, (oth_ne p).1]
theorem place_1 {α : Type} (p : Fin 3) (k a b : α) : place p k a b (oth p 1) = b := by
  simp [place, (oth_ne p).2.1, (oth_ne p).2.2.symm]

theorem place_ext {α : Type} (p : Fin 3) (f : Fin 3 → α) :
    f = place p (f p) (f (oth p 0)) (f (oth p 1)) := by
  funext j
  by_cases hj : j = p
  · subst hj; rw [place_p]
  · rcases oth_cases p j hj with h | h <;> subst h
    · rw [place_0]
    · rw [place_1]

theorem nTrue_comp : ∀ (f : Fin 6) (d : Fin 3 → Bool), nTrue (d ∘ perms6 f) = nTrue d := by decide

theorem tags_comp (f : Fin 6) (d : Fin 3 → Bool) : tags (d ∘ perms6 f) = tags d := by
  simp [tags, nTrue_comp]

theorem tags_alnC (p : Fin 3) (c : SqCode) (j : Fin 3) (d : Fin 3 → Bool) :
    tags (alnC p (rhoW c) j d) = tags d := by
  unfold alnC rhoW; split_ifs
  · exact tags_comp _ _
  · rfl

theorem rowHit_wRows : ∀ c ∈ wCodes, rowHit c.E ∈ wRows := by decide

/-! ### The aligned frame behind `p` -/

section zetaL

variable {p : Fin 3} {ρ : Fin 3 → Fin 3} {ζ : Fin 4 → Fin 3 → ℕ}

theorem zetaL_0 : zetaL p ρ ζ 0 = ζ 0 := by simp [zetaL]
theorem zetaL_3 : zetaL p ρ ζ 3 = ζ 3 ∘ ρ := by
  have : ¬ ((3 : Fin 4).val ≤ p.val) := by have := p.isLt; show ¬ (3 ≤ p.val); omega
  simp only [zetaL, this, if_false]

theorem zetaL_code (j : Fin 3) (hj : j ≠ p) :
    codeOf (zetaL p ρ ζ j.castSucc) (zetaL p ρ ζ j.succ) = alnC p ρ j (codeOf (ζ j.castSucc) (ζ j.succ)) := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with h | h
  · have e1 : zetaL p ρ ζ j.succ = ζ j.succ := by
      simp only [zetaL, Fin.val_succ]; rw [if_pos (by omega)]
    have e2 : zetaL p ρ ζ j.castSucc = ζ j.castSucc := by
      simp only [zetaL, Fin.coe_castSucc]; rw [if_pos (by omega)]
    rw [e1, e2, alnC, if_neg (by omega)]
  · have e1 : zetaL p ρ ζ j.succ = ζ j.succ ∘ ρ := by
      simp only [zetaL, Fin.val_succ]; rw [if_neg (by omega)]
    have e2 : zetaL p ρ ζ j.castSucc = ζ j.castSucc ∘ ρ := by
      simp only [zetaL, Fin.coe_castSucc]; rw [if_neg (by omega)]
    rw [e1, e2, alnC, if_pos h]
    rfl

theorem zetaL_facts (hc : ∀ k, Function.Injective (ζ k)) (hρ : Function.Injective ρ) {L : Fin 4 → Finset ℕ}
    (hm : ∀ k a, ζ k a ∈ L k) (hal : ∀ j : Fin 3, j ≠ p → ∀ s a, ζ j.succ s = ζ j.castSucc a → a = s) :
    (∀ k, Function.Injective (zetaL p ρ ζ k)) ∧ (∀ k a, zetaL p ρ ζ k a ∈ L k) ∧
      ∀ j : Fin 3, j ≠ p → ∀ s a, zetaL p ρ ζ j.succ s = zetaL p ρ ζ j.castSucc a → a = s := by
  refine ⟨fun k => ?_, fun k a => ?_, fun j hj s a e => ?_⟩
  · simp only [zetaL]; split_ifs
    exacts [hc k, (hc k).comp hρ]
  · simp only [zetaL]; split_ifs
    exacts [hm k a, hm k (ρ a)]
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with h | h
    · have e1 : zetaL p ρ ζ j.succ = ζ j.succ := by
        simp only [zetaL, Fin.val_succ]; rw [if_pos (by omega)]
      have e2 : zetaL p ρ ζ j.castSucc = ζ j.castSucc := by
        simp only [zetaL, Fin.coe_castSucc]; rw [if_pos (by omega)]
      rw [e1, e2] at e
      exact hal j hj s a e
    · have e1 : zetaL p ρ ζ j.succ = ζ j.succ ∘ ρ := by
        simp only [zetaL, Fin.val_succ]; rw [if_neg (by omega)]
      have e2 : zetaL p ρ ζ j.castSucc = ζ j.castSucc ∘ ρ := by
        simp only [zetaL, Fin.coe_castSucc]; rw [if_neg (by omega)]
      rw [e1, e2] at e
      exact hρ (hal j hj (ρ s) (ρ a) e)

end zetaL

theorem eqPat_zetaL03 (p : Fin 3) (ρ : Fin 3 → Fin 3) (ζ : Fin 4 → Fin 3 → ℕ) :
    eqPat (zetaL p ρ ζ 0) (zetaL p ρ ζ 3) = rePat (eqPat (ζ 0) (ζ 3)) ρ := by
  rw [zetaL_0, zetaL_3]; rfl

/-- The patterns of a frame, given the pattern of side `p` and alignment elsewhere. -/
theorem consG_frame {ζ : Fin 4 → Fin 3 → ℕ} (hζ : ∀ k, Function.Injective (ζ k)) (P : Fin 3 → BMat)
    (hP : ∀ j : Fin 3, eqPat (ζ j.castSucc) (ζ j.succ) = P j) :
    consG (P 0) (P 1) (P 2) (eqPat (ζ 0) (ζ 3)) = true := by
  have h := consG_spec (ζ1 := ζ 1) (ζ2 := ζ 2) (hζ 0) (hζ 3)
  rwa [show eqPat (ζ 0) (ζ 1) = P 0 from hP 0, show eqPat (ζ 1) (ζ 2) = P 1 from hP 1,
    show eqPat (ζ 2) (ζ 3) = P 2 from hP 2] at h

theorem neededB_of {ζ : Fin 4 → Fin 3 → ℕ} (hζ : ∀ k, Function.Injective (ζ k))
    (cd : Fin 3 → Fin 3 → Bool) (hP : ∀ j : Fin 3, eqPat (ζ j.castSucc) (ζ j.succ) = diagP (cd j))
    {s0 : Fin 6} (hs : compatB (perms6 s0) (eqPat (ζ 0) (ζ 3)) = true) : neededB cd s0 = true := by
  have hc := consG_frame hζ (fun j => diagP (cd j)) hP
  have hσ : Compat (perms6 s0) (eqPat (ζ 0) (ζ 3)) := ⟨perms6_inj _, compatB_spec hs⟩
  rw [compat_rootPat hσ] at hc
  exact List.any_eq_true.mpr ⟨_, mem_codes3 _, hc⟩

theorem ksW_place (p : Fin 3) (kW : XSide) (isLd tg : Fin 3 → Bool) (ζ : Fin 4 → Fin 3 → ℕ) :
    ksW p kW isLd tg ζ = place p kW
      (kO isLd tg (oth p 0) (codeOf (ζ (oth p 0).castSucc) (ζ (oth p 0).succ)))
      (kO isLd tg (oth p 1) (codeOf (ζ (oth p 1).castSucc) (ζ (oth p 1).succ))) := by
  rw [place_ext p (ksW p kW isLd tg ζ)]
  simp only [ksW, if_true, if_neg (oth_ne p).1, if_neg (oth_ne p).2.1]

theorem hexB_zero {S T : Finset ℕ} {F : ℕ → ℕ → ℝ} {A : ℝ} (hF0 : ∀ c d, 0 ≤ F c d) :
    HexB S T F A 0 := fun _ _ _ _ => by
  rw [zero_mul]; exact Finset.prod_nonneg fun _ _ => hF0 _ _

theorem ldB_place (p : Fin 3) (k a b : XSide) (hk : ldk k = true) (ha : ldk a = false)
    (hb : ldk b = false) (B : ℝ) (Bo : Fin 3 → ℝ) :
    ldB (place p k a b) (BsW p B (fun _ => false) Bo) = B := by
  unfold ldB
  rw [Fin.prod_univ_three]
  fin_cases p <;> simp [place, oth, BsW, hk, ha, hb]

theorem ldk_place_bare (p : Fin 3) (c : SqCode) (m m' : Fin 3) (d d' : Fin 3 → Bool) (j : Fin 3) :
    ldk (place p (sWB c) (sMM m d) (sMM m' d') j) = false := by
  unfold place; split_ifs <;> simp [ldkWB, ldkMM]

theorem kX_t2 (p : Fin 3) (c : SqCode) (m m' : Fin 3) (da db : Fin 3 → Bool) :
    kX 3 (place p (sWB c) (sMM m da) (sMM m' db) 0) (place p (sWB c) (sMM m da) (sMM m' db) 1)
      (place p (sWB c) (sMM m da) (sMM m' db) 2) = 1296 := by
  fin_cases p <;> simp [kX, place, oth, sclX, sWB, sMM]

/-! ### T2 -/

/-- **The step out of W on squares with two D1/DX sides** (component C6-T2). -/
theorem sqT2_close (exc : List ℕ)
    (hH1 : ∃ recs : List XRec, (recs.all checkX && h1Slice recs) = true)
    (hAl : ∀ p da db, ∃ recs : List XRec, (recs.all checkX && t2Aln recs exc p da db) = true)
    (hAd : ∀ p da db, ∃ recs : List XRec, (recs.all checkX && t2Adp recs exc p da db) = true)
    (p : Fin 3) {Lu Lv : Finset ℕ} {Li : Fin 2 → Finset ℕ} (hLu : Lu.card = 3)
    (hLv : Lv.card = 3) (hLi : ∀ j, (Li j).card = 3) {E : Fin 3 → ℕ → ℕ → ℝ}
    (hE0 : ∀ j c d, 0 ≤ E j c d) {A : Fin 3 → ℝ} (hA : ∀ j, 0 < A j)
    (hW : WSq (sqL Lu Lv Li p.castSucc) (sqL Lu Lv Li p.succ) (E p) (A p))
    (hO : ∀ j, j ≠ p → Dominant (sqL Lu Lv Li j.castSucc) (sqL Lu Lv Li j.succ) (E j) (A j) ∨
      DomX (sqL Lu Lv Li j.castSucc) (sqL Lu Lv Li j.succ) (E j) (A j)) :
    AutoCls WSq Lu Lv (faceSum Li (fun _ _ => 1) E) (faceConst3 2 * ∏ j, A j) := by
  classical
  have hcard : ∀ k, (sqL Lu Lv Li k).card = 3 := fun k => by
    fin_cases k
    exacts [hLu, hLi 0, hLi 1, hLv]
  obtain ⟨c, hc, α, β, hα, hβ, hαm, hβm, hEc, hWs⟩ := WSq.frame2 hH1 hW (hA p) (hE0 p)
  obtain ⟨ζ, hζ, hζm, hζ1, hζ2, hal⟩ := exists_frame p hcard hα hβ hαm hβm
  have hζp : eqPat (ζ p.castSucc) (ζ p.succ) = c.E := by rw [hζ1, hζ2]; exact hEc
  set tg : Fin 3 → Bool := fun j => if Dominant (sqL Lu Lv Li j.castSucc) (sqL Lu Lv Li j.succ)
    (E j) (A j) then false else true with htg
  have hst : ∀ j, j ≠ p →
      ((fun _ : Fin 3 => false) j = true → HexB (sqL Lu Lv Li j.castSucc) (sqL Lu Lv Li j.succ)
        (E j) (A j) ((fun _ : Fin 3 => (1 : ℝ)) j)) ∧
      ((fun _ : Fin 3 => false) j = false → tg j = false →
        Dominant (sqL Lu Lv Li j.castSucc) (sqL Lu Lv Li j.succ) (E j) (A j)) ∧
      ((fun _ : Fin 3 => false) j = false → tg j = true →
        DomX (sqL Lu Lv Li j.castSucc) (sqL Lu Lv Li j.succ) (E j) (A j)) := by
    intro j hj
    refine ⟨fun h => absurd h (by simp), fun _ h => ?_, fun _ h => ?_⟩
    · by_contra hD; simp [htg, hD] at h
    · by_cases hD : Dominant (sqL Lu Lv Li j.castSucc) (sqL Lu Lv Li j.succ) (E j) (A j)
      · simp [htg, hD] at h
      · exact (hO j hj).resolve_left hD
  set dA : Fin 3 → Fin 3 → Bool := fun j => codeOf (ζ j.castSucc) (ζ j.succ) with hdA
  have htag : ∀ j, j ≠ p → tg j ∈ tags (dA j) := by
    intro j hj
    by_cases hD : Dominant (sqL Lu Lv Li j.castSucc) (sqL Lu Lv Li j.succ) (E j) (A j)
    · simp only [htg, hD, if_true]; exact false_mem_tags _
    · simp only [htg, hD, if_false]
      exact (sideOK_dx (hcard _) (hcard _) (hζ _) (hζ _) (hζm _) (hζm _) (hal j hj) (hA j) (hE0 j)
        ((hO j hj).resolve_left hD)).1
  obtain ⟨hn0, hn1, hn01⟩ := oth_ne p
  -- the root pattern is admitted
  have hP : ∀ j : Fin 3, eqPat (ζ j.castSucc) (ζ j.succ) =
      place p c.E (diagP (dA (oth p 0))) (diagP (dA (oth p 1))) j := by
    intro j
    by_cases hj : j = p
    · subst hj; rw [place_p]; exact hζp
    · rcases oth_cases p j hj with h | h <;> subst h
      · rw [place_0]; exact eqPat_aligned (hal _ hn0)
      · rw [place_1]; exact eqPat_aligned (hal _ hn1)
  have hcons := consG_frame hζ _ hP
  -- the slice of the W frame
  obtain ⟨recsD, hrD⟩ := hAd p (dA (oth p 0)) (dA (oth p 1))
  rw [Bool.and_eq_true, List.all_eq_true] at hrD
  obtain ⟨hchkD, hslD⟩ := hrD
  unfold t2Adp at hslD
  simp only [List.all_eq_true] at hslD
  have hQ := hslD c hc (tg (oth p 0)) (htag _ hn0) (tg (oth p 1)) (htag _ hn1) _
    (mem_pinjs (pinjB_eqPat (hζ 0) (hζ 3)))
  rw [hcons, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hQ
  obtain ⟨hv, hbr⟩ := hQ
  have hks : ∀ kW, ksW p kW (fun _ => false) tg ζ =
      place p kW (sMM (tmode (tg (oth p 0))) (dA (oth p 0))) (sMM (tmode (tg (oth p 1))) (dA (oth p 1))) :=
    fun kW => by rw [ksW_place]; simp [kO, hdA]
  rcases hWs with hb | ⟨⟨V, hx⟩, h51⟩
  · -- a bare W side
    refine sqW_frames (Wk := WSq) p hLu hLv hLi hE0 hA hc hζ hζm hζp hal (sWB c) _ 1 zero_le_one
      (by rw [hζ1, hζ2]; exact hb) 0 le_rfl (hexB_zero (hE0 p)) (fun _ => false) tg (fun _ => 1)
      (fun _ => zero_le_one) hst ⟨fun _ => ?_, fun ⟨j, hj⟩ => ?_⟩
    · rw [hks, kX_t2]; exact hv
    · rw [hks, ldk_place_bare] at hj; exact absurd hj (by simp)
  · -- a W side with an S(3) middle
    refine sqW_frames (Wk := WSq) p hLu hLv hLi hE0 hA hc hζ hζm hζp hal (sWX c) V 3
      (by norm_num) (by rw [hζ1, hζ2]; exact hx) (51 / 20) (by norm_num) h51 (fun _ => false) tg
      (fun _ => 1) (fun _ => zero_le_one) hst ⟨fun h => ?_, fun _ => ?_⟩
    · have := h p
      simp [ksW, ldkWX] at this
    · rw [Bool.or_eq_true] at hbr
      rcases hbr with hna | hcm
      · -- the aligned frame
        right
        set ρ := rhoW c with hρ
        obtain ⟨hηi, hηm, hηa⟩ := zetaL_facts (ρ := ρ) hζ (rhoW_inj c) hζm hal
        refine ⟨20, 17, by norm_num, ?_, fun s0 hs0 => ?_⟩
        · rw [ksW_place, ldB_place p _ _ _ (ldkLD _) (by simp [kO, ldkMM])
            (by simp [kO, ldkMM])]
          norm_num
        · have hs0' := hs0
          rw [eqPat_zetaL03] at hs0'
          have hn := allFin6_spec hna s0
          rw [hs0', Bool.not_true, Bool.false_or, Bool.not_eq_true'] at hn
          obtain ⟨recsA, hrA⟩ := hAl p (alnC p ρ (oth p 0) (dA (oth p 0)))
            (alnC p ρ (oth p 1) (dA (oth p 1)))
          rw [Bool.and_eq_true, List.all_eq_true] at hrA
          obtain ⟨hchkA, hslA⟩ := hrA
          unfold t2Aln at hslA
          simp only [List.all_eq_true] at hslA
          have hA' := allFin6_spec (hslA _ (rowHit_wRows c hc) (tg (oth p 0))
            (by rw [tags_alnC]; exact htag _ hn0) (tg (oth p 1))
            (by rw [tags_alnC]; exact htag _ hn1)) s0
          have hpat : ∀ j : Fin 3, eqPat (zetaL p ρ ζ j.castSucc) (zetaL p ρ ζ j.succ) =
              diagP (place p (rowHit c.E) (alnC p ρ (oth p 0) (dA (oth p 0)))
                (alnC p ρ (oth p 1) (dA (oth p 1))) j) := by
            intro j
            by_cases hj : j = p
            · subst hj
              rw [place_p]
              have e1 : zetaL j ρ ζ j.castSucc = ζ j.castSucc := by simp [zetaL]
              have e2 : zetaL j ρ ζ j.succ = ζ j.succ ∘ ρ := by simp [zetaL]
              rw [e1, e2]; exact eqPat_rho hc hζp
            · rw [eqPat_aligned (hηa j hj), zetaL_code j hj]
              rcases oth_cases p j hj with h | h <;> subst h
              · rw [place_0]
              · rw [place_1]
          rw [hn, Bool.false_or, neededB_of hηi _ hpat hs0, Bool.not_true, Bool.false_or] at hA'
          obtain ⟨g, hg, hsv⟩ := List.any_eq_true.mp hA'
          refine ⟨g, hchkA g hg, ?_⟩
          rw [ksW_place]
          simp only [kO, Bool.false_eq_true, if_false]
          rw [zetaL_code _ hn0, zetaL_code _ hn1]
          exact hsv
      · -- the W frame
        left
        refine ⟨1, 1, one_pos, ?_, fun s0 hs0 => ?_⟩
        · rw [hks, ldB_place p _ _ _ (ldkWX _) (ldkMM _ _) (ldkMM _ _)]
          norm_num
        · have := allFin6_spec hcm s0
          rw [hs0, Bool.not_true, Bool.false_or] at this
          obtain ⟨g, hg, hsv⟩ := List.any_eq_true.mp this
          exact ⟨g, hchkD g hg, by rw [hks]; exact hsv⟩

/-! ### T3 -/

theorem thd_facts (q j1 : Fin 3) (h : j1 ≠ q) :
    thd q j1 ≠ q ∧ thd q j1 ≠ j1 ∧ ∀ j, j = q ∨ j = j1 ∨ j = thd q j1 := by
  fin_cases q <;> fin_cases j1 <;> simp_all [thd] <;> decide

theorem place3_q {α : Type} (q j1 : Fin 3) (kq kw ko : α) : place3 q j1 kq kw ko q = kq := by
  simp [place3]
theorem place3_w {α : Type} (q j1 : Fin 3) (h : j1 ≠ q) (kq kw ko : α) :
    place3 q j1 kq kw ko j1 = kw := by simp [place3, h]
theorem place3_o {α : Type} (q j1 : Fin 3) (h : j1 ≠ q) (kq kw ko : α) :
    place3 q j1 kq kw ko (thd q j1) = ko := by
  obtain ⟨h1, h2, -⟩ := thd_facts q j1 h
  simp [place3, h1, h2]

theorem place_tags3 (q j1 : Fin 3) (t : Bool) : place q t false false = place3 q j1 t false false := by
  funext j
  unfold place place3
  by_cases hq : j = q
  · simp [hq]
  · simp only [hq, if_false]
    split_ifs <;> rfl

theorem ldB_place3 (q j1 : Fin 3) (h : j1 ≠ q) (kq kw ko : XSide) (hq : ldk kq = false)
    (ho : ldk ko = true) (BW B2 : ℝ) :
    ldB (place3 q j1 kq kw ko) (BsW j1 BW (fun j => decide (j = thd q j1)) (fun _ => B2)) =
      (if ldk kw = true then BW else 1) * B2 := by
  unfold ldB
  rw [Fin.prod_univ_three]
  fin_cases q <;> fin_cases j1 <;> simp_all [place3, BsW, thd, Fin.ext_iff] <;> ring

/-- **The step out of W on squares with a D1/DX side `q`, a W side `j1` and a side in S(200/81)**
(component C6-T3). -/
theorem sqT3_close (exc : List ℕ)
    (hH1 : ∃ recs : List XRec, (recs.all checkX && h1Slice recs) = true)
    (hAl : ∀ q dq, ∃ recs : List XRec, (recs.all checkX && t3Aln recs exc q dq) = true)
    (hAd : ∀ q j1 dq d2, j1 ≠ q →
      ∃ recs : List XRec, (recs.all checkX && t3Adp recs exc q j1 dq d2) = true)
    (q j1 : Fin 3) (hqj : j1 ≠ q) {Lu Lv : Finset ℕ} {Li : Fin 2 → Finset ℕ} (hLu : Lu.card = 3)
    (hLv : Lv.card = 3) (hLi : ∀ j, (Li j).card = 3) {E : Fin 3 → ℕ → ℕ → ℝ}
    (hE0 : ∀ j c d, 0 ≤ E j c d) {A : Fin 3 → ℝ} (hA : ∀ j, 0 < A j)
    (hW : WSq (sqL Lu Lv Li j1.castSucc) (sqL Lu Lv Li j1.succ) (E j1) (A j1))
    (hQ : Dominant (sqL Lu Lv Li q.castSucc) (sqL Lu Lv Li q.succ) (E q) (A q) ∨
      DomX (sqL Lu Lv Li q.castSucc) (sqL Lu Lv Li q.succ) (E q) (A q))
    (hS : HexB (sqL Lu Lv Li (thd q j1).castSucc) (sqL Lu Lv Li (thd q j1).succ) (E (thd q j1))
      (A (thd q j1)) (200 / 81)) :
    AutoCls WSq Lu Lv (faceSum Li (fun _ _ => 1) E) (faceConst3 2 * ∏ j, A j) := by
  classical
  obtain ⟨ht1, ht2, ht3⟩ := thd_facts q j1 hqj
  have hcard : ∀ k, (sqL Lu Lv Li k).card = 3 := fun k => by
    fin_cases k
    exacts [hLu, hLi 0, hLi 1, hLv]
  obtain ⟨c, hc, α, β, hα, hβ, hαm, hβm, hEc, hWs⟩ := WSq.frame2 hH1 hW (hA j1) (hE0 j1)
  obtain ⟨ζ, hζ, hζm, hζ1, hζ2, hal⟩ := exists_frame j1 hcard hα hβ hαm hβm
  have hζp : eqPat (ζ j1.castSucc) (ζ j1.succ) = c.E := by rw [hζ1, hζ2]; exact hEc
  have hBL : HexB (sqL Lu Lv Li j1.castSucc) (sqL Lu Lv Li j1.succ) (E j1) (A j1) (200 / 81) :=
    hW.hex (hA j1).le
  set j2 := thd q j1 with hj2
  set isLd : Fin 3 → Bool := fun j => decide (j = j2) with hisLd
  set tg : Fin 3 → Bool := fun j => if Dominant (sqL Lu Lv Li j.castSucc) (sqL Lu Lv Li j.succ)
    (E j) (A j) then false else true with htg
  have hst : ∀ j, j ≠ j1 →
      (isLd j = true → HexB (sqL Lu Lv Li j.castSucc) (sqL Lu Lv Li j.succ) (E j) (A j)
        ((fun _ : Fin 3 => (200 / 81 : ℝ)) j)) ∧
      (isLd j = false → tg j = false →
        Dominant (sqL Lu Lv Li j.castSucc) (sqL Lu Lv Li j.succ) (E j) (A j)) ∧
      (isLd j = false → tg j = true →
        DomX (sqL Lu Lv Li j.castSucc) (sqL Lu Lv Li j.succ) (E j) (A j)) := by
    intro j hj
    rcases ht3 j with rfl | rfl | rfl
    · refine ⟨fun h => by simp [hisLd, ht1.symm] at h, fun _ h => ?_, fun _ h => ?_⟩
      · by_contra hD; simp [htg, hD] at h
      · by_cases hD : Dominant (sqL Lu Lv Li j.castSucc) (sqL Lu Lv Li j.succ) (E j) (A j)
        · simp [htg, hD] at h
        · exact hQ.resolve_left hD
    · exact absurd rfl hj
    · exact ⟨fun _ => hS, fun h => by simp [hisLd] at h, fun h => by simp [hisLd] at h⟩
  set dA : Fin 3 → Fin 3 → Bool := fun j => codeOf (ζ j.castSucc) (ζ j.succ) with hdA
  have htag : tg q ∈ tags (dA q) := by
    by_cases hD : Dominant (sqL Lu Lv Li q.castSucc) (sqL Lu Lv Li q.succ) (E q) (A q)
    · simp only [htg, hD, if_true]; exact false_mem_tags _
    · simp only [htg, hD, if_false]
      exact (sideOK_dx (hcard _) (hcard _) (hζ _) (hζ _) (hζm _) (hζm _) (hal q hqj.symm) (hA q)
        (hE0 q) (hQ.resolve_left hD)).1
  have hP : ∀ j : Fin 3, eqPat (ζ j.castSucc) (ζ j.succ) =
      place3 q j1 (diagP (dA q)) c.E (diagP (dA j2)) j := by
    intro j
    rcases ht3 j with rfl | rfl | rfl
    · rw [place3_q]; exact eqPat_aligned (hal _ hqj.symm)
    · rw [place3_w _ _ hqj]; exact hζp
    · rw [place3_o _ _ hqj]; exact eqPat_aligned (hal _ ht2)
  have hcons := consG_frame hζ _ hP
  obtain ⟨recsD, hrD⟩ := hAd q j1 (dA q) (dA j2) hqj
  rw [Bool.and_eq_true, List.all_eq_true] at hrD
  obtain ⟨hchkD, hslD⟩ := hrD
  unfold t3Adp at hslD
  simp only [List.all_eq_true] at hslD
  have hQ' := hslD c hc (tg q) htag _ (mem_pinjs (pinjB_eqPat (hζ 0) (hζ 3)))
  rw [hcons, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true] at hQ'
  have hksj : ∀ kW (η : Fin 4 → Fin 3 → ℕ), ksW j1 kW isLd tg η = place3 q j1
      (sMM (tmode (tg q)) (codeOf (η q.castSucc) (η q.succ))) kW
      (sLD (codeOf (η j2.castSucc) (η j2.succ))) := by
    intro kW η
    funext j
    rcases ht3 j with rfl | rfl | rfl
    · rw [place3_q]; simp [ksW, kO, hisLd, hqj.symm, Ne.symm ht1]
    · rw [place3_w _ _ hqj]; simp [ksW]
    · rw [place3_o _ _ hqj]; simp [ksW, kO, hisLd, ht2]
  -- the common conclusion
  have close : ∀ (kW : XSide) (VW : Cell → ℝ) (BW : ℝ) (Rn : ℕ), 0 ≤ BW →
      SideOK kW (fun x y => E j1 (ζ j1.castSucc x) (ζ j1.succ y)) (A j1) VW BW →
      3 ≤ (Rn : ℝ) / 200 * ((if ldk kW = true then BW else 1) * (200 / 81)) →
      ((allFin6 fun s0 => !compatB (perms6 s0) (eqPat (ζ 0) (ζ 3)) || recsD.any fun g =>
          servesX g (place3 q j1 (sMM (tmode (tg q)) (dA q)) kW (sLD (dA j2))) 3 s0 Rn 200) = true ∨
        (allFin6 fun s0 => !compatB (perms6 s0) (rePat (eqPat (ζ 0) (ζ 3)) (rhoW c)) ||
          !exc.elem (akey q (place3 q j1 (alnC j1 (rhoW c) q (dA q)) (rowHit c.E)
            (alnC j1 (rhoW c) (thd q j1) (dA j2))) (place3 q j1 (tg q) false false) s0)) = true) →
      AutoCls WSq Lu Lv (faceSum Li (fun _ _ => 1) E) (faceConst3 2 * ∏ j, A j) := by
    intro kW VW BW Rn hBW hkW hR hbr
    refine sqW_frames (Wk := WSq) j1 hLu hLv hLi hE0 hA hc hζ hζm hζp hal kW VW BW hBW
      hkW (200 / 81) (by norm_num) hBL isLd tg (fun _ => 200 / 81)
      (fun _ => by norm_num) hst ⟨fun h => ?_, fun _ => ?_⟩
    · have := h j2
      rw [hksj, place3_o _ _ hqj, ldkLD] at this
      exact absurd this (by simp)
    · rcases hbr with hcm | hna
      · left
        refine ⟨Rn, 200, by norm_num, ?_, fun s0 hs0 => ?_⟩
        · rw [hksj, ldB_place3 q j1 hqj _ _ _ (ldkMM _ _) (ldkLD _)]
          exact hR
        · have := allFin6_spec hcm s0
          rw [hs0, Bool.not_true, Bool.false_or] at this
          obtain ⟨g, hg, hsv⟩ := List.any_eq_true.mp this
          exact ⟨g, hchkD g hg, by rw [hksj]; exact hsv⟩
      · right
        set ρ := rhoW c with hρ
        obtain ⟨hηi, hηm, hηa⟩ := zetaL_facts (ρ := ρ) hζ (rhoW_inj c) hζm hal
        set f : Fin 3 → Fin 3 → Bool := place3 q j1 (alnC j1 ρ q (dA q)) (rowHit c.E)
          (alnC j1 ρ j2 (dA j2)) with hf
        refine ⟨1, 2, by norm_num, ?_, fun s0 hs0 => ?_⟩
        · rw [hksj, ldB_place3 q j1 hqj _ _ _ (ldkMM _ _) (ldkLD _), if_pos (ldkLD _)]
          norm_num
        · have hs0' := hs0
          rw [eqPat_zetaL03] at hs0'
          have hn := allFin6_spec hna s0
          rw [hs0', Bool.not_true, Bool.false_or, Bool.not_eq_true'] at hn
          obtain ⟨recsA, hrA⟩ := hAl q (alnC j1 ρ q (dA q))
          rw [Bool.and_eq_true, List.all_eq_true] at hrA
          obtain ⟨hchkA, hslA⟩ := hrA
          unfold t3Aln at hslA
          simp only [List.all_eq_true] at hslA
          have hA' := allFin6_spec (hslA (f (oth q 0)) (mem_codes3 _) (f (oth q 1)) (mem_codes3 _)
            (tg q) (by rw [tags_alnC]; exact htag)) s0
          have hfq : f q = alnC j1 ρ q (dA q) := by rw [hf, place3_q]
          have hfe : place q (alnC j1 ρ q (dA q)) (f (oth q 0)) (f (oth q 1)) = f := by
            rw [← hfq]; exact (place_ext q f).symm
          have hpat : ∀ j : Fin 3, eqPat (zetaL j1 ρ ζ j.castSucc) (zetaL j1 ρ ζ j.succ) =
              diagP (f j) := by
            intro j
            rcases ht3 j with rfl | rfl | rfl
            · rw [eqPat_aligned (hηa _ hqj.symm), zetaL_code _ hqj.symm, hf, place3_q]
            · have e1 : zetaL j ρ ζ j.castSucc = ζ j.castSucc := by simp [zetaL]
              have e2 : zetaL j ρ ζ j.succ = ζ j.succ ∘ ρ := by simp [zetaL]
              rw [e1, e2, hf, place3_w _ _ hqj]; exact eqPat_rho hc hζp
            · rw [eqPat_aligned (hηa _ ht2), zetaL_code _ ht2, hf, place3_o _ _ hqj]
          rw [hfe, place_tags3 q j1, hn, Bool.false_or, neededB_of hηi _ hpat hs0, Bool.not_true,
            Bool.false_or] at hA'
          obtain ⟨g, hg, hsv⟩ := List.any_eq_true.mp hA'
          refine ⟨g, hchkA g hg, ?_⟩
          have hk : ksW j1 (sLD (rowHit c.E)) isLd tg (zetaL j1 ρ ζ) =
              place q (sMM (tmode (tg q)) (alnC j1 ρ q (dA q))) (sLD (f (oth q 0)))
                (sLD (f (oth q 1))) := by
            rw [place_ext q (ksW j1 (sLD (rowHit c.E)) isLd tg (zetaL j1 ρ ζ))]
            have hj : ∀ j, j ≠ q →
                ksW j1 (sLD (rowHit c.E)) isLd tg (zetaL j1 ρ ζ) j = sLD (f j) := by
              intro j hjq
              rcases ht3 j with rfl | rfl | rfl
              · exact absurd rfl hjq
              · rw [hksj, place3_w _ _ hqj, hf, place3_w _ _ hqj]
              · rw [hksj, place3_o _ _ hqj, zetaL_code _ ht2, hf, place3_o _ _ hqj]
            rw [hj _ (oth_ne q).1, hj _ (oth_ne q).2.1, hksj, place3_q, zetaL_code _ hqj.symm]
          rw [hk]
          exact hsv
  rcases hWs with hb | ⟨⟨V, hx⟩, -⟩
  · refine close (sWB c) _ 1 243 zero_le_one (by rw [hζ1, hζ2]; exact hb)
      (by rw [ldkWB]; norm_num) ?_
    rcases hQ' with h | h
    · exact Or.inr h
    · exact Or.inl h.2
  · refine close (sWX c) V 3 81 (by norm_num) (by rw [hζ1, hζ2]; exact hx)
      (by rw [ldkWX]; norm_num) ?_
    rcases hQ' with h | h
    · exact Or.inr h
    · exact Or.inl h.1

end Outerplanar.Full
