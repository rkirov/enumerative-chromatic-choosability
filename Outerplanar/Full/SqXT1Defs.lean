/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.SqXFace

/-!
# The step out of W on triangles: the reduction to finite checks (milestone M7, T1)

Component C6-T1 of the full outerplanar 3-ECC proof (agy, 2026-11-28 interactive session;
`ai_research_notes/OUTERPLANAR_FULL_3ECC_2026-11-28.md`): a triangle with a side in D1 or DX and a
side in W. The triangle is read in the frame of the W-square of its W side (`WSq.frame`): the two
lists of the W side are enumerated as in their W-square, the third list aligned with its neighbour.
Then the triangle is a 2-face composite (`tri_frame`):

* `t1SliceA recs d c` (W second) and `t1SliceB recs d c` (W first) — for the aligned code `d` of
  the D1/DX side and the W code `c`: for every tag and every root pattern that the three lists allow
  (`consT`), a verdict on the bare composite (dominant middle) and a serving record at ratio `1`
  on every compatible root matching (S(3) middle);
* `T1Cov` — these checks for all codes; **`triWeakStep_of_cov`** — they give `TriWeakStep WSq`,
  the hypothesis of `tri_closed`.

The automaton proof and the 2-face composites are agy's; formal statements new to this project;
formalized by Claude.
-/

namespace Outerplanar.Full

open Finset

/-- **The checks of T1, W second**, for the aligned code `d` of the D1/DX side and the W code
`c`. -/
def t1SliceA (recs : List XRec) (d : Fin 3 → Bool) (c : SqCode) : Bool :=
  (tags d).all fun t => pinjs.all fun E => !consT (diagP d) c.E E ||
    (verdictX E (xTab (sMM (tmode t) d) (sWB c) sID) 36 && allFin6 fun s0 =>
      !compatB (perms6 s0) E || recs.any fun g => servesX g ![sMM (tmode t) d, sWX c, sID] 1 s0 1 1)

/-- **The checks of T1, W first.** -/
def t1SliceB (recs : List XRec) (d : Fin 3 → Bool) (c : SqCode) : Bool :=
  (tags d).all fun t => pinjs.all fun E => !consT c.E (diagP d) E ||
    (verdictX E (xTab (sWB c) (sMM (tmode t) d) sID) 36 && allFin6 fun s0 =>
      !compatB (perms6 s0) E || recs.any fun g => servesX g ![sWX c, sMM (tmode t) d, sID] 1 s0 1 1)

/-- The finite checks of T1. -/
def T1Cov : Prop :=
  ∀ d : Fin 3 → Bool, ∀ c ∈ wCodes,
    (∃ recs : List XRec, (recs.all checkX && t1SliceA recs d c) = true) ∧
    (∃ recs : List XRec, (recs.all checkX && t1SliceB recs d c) = true)

theorem ldB_one (k0 k1 : XSide) (h0 : ldk k0 = false) (h1 : ldk k1 = true) (B : ℝ) :
    ldB ![k0, k1, sID] ![1, B, 1] = B := by
  simp [ldB, Fin.prod_univ_three, h0, h1, ldk_sID]

theorem ldB_one' (k0 k1 : XSide) (h0 : ldk k0 = true) (h1 : ldk k1 = false) (B : ℝ) :
    ldB ![k0, k1, sID] ![B, 1, 1] = B := by
  simp [ldB, Fin.prod_univ_three, h0, h1, ldk_sID]

theorem ldk_sMM (m : Fin 3) (d : Fin 3 → Bool) : ldk (sMM m d) = false := by
  simp [ldk, sMM]
theorem ldk_sWB (c : SqCode) : ldk (sWB c) = false := by simp [ldk, sWB]
theorem ldk_sWX (c : SqCode) : ldk (sWX c) = true := by simp [ldk, sWX]
theorem ldk_sLD (d : Fin 3 → Bool) : ldk (sLD d) = true := by simp [ldk, sLD]

theorem kX_t1 (m : Fin 3) (d : Fin 3 → Bool) (c : SqCode) :
    kX 1 (sMM m d) (sWB c) sID = 36 ∧ kX 1 (sWB c) (sMM m d) sID = 36 := by
  simp [kX, sclX, sMM, sWB, sID]

theorem slice_spec {P : BMat → Bool} {d : Fin 3 → Bool} {E : BMat}
    {Q : Bool → BMat → Bool} (h : ((tags d).all fun t => pinjs.all fun E => !P E || Q t E) = true)
    (hE : pinjB E = true) (hP : P E = true) {t : Bool} (ht : t ∈ tags d) : Q t E = true := by
  simp only [List.all_eq_true] at h
  have := h t ht E (mem_pinjs hE)
  rw [hP, Bool.not_true, Bool.false_or] at this
  exact this

theorem recs_spec {recs : List XRec} {Q : Fin 6 → XRec → Bool} {E : BMat}
    (h : (allFin6 fun s0 => !compatB (perms6 s0) E || recs.any fun g => Q s0 g) = true)
    {s0 : Fin 6} (hs : compatB (perms6 s0) E = true) : ∃ g ∈ recs, Q s0 g = true := by
  have := allFin6_spec h s0
  rw [hs, Bool.not_true, Bool.false_or] at this
  exact List.any_eq_true.mp this

/-- **The finite checks of T1 give the step out of W on triangles.** -/
theorem triWeakStep_of_cov (hcov : T1Cov) : TriWeakStep WSq := by
  intro Lu Lv Li hLu hLv hLi E hE0 A0 A1 hA0 hA1 h
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · -- W second
    obtain ⟨c, hc, α, β, hα, hβ, hαm, hβm, hEc, hW⟩ := WSq.frame h1 hA1 (hE0 1)
    obtain ⟨ε, hε, hεm, hεa⟩ := exists_aligned hLu hα
    have hal : ∀ s a, α s = ε a → a = s := fun s a e => (hεa a s e.symm).symm
    obtain ⟨t, ht, -, hok0⟩ := sideOK_mm hLu hLi hε hα hεm hαm hal hA0 (hE0 0) h0
    set d := codeOf ε α with hd
    have hcons := consT_spec (ζ1 := α) hε hβ
    rw [eqPat_aligned hal, hEc] at hcons
    obtain ⟨recs, hrecs⟩ := (hcov d c hc).1
    simp only [Bool.and_eq_true, List.all_eq_true] at hrecs
    obtain ⟨hchk, hsl⟩ := hrecs
    have hQ := slice_spec hsl (pinjB_eqPat hε hβ) hcons ht
    simp only [Bool.and_eq_true] at hQ
    obtain ⟨hv, hr⟩ := hQ
    rcases hW with hb | ⟨V, hx⟩
    · refine tri_frame hLu hLv hLi hE0 hA0 hA1 hε hα hβ hεm hαm hβm _ _ _ _ _ _ zero_le_one
        zero_le_one hok0 hb (fun _ _ => by rw [(kX_t1 _ _ _).1]; exact hv) (fun hl => ?_)
      rw [ldk_sMM, ldk_sWB] at hl; simp at hl
    · refine tri_frame hLu hLv hLi hE0 hA0 hA1 hε hα hβ hεm hαm hβm _ _ _ _ _ _ zero_le_one
        (by norm_num) hok0 hx (fun _ h => by rw [ldk_sWX] at h; simp at h) (fun _ => ?_)
      refine ⟨1, 1, one_pos, by rw [ldB_one _ _ (ldk_sMM _ _) (ldk_sWX _)]; norm_num,
        fun s0 hs => ?_⟩
      obtain ⟨g, hg, hsv⟩ := recs_spec hr hs
      exact ⟨g, hchk g hg, hsv⟩
  · -- W first
    obtain ⟨c, hc, α, β, hα, hβ, hαm, hβm, hEc, hW⟩ := WSq.frame h0 hA0 (hE0 0)
    obtain ⟨ε, hε, hεm, hεa⟩ := exists_aligned hLv hβ
    obtain ⟨t, ht, -, hok1⟩ := sideOK_mm hLi hLv hβ hε hβm hεm hεa hA1 (hE0 1) h1
    set d := codeOf β ε with hd
    have hcons := consT_spec (ζ1 := β) hα hε
    rw [eqPat_aligned hεa, hEc] at hcons
    obtain ⟨recs, hrecs⟩ := (hcov d c hc).2
    simp only [Bool.and_eq_true, List.all_eq_true] at hrecs
    obtain ⟨hchk, hsl⟩ := hrecs
    have hQ := slice_spec hsl (pinjB_eqPat hα hε) hcons ht
    simp only [Bool.and_eq_true] at hQ
    obtain ⟨hv, hr⟩ := hQ
    rcases hW with hb | ⟨V, hx⟩
    · refine tri_frame hLu hLv hLi hE0 hA0 hA1 hα hβ hε hαm hβm hεm _ _ _ _ _ _ zero_le_one
        zero_le_one hb hok1 (fun _ _ => by rw [(kX_t1 _ _ _).2]; exact hv) (fun hl => ?_)
      rw [ldk_sMM, ldk_sWB] at hl; simp at hl
    · refine tri_frame hLu hLv hLi hE0 hA0 hA1 hα hβ hε hαm hβm hεm _ _ _ _ _ _ (by norm_num)
        zero_le_one hx hok1 (fun h _ => by rw [ldk_sWX] at h; simp at h) (fun _ => ?_)
      refine ⟨1, 1, one_pos, by rw [ldB_one' _ _ (ldk_sWX _) (ldk_sMM _ _)]; norm_num,
        fun s0 hs => ?_⟩
      obtain ⟨g, hg, hsv⟩ := recs_spec hr hs
      exact ⟨g, hchk g hg, hsv⟩

end Outerplanar.Full
