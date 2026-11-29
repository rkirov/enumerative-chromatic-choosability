/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.SqXSound

/-!
# Composite records: from sides to records (milestone M7)

The interface between the faces of the steps out of W (agy, 2026-11-28 interactive session;
`ai_research_notes/OUTERPLANAR_FULL_3ECC_2026-11-28.md`, component C6) and the composite records
of `Outerplanar/Full/SqXDefs.lean`.

* `SideOK k G A V B` — what a real side of kind `k` gives in the indices of a frame: `G` its table,
  `A` its constant, `V` its loaded values, `B` their six-family bound. For an unloaded side the
  mode `md` is its tag (`1` = DX);
* `sideServes`, `servesX` — the record serves the sides (equal kinds, codes and W codes, a weaker
  mode, child matchings compatible with the loaded code); `side_of_serves`;
* **`xrec_face`** — a serving record bounds `∏ sqH G` on its root matching;
  **`xQ_face`** — the exact output of unloaded sides bounds `sqH G`;
* `autoCls_of_verdictX` — a verdict on an exact output gives D1, DX or S(3);
* `consT`, `consG` — what the patterns of three, resp. four, lists around a face force on the root
  pattern (`consT_spec`, `consG_spec`); `pinjs`, the 34 partial injections (`mem_pinjs`).

Formal statements new to this project; formalized by Claude.
-/

namespace Outerplanar.Full

open Finset

/-! ### Serving -/

/-- Equal W codes. -/
def sqEqB (c c' : SqCode) : Bool :=
  eq3 c.d0 c'.d0 && eq3 c.d1 c'.d1 && eq3 c.d2 c'.d2 && all9 fun a b => c.E a b == c'.E a b

theorem sqEqB_spec {c c' : SqCode} (h : sqEqB c c' = true) : c = c' := by
  simp only [sqEqB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  have hE : c.E = c'.E := funext fun a => funext fun b => by
    have := all9_spec h3 a b; simpa using this
  have e0 := eq3_spec h0
  have e1 := eq3_spec h1
  have e2 := eq3_spec h2
  cases c; cases c'
  simp only at hE e0 e1 e2
  subst e0 e1 e2 hE
  rfl

/-- The child weights are supported on matchings compatible with the code `d`. -/
def muCompat (m : Fin 6 → ℕ) (d : Fin 3 → Bool) : Bool :=
  allFin6 fun f => m f == 0 || compatB (perms6 f) (diagP d)

/-- **The record side `gs` serves the side `k`** with child weights `m`. -/
def sideServes (gs k : XSide) (m : Fin 6 → ℕ) : Bool :=
  decide (gs.kd = k.kd) &&
  (if k.kd = 0 then eq3 gs.cd k.cd && (decide (gs.md = 2) || decide (gs.md = k.md))
   else if k.kd = 1 then muCompat m k.cd
   else if k.kd = 2 then sqEqB gs.wc k.wc && muCompat m k.wc.d1
   else if k.kd = 3 then sqEqB gs.wc k.wc
   else true)

/-- **The record serves the sides `ks`** on the root matching `perms6 s0`, face constant `fc`, at
ratio at least `Rn / Rd`. -/
def servesX (g : XRec) (ks : Fin 3 → XSide) (fc : ℕ) (s0 : Fin 6) (Rn Rd : ℕ) : Bool :=
  (g.fc == fc) && decide (g.s0 = s0) && Nat.ble (Rn * g.Rd) (g.Rn * Rd) &&
    allFin3 fun j => sideServes (g.sd j) (ks j) (g.mu j)

/-! ### What a side gives -/

/-- **What a real side of kind `k` gives**, in the indices of a frame. -/
def SideOK (k : XSide) (G : Fin 3 → Fin 3 → ℝ) (A : ℝ) (V : Cell → ℝ) (B : ℝ) : Prop :=
  (∀ x y, 0 ≤ G x y) ∧ (∀ c, 0 ≤ V c) ∧
  (if k.kd = 0 then ∀ x y, A * (m12 (decide (k.md = 1)) k.cd x y : ℝ) / 12 ≤ G x y
   else if k.kd = 1 then (∀ c : Cell, V c = G c.1 c.2 / A) ∧
     ∀ σ, Compat σ (diagP k.cd) → B ≤ ∏ i, V (gp σ i)
   else if k.kd = 2 then (∀ x y, k.wc.E x y = false →
       A / 3 * ∑ s, ∑ t, (nbd k.wc.d0 x s : ℝ) * V (s, t) * nbd k.wc.d2 t y ≤ G x y) ∧
     ∀ σ, Compat σ (diagP k.wc.d1) → B ≤ ∏ i, V (gp σ i)
   else if k.kd = 3 then ∀ x y, k.wc.E x y = false → A / 3 * (wcnt k.wc x y : ℝ) ≤ G x y
   else ∀ x y, A * (if x = y then 1 else 0) ≤ G x y)

theorem compat_of_muCompat {m : Fin 6 → ℕ} {d : Fin 3 → Bool} (h : muCompat m d = true) (f : Fin 6)
    (hf : m f ≠ 0) : Compat (perms6 f) (diagP d) := by
  have h2 := allFin6_spec h f
  simp only [Bool.or_eq_true, beq_iff_eq] at h2
  exact ⟨perms6_inj _, compatB_spec (h2.resolve_left hf)⟩

theorem sclX_pos (k : XSide) : (0 : ℝ) < sclX k := by
  unfold sclX; split_ifs <;> norm_num

theorem wcntX_eq (c : SqCode) (a b : Fin 3) : wcntX c a b = wcnt c a b := by
  unfold wcntX wcnt; rw [cntX_eq]

theorem mm_le_m12' (md md' : Fin 3) (d : Fin 3 → Bool) (s u : Fin 3) (h : md = 2 ∨ md = md') :
    mm md d s u ≤ m12 (decide (md' = 1)) d s u := by
  refine mm_le_m12 md _ d s u ?_
  rcases h with h | rfl
  · exact Or.inl h
  · right; simp

/-! ### The kinds, unfolded -/

section kinds

variable {k : XSide} {x y : Fin 3} {c : Cell}

theorem sw_0 (h : k.kd = 0) : sw k x y c = if c = (0, 0) then mm k.md k.cd x y else 0 := by
  simp [sw, h]
theorem sw_1 (h : k.kd = 1) : sw k x y c = if c = (x, y) then 1 else 0 := by simp [sw, h]
theorem sw_2 (h : k.kd = 2) :
    sw k x y c = if k.wc.E x y = true then 0 else nbd k.wc.d0 x c.1 * nbd k.wc.d2 c.2 y := by
  simp [sw, h]
theorem sw_3 (h : k.kd = 3) :
    sw k x y c = if c = (0, 0) ∧ k.wc.E x y = false then wcntX k.wc x y else 0 := by
  simp [sw, h]
theorem sw_4 (h : k.kd = 4) : sw k x y c = if c = (0, 0) ∧ x = y then 1 else 0 := by
  simp [sw, h]

theorem kd_cases (k : XSide) : k.kd = 0 ∨ k.kd = 1 ∨ k.kd = 2 ∨ k.kd = 3 ∨ k.kd = 4 := by
  rcases k with ⟨kd, md, cd, wc⟩
  fin_cases kd <;> simp

end kinds

theorem sum_cell0 (F : Cell → ℝ) :
    ∑ c : Cell, (if c = (0, 0) then F c else 0) = F (0, 0) := by
  rw [Finset.sum_ite_eq']; simp

theorem sum_cell_eq (F : Cell → ℝ) (z : Cell) :
    ∑ c : Cell, (if c = z then F c else 0) = F z := by
  rw [Finset.sum_ite_eq']; simp

/-- **A serving record side gives the side condition of the record.** -/
theorem side_of_serves {gs k : XSide} {m : Fin 6 → ℕ} (hs : sideServes gs k m = true)
    {G : Fin 3 → Fin 3 → ℝ} {A : ℝ} (hA : 0 < A) {V : Cell → ℝ} {B : ℝ}
    (hok : SideOK k G A V B) :
    (∀ x y, A / sclX gs * ∑ c : Cell, (sw gs x y c : ℝ) * (if ldk gs = true then V c else 1)
      ≤ G x y) ∧ (ldk gs = true → ∀ f, m f ≠ 0 → B ≤ ∏ i, V (gp (perms6 f) i)) := by
  obtain ⟨hG0, hV0, hk⟩ := hok
  simp only [sideServes, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨hkd, hs⟩ := hs
  rcases kd_cases k with h | h | h | h | h
  · -- unloaded minimum
    have hg : gs.kd = 0 := hkd.trans h
    simp only [h, if_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hs hk
    obtain ⟨hcd, hmd⟩ := hs
    have hl : ldk gs = false := by simp [ldk, hg]
    have hsc : sclX gs = 12 := by simp [sclX, hg]
    refine ⟨fun x y => ?_, fun h' => by rw [hl] at h'; exact absurd h' (by decide)⟩
    simp only [hl, Bool.false_eq_true, if_false, mul_one, sw_0 hg, hsc]
    push_cast
    rw [sum_cell0 (fun c => (mm gs.md gs.cd x y : ℝ))]
    have e := mm_le_m12' gs.md k.md gs.cd x y hmd
    have e' : (mm gs.md gs.cd x y : ℝ) ≤ m12 (decide (k.md = 1)) gs.cd x y := by exact_mod_cast e
    have := hk x y
    rw [← eq3_spec hcd] at this
    calc A / 12 * (mm gs.md gs.cd x y : ℝ) ≤ A * (m12 (decide (k.md = 1)) gs.cd x y : ℝ) / 12 := by
          have := mul_le_mul_of_nonneg_left e' hA.le; linarith
      _ ≤ G x y := this
  · -- loaded
    have hg : gs.kd = 1 := hkd.trans h
    simp only [h, show (1 : Fin 5) ≠ 0 by decide, if_false, if_true] at hs hk
    have hl : ldk gs = true := by simp [ldk, hg]
    have hsc : sclX gs = 1 := by simp [sclX, hg]
    refine ⟨fun x y => ?_, fun _ f hf => hk.2 _ (compat_of_muCompat hs f hf)⟩
    simp only [hl, if_true, sw_1 hg, hsc, Nat.cast_one, div_one]
    have e : ∀ c : Cell, ((if c = (x, y) then 1 else 0 : ℕ) : ℝ) * V c
        = if c = (x, y) then V c else 0 := fun c => by split_ifs <;> simp
    simp only [e]
    rw [sum_cell_eq V (x, y), hk.1 (x, y)]
    field_simp
    exact le_rfl
  · -- W expanded
    have hg : gs.kd = 2 := hkd.trans h
    simp only [h, show (2 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 1 by decide, if_false,
      if_true, Bool.and_eq_true] at hs hk
    obtain ⟨hw, hmu⟩ := hs
    have hwc := sqEqB_spec hw
    have hl : ldk gs = true := by simp [ldk, hg]
    have hsc : sclX gs = 3 := by simp [sclX, hg]
    refine ⟨fun x y => ?_, fun _ f hf => hk.2 _ (compat_of_muCompat hmu f hf)⟩
    simp only [hl, if_true, sw_2 hg, hsc, hwc]
    by_cases hE : k.wc.E x y = true
    · simp only [hE, if_true, Nat.cast_zero, zero_mul, sum_const_zero, mul_zero]
      exact hG0 x y
    · have hE' : k.wc.E x y = false := by simpa using hE
      simp only [hE', Bool.false_eq_true, if_false]
      refine le_trans (le_of_eq ?_) (hk.1 x y hE')
      push_cast
      rw [Fintype.sum_prod_type]
      congr 1
      refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring
  · -- W bare
    have hg : gs.kd = 3 := hkd.trans h
    simp only [h, show (3 : Fin 5) ≠ 0 by decide, show (3 : Fin 5) ≠ 1 by decide,
      show (3 : Fin 5) ≠ 2 by decide, if_false, if_true] at hs hk
    have hwc := sqEqB_spec hs
    have hl : ldk gs = false := by simp [ldk, hg]
    have hsc : sclX gs = 3 := by simp [sclX, hg]
    refine ⟨fun x y => ?_, fun h' => by rw [hl] at h'; exact absurd h' (by decide)⟩
    simp only [hl, Bool.false_eq_true, if_false, mul_one, sw_3 hg, hsc, hwc]
    by_cases hE : k.wc.E x y = true
    · simp only [hE, Bool.true_eq_false, and_false, if_false, Nat.cast_zero, sum_const_zero,
        mul_zero]
      exact hG0 x y
    · have hE' : k.wc.E x y = false := by simpa using hE
      simp only [hE', and_true]
      push_cast
      rw [sum_cell0 (fun _ => (wcntX k.wc x y : ℝ)), wcntX_eq]
      exact hk x y hE'
  · -- identity
    have hg : gs.kd = 4 := hkd.trans h
    simp only [h, show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 1 by decide,
      show (4 : Fin 5) ≠ 2 by decide, show (4 : Fin 5) ≠ 3 by decide, if_false] at hk
    have hl : ldk gs = false := by simp [ldk, hg]
    have hsc : sclX gs = 1 := by simp [sclX, hg]
    refine ⟨fun x y => ?_, fun h' => by rw [hl] at h'; exact absurd h' (by decide)⟩
    simp only [hl, Bool.false_eq_true, if_false, mul_one, sw_4 hg, hsc, Nat.cast_one, div_one]
    have e : ∀ c : Cell, ((if c = (0, 0) ∧ x = y then 1 else 0 : ℕ) : ℝ)
        = if c = (0, 0) then (if x = y then 1 else 0) else 0 := fun c => by
      by_cases h1 : c = (0, 0) <;> by_cases h2 : x = y <;> simp [h1, h2]
    simp only [e]
    rw [sum_cell0 (fun _ => (if x = y then (1 : ℝ) else 0))]
    exact hk x y

theorem ldk_of_serves {gs k : XSide} {m : Fin 6 → ℕ} (hs : sideServes gs k m = true) :
    ldk gs = ldk k := by
  simp only [sideServes, Bool.and_eq_true, decide_eq_true_eq] at hs
  simp [ldk, hs.1]

theorem servesX_spec {g : XRec} {ks : Fin 3 → XSide} {fc : ℕ} {s0 : Fin 6} {Rn Rd : ℕ}
    (h : servesX g ks fc s0 Rn Rd = true) :
    g.fc = fc ∧ g.s0 = s0 ∧ Rn * g.Rd ≤ g.Rn * Rd ∧ ∀ j, sideServes (g.sd j) (ks j) (g.mu j) = true := by
  simp only [servesX, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Nat.ble_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, allFin3_spec h.2⟩

theorem checkX_Rd {g : XRec} (h : checkX g = true) : 0 < g.Rd := by
  have h' : checkEX g (unpack g.cnt g.pk) = true := h
  simp only [checkEX, Bool.and_eq_true, decide_eq_true_eq] at h'
  exact h'.1.1.1.1.2

/-- **A serving record bounds the composite** on its root matching. -/
theorem xrec_face {g : XRec} (hg : checkX g = true) {ks : Fin 3 → XSide} {fc : ℕ} {s0 : Fin 6}
    {Rn Rd : ℕ} (hsv : servesX g ks fc s0 Rn Rd = true) (hRd : 0 < Rd)
    (G : Fin 3 → Fin 3 → Fin 3 → ℝ) (A : Fin 3 → ℝ) (hA : ∀ j, 0 < A j) (V : Fin 3 → Cell → ℝ)
    (B : Fin 3 → ℝ) (hB : ∀ j, 0 ≤ B j) (hok : ∀ j, SideOK (ks j) (G j) (A j) (V j) (B j)) :
    (Rn : ℝ) / Rd * (∏ j, if ldk (ks j) = true then B j else 1) * ((fc : ℝ) * ∏ j, A j) ^ 6 ≤
      ∏ k, sqH G (gp (perms6 s0) k).1 (gp (perms6 s0) k).2 := by
  obtain ⟨hfc, hs0, hR, hsd⟩ := servesX_spec hsv
  have hside := fun j => side_of_serves (hsd j) (hA j) (hok j)
  have hl : ∀ j, ldk (g.sd j) = ldk (ks j) := fun j => ldk_of_serves (hsd j)
  set c : Fin 3 → ℝ := fun j => (sclX (g.sd j) : ℝ) / A j with hc
  have hc0 : ∀ j, 0 < c j := fun j => div_pos (sclX_pos _) (hA j)
  set H : Fin 3 → Fin 3 → Fin 3 → ℝ := fun j x y => c j * G j x y with hH
  have hG0 : ∀ j x y, 0 ≤ G j x y := fun j => (hok j).1
  have key := checkX_sound (H := H) (V := V) hg B (fun j x y => mul_nonneg (hc0 j).le (hG0 j x y))
    (fun j => (hok j).2.1) hB
    (fun j x y => by
      have e := (hside j).1 x y
      have hAj := hA j
      have hs := sclX_pos (g.sd j)
      show _ ≤ c j * G j x y
      unfold wl
      set Sm := ∑ c : Cell, (sw (g.sd j) x y c : ℝ) * (if ldk (g.sd j) = true then V j c else 1)
      calc Sm = (sclX (g.sd j) : ℝ) / A j * (A j / sclX (g.sd j) * Sm) := by field_simp
        _ ≤ (sclX (g.sd j) : ℝ) / A j * G j x y := mul_le_mul_of_nonneg_left e (by positivity))
    (fun j hj f hf => (hside j).2 hj f hf)
  have eH : ∀ a b, sqH H a b = (c 0 * c 1 * c 2) * sqH G a b := fun a b => by
    simp only [sqH, hH, mul_sum]
    refine sum_congr rfl fun s _ => sum_congr rfl fun u _ => by ring
  simp only [eH, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at key
  have hC : 0 < c 0 ^ 6 * c 1 ^ 6 * c 2 ^ 6 := by
    have := hc0 0; have := hc0 1; have := hc0 2; positivity
  rw [hs0] at key
  refine le_of_mul_le_mul_left (a := c 0 ^ 6 * c 1 ^ 6 * c 2 ^ 6) ?_ hC
  refine le_trans ?_ key
  have hg0 : 0 < g.Rd := checkX_Rd hg
  have hRr : (Rn : ℝ) / Rd ≤ (g.Rn : ℝ) / g.Rd := by
    rw [div_le_div_iff₀ (by exact_mod_cast hRd) (by exact_mod_cast hg0)]
    exact_mod_cast hR
  have hB' : (∏ j, if ldk (ks j) = true then B j else 1) = ∏ j, if ldk (g.sd j) = true then B j else 1 :=
    prod_congr rfl fun j _ => by rw [hl j]
  rw [hB']
  have hBp : 0 ≤ ∏ j, if ldk (g.sd j) = true then B j else 1 :=
    prod_nonneg fun j _ => by split_ifs; exacts [hB j, zero_le_one]
  have hkc : (kcX g : ℝ) = ((fc : ℝ) * ((sclX (g.sd 0) : ℝ) * sclX (g.sd 1) * sclX (g.sd 2))) ^ 6 := by
    simp [kcX, hfc]
  rw [hkc]
  have e1 : c 0 ^ 6 * c 1 ^ 6 * c 2 ^ 6 * ((Rn : ℝ) / Rd * (∏ j, if ldk (g.sd j) = true then B j else 1)
      * ((fc : ℝ) * ∏ j, A j) ^ 6) = (Rn : ℝ) / Rd * (∏ j, if ldk (g.sd j) = true then B j else 1) *
      ((fc : ℝ) * ((sclX (g.sd 0) : ℝ) * sclX (g.sd 1) * sclX (g.sd 2))) ^ 6 := by
    simp only [hc, Fin.prod_univ_three]
    have h0 := (hA 0).ne'; have h1 := (hA 1).ne'; have h2 := (hA 2).ne'
    field_simp
  rw [e1]
  have hP : (0 : ℝ) ≤ ((fc : ℝ) * ((sclX (g.sd 0) : ℝ) * sclX (g.sd 1) * sclX (g.sd 2))) ^ 6 := by
    positivity
  gcongr

/-- **The exact output of unloaded sides** bounds the composite. -/
theorem xQ_face {ks : Fin 3 → XSide} (hk : ∀ j, ldk (ks j) = false)
    (G : Fin 3 → Fin 3 → Fin 3 → ℝ) (A : Fin 3 → ℝ) (hA : ∀ j, 0 < A j) (V : Fin 3 → Cell → ℝ)
    (B : Fin 3 → ℝ) (hok : ∀ j, SideOK (ks j) (G j) (A j) (V j) (B j)) (a b : Fin 3) :
    (∏ j, A j) / ((sclX (ks 0) : ℝ) * sclX (ks 1) * sclX (ks 2)) * (xQ (ks 0) (ks 1) (ks 2) a b : ℝ)
      ≤ sqH G a b := by
  have hs : ∀ j, sideServes (ks j) (ks j) (fun _ => 0) = true := by
    intro j
    simp only [sideServes, decide_true, Bool.true_and]
    rcases kd_cases (ks j) with h | h | h | h | h
    · simp [h, eq3]
    · have := hk j; simp [ldk, h] at this
    · have := hk j; simp [ldk, h] at this
    · simp only [h]; simp [sqEqB, eq3, all9]
    · simp [h]
  have hside := fun j => (side_of_serves (hs j) (hA j) (hok j)).1
  set c : Fin 3 → ℝ := fun j => (sclX (ks j) : ℝ) / A j with hc
  have hc0 : ∀ j, 0 < c j := fun j => div_pos (sclX_pos _) (hA j)
  have hG0 : ∀ j x y, 0 ≤ G j x y := fun j => (hok j).1
  have hle : ∀ j x y, (sw (ks j) x y (0, 0) : ℝ) ≤ c j * G j x y := by
    intro j x y
    have e := hside j x y
    simp only [hk j, Bool.false_eq_true, if_false, mul_one] at e
    have hsub : (sw (ks j) x y (0, 0) : ℝ) ≤ ∑ c' : Cell, (sw (ks j) x y c' : ℝ) :=
      single_le_sum (f := fun c' : Cell => (sw (ks j) x y c' : ℝ)) (fun _ _ => Nat.cast_nonneg _)
        (mem_univ _)
    have hAj := hA j
    have hs := sclX_pos (ks j)
    simp only [hc]
    rw [div_mul_eq_mul_div, le_div_iff₀ hAj]
    rw [div_mul_eq_mul_div, div_le_iff₀ hs] at e
    nlinarith
  have key := xQ_le (H := fun j x y => c j * G j x y)
    (fun j x y => mul_nonneg (hc0 j).le (hG0 j x y)) (hle 0) (hle 1) (hle 2) a b
  have eH : sqH (fun j x y => c j * G j x y) a b = (c 0 * c 1 * c 2) * sqH G a b := by
    simp only [sqH, mul_sum]
    refine sum_congr rfl fun s _ => sum_congr rfl fun u _ => by ring
  rw [eH] at key
  have hC : 0 < c 0 * c 1 * c 2 := by
    have := hc0 0; have := hc0 1; have := hc0 2; positivity
  have e2 : (∏ j, A j) / ((sclX (ks 0) : ℝ) * sclX (ks 1) * sclX (ks 2)) = 1 / (c 0 * c 1 * c 2) := by
    simp only [hc, Fin.prod_univ_three]
    have h0 := (hA 0).ne'; have h1 := (hA 1).ne'; have h2 := (hA 2).ne'
    have := sclX_pos (ks 0); have := sclX_pos (ks 1); have := sclX_pos (ks 2)
    field_simp
  rw [e2, one_div_mul_eq_div, div_le_iff₀ hC]
  linarith

/-! ### Verdicts -/

theorem verdictX_S3 {E : BMat} {C : Fin 3 → Fin 3 → ℕ} {K : ℕ}
    (h : ((!compatB (perms6 0) E || Nat.ble (3 * K ^ 6) (prod6 C (perms6 0))) &&
   (!compatB (perms6 1) E || Nat.ble (3 * K ^ 6) (prod6 C (perms6 1))) &&
   (!compatB (perms6 2) E || Nat.ble (3 * K ^ 6) (prod6 C (perms6 2))) &&
   (!compatB (perms6 3) E || Nat.ble (3 * K ^ 6) (prod6 C (perms6 3))) &&
   (!compatB (perms6 4) E || Nat.ble (3 * K ^ 6) (prod6 C (perms6 4))) &&
   (!compatB (perms6 5) E || Nat.ble (3 * K ^ 6) (prod6 C (perms6 5)))) = true) (j : Fin 6)
    (hj : compatB (perms6 j) E = true) : 3 * K ^ 6 ≤ prod6 C (perms6 j) := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  rcases j with ⟨_ | _ | _ | _ | _ | _ | n, hn⟩
  · have hj' : compatB (perms6 0) E = true := hj
    rw [hj'] at h0; simpa using h0
  · have hj' : compatB (perms6 1) E = true := hj
    rw [hj'] at h1; simpa using h1
  · have hj' : compatB (perms6 2) E = true := hj
    rw [hj'] at h2; simpa using h2
  · have hj' : compatB (perms6 3) E = true := hj
    rw [hj'] at h3; simpa using h3
  · have hj' : compatB (perms6 4) E = true := hj
    rw [hj'] at h4; simpa using h4
  · have hj' : compatB (perms6 5) E = true := hj
    rw [hj'] at h5; simpa using h5
  · omega

theorem compatB_of_compat {σ : Fin 3 → Fin 3} {E : BMat} (h : Compat σ E) : compatB σ E = true :=
  all9_intro fun c d => by
    cases hcd : E c d
    · rfl
    · simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq]
      exact h.2 c d hcd

/-- **A verdict on an exact output gives D1, DX or S(3).** The output `F` dominates
`(Aout / K) · C` in the indices `α`, `β`. -/
theorem autoCls_of_verdictX {Wk : Finset ℕ → Finset ℕ → (ℕ → ℕ → ℝ) → ℝ → Prop} {S T : Finset ℕ}
    (hS : S.card = 3) (hT : T.card = 3) {α β : Fin 3 → ℕ} (hα : Function.Injective α)
    (hβ : Function.Injective β) (hαm : ∀ a, α a ∈ S) (hβm : ∀ b, β b ∈ T) {F : ℕ → ℕ → ℝ}
    {Aout : ℝ} (hAo : 0 < Aout) {C : Fin 3 → Fin 3 → ℕ} {K : ℕ} (hK : 0 < K)
    (hlow : ∀ a b, Aout / K * (C a b : ℝ) ≤ F (α a) (β b))
    (hv : verdictX (eqPat α β) C K = true) : AutoCls Wk S T F Aout := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  unfold verdictX at hv
  simp only [Bool.or_eq_true] at hv
  rcases hv with (hd | hx) | hh
  · left
    refine dominant_of_idx hS hT hα hβ hαm hβm fun a b hab => ?_
    have := all9_spec hd a b
    rw [hab, Bool.false_or, Nat.ble_eq] at this
    have h5 : (K : ℝ) ≤ C a b := by exact_mod_cast this
    calc Aout = Aout / K * K := by field_simp
      _ ≤ Aout / K * C a b := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ ≤ _ := hlow a b
  · right; left
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    obtain ⟨hn, hc⟩ := hx
    refine domX_of_idx hS hT hα hβ hαm hβm ⟨by rw [card_filter_eq_nTrue]; exact hn,
      fun a b hab => ?_⟩
    have := all9_spec hc a b
    rw [hab, Bool.false_or, Nat.ble_eq] at this
    have h5 : (K : ℝ) * dx12 (eqPat α β) a b ≤ 12 * C a b := by exact_mod_cast this
    rw [dx12_eq] at h5
    calc Aout * dxIdx (eqPat α β) a b = Aout / K * ((K : ℝ) * (12 * dxIdx (eqPat α β) a b)) / 12 := by
          field_simp
      _ ≤ Aout / K * (12 * C a b) / 12 := by gcongr
      _ = Aout / K * C a b := by ring
      _ ≤ _ := hlow a b
  · right; right; right
    refine hexB_of_idx hS hT hα hβ hαm hβm fun σ hσ => ?_
    obtain ⟨j, rfl⟩ := exists_perms6 σ hσ.1
    have hpr : 3 * K ^ 6 ≤ prod6 C (perms6 j) := verdictX_S3 hh j (compatB_of_compat hσ)
    rw [prod6_eq] at hpr
    have hpr' : (3 * (K : ℝ) ^ 6) ≤ ∏ k, (C (gp (perms6 j) k).1 (gp (perms6 j) k).2 : ℝ) := by
      exact_mod_cast hpr
    calc 3 * Aout ^ 6 = (Aout / K) ^ 6 * (3 * (K : ℝ) ^ 6) := by field_simp
      _ ≤ (Aout / K) ^ 6 * ∏ k, (C (gp (perms6 j) k).1 (gp (perms6 j) k).2 : ℝ) :=
          mul_le_mul_of_nonneg_left hpr' (by positivity)
      _ = ∏ k, Aout / K * (C (gp (perms6 j) k).1 (gp (perms6 j) k).2 : ℝ) := by
          rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
      _ ≤ _ := prod_le_prod₀ (fun k _ => by positivity) fun k _ => hlow _ _

/-! ### Root patterns -/

/-- A partial injection. -/
def pinjB (E : BMat) : Bool :=
  all9 fun a b => !(E a b && E a (b + 1)) && !(E a b && E (a + 1) b)

/-- Any of three. -/
def any3 (p : Fin 3 → Bool) : Bool := p 0 || p 1 || p 2

/-- **What three lists around a triangle force on the root pattern**: the root pattern `E` is a
partial injection, and of the three equalities around a triangle never exactly two hold. -/
def consT (P0 P1 E : BMat) : Bool :=
  pinjB E && all9 fun a b =>
    (!any3 (fun g => P0 a g && P1 g b) || E a b) &&
    (!E a b || allFin3 fun g => (!P0 a g || P1 g b) && (!P1 g b || P0 a g))

/-- **What four lists around a square force on the root pattern**: the root pattern `E` is a
partial injection, and of the four equalities around a square never exactly three hold. -/
def consG (P0 P1 P2 E : BMat) : Bool :=
  pinjB E && all9 fun a b =>
    (all9 (fun s u => !(P0 a s && P1 s u && P2 u b)) || E a b) &&
    (!E a b || all9 fun s u => (!(P0 a s && P1 s u) || P2 u b) && (!(P0 a s && P2 u b) || P1 s u) &&
      (!(P1 s u && P2 u b) || P0 a s))

theorem allFin3_intro {p : Fin 3 → Bool} (h : ∀ j, p j = true) : allFin3 p = true := by
  simp [allFin3, h]

theorem pinjB_eqPat {α β : Fin 3 → ℕ} (hα : Function.Injective α) (hβ : Function.Injective β) :
    pinjB (eqPat α β) = true := by
  have hne1 : ∀ b : Fin 3, b ≠ b + 1 := by decide
  have key : ∀ x y z : Bool, (x = true → y = true → False) → (x = true → z = true → False) →
      (!(x && y) && !(x && z)) = true := by decide
  refine all9_intro fun a b => key _ _ _ (fun h1 h2 => hne1 b ?_) (fun h1 h2 => hne1 a ?_)
  · simp only [eqPat, decide_eq_true_eq] at h1 h2; exact hβ (h1.symm.trans h2)
  · simp only [eqPat, decide_eq_true_eq] at h1 h2; exact hα (h1.trans h2.symm)

theorem consT_spec {ζ0 ζ1 ζ2 : Fin 3 → ℕ} (h0 : Function.Injective ζ0)
    (h2 : Function.Injective ζ2) :
    consT (eqPat ζ0 ζ1) (eqPat ζ1 ζ2) (eqPat ζ0 ζ2) = true := by
  unfold consT
  rw [pinjB_eqPat h0 h2, Bool.true_and]
  refine all9_intro fun a b => ?_
  have t1 : ∀ g, eqPat ζ0 ζ1 a g = true → eqPat ζ1 ζ2 g b = true → eqPat ζ0 ζ2 a b = true :=
    fun g => by simp only [eqPat, decide_eq_true_eq]; exact fun e1 e2 => e1.trans e2
  have t2 : ∀ g, eqPat ζ0 ζ2 a b = true → eqPat ζ0 ζ1 a g = true → eqPat ζ1 ζ2 g b = true :=
    fun g => by simp only [eqPat, decide_eq_true_eq]; exact fun e1 e2 => e2.symm.trans e1
  have t3 : ∀ g, eqPat ζ0 ζ2 a b = true → eqPat ζ1 ζ2 g b = true → eqPat ζ0 ζ1 a g = true :=
    fun g => by simp only [eqPat, decide_eq_true_eq]; exact fun e1 e2 => e1.trans e2.symm
  cases hE : eqPat ζ0 ζ2 a b
  · have k : ∀ x y : Bool, (x = true → y = true → false = true) → (x && y) = false := by decide
    simp only [Bool.or_false, Bool.not_false, Bool.true_or, Bool.and_true, Bool.not_eq_true']
    simp only [any3, k _ _ (fun e1 e2 => hE ▸ t1 _ e1 e2), Bool.or_self]
  · simp only [Bool.or_true, Bool.true_and, Bool.not_true, Bool.false_or]
    have k : ∀ x y : Bool, (x = true → y = true) → (y = true → x = true) →
        ((!x || y) && (!y || x)) = true := by decide
    exact allFin3_intro fun g => k _ _ (t2 g hE) (t3 g hE)

theorem consG_spec {ζ0 ζ1 ζ2 ζ3 : Fin 3 → ℕ} (h0 : Function.Injective ζ0)
    (h3 : Function.Injective ζ3) :
    consG (eqPat ζ0 ζ1) (eqPat ζ1 ζ2) (eqPat ζ2 ζ3) (eqPat ζ0 ζ3) = true := by
  unfold consG
  rw [pinjB_eqPat h0 h3, Bool.true_and]
  refine all9_intro fun a b => ?_
  have t : ∀ s u, (eqPat ζ0 ζ1 a s = true → eqPat ζ1 ζ2 s u = true → eqPat ζ2 ζ3 u b = true →
      eqPat ζ0 ζ3 a b = true) ∧ (eqPat ζ0 ζ3 a b = true → eqPat ζ0 ζ1 a s = true →
      eqPat ζ1 ζ2 s u = true → eqPat ζ2 ζ3 u b = true) ∧ (eqPat ζ0 ζ3 a b = true →
      eqPat ζ0 ζ1 a s = true → eqPat ζ2 ζ3 u b = true → eqPat ζ1 ζ2 s u = true) ∧
      (eqPat ζ0 ζ3 a b = true → eqPat ζ1 ζ2 s u = true → eqPat ζ2 ζ3 u b = true →
      eqPat ζ0 ζ1 a s = true) := fun s u => by
    simp only [eqPat, decide_eq_true_eq]
    exact ⟨fun e1 e2 e3 => e1.trans (e2.trans e3), fun e e1 e2 => (e2.symm.trans e1.symm).trans e,
      fun e e1 e3 => (e1.symm.trans e).trans e3.symm, fun e e2 e3 => e.trans (e2.trans e3).symm⟩
  cases hE : eqPat ζ0 ζ3 a b
  · have k : ∀ x y z : Bool, (x = true → y = true → z = true → false = true) →
        (!(x && y && z)) = true := by decide
    simp only [Bool.or_false, Bool.not_false, Bool.true_or, Bool.and_true]
    have := all9_intro fun s u => k _ _ _ (fun e1 e2 e3 => hE ▸ (t s u).1 e1 e2 e3)
    simpa using this
  · simp only [Bool.or_true, Bool.true_and, Bool.not_true, Bool.false_or]
    have k : ∀ x y z : Bool, (x = true → y = true → z = true) → (x = true → z = true → y = true) →
        (y = true → z = true → x = true) →
        ((!(x && y) || z) && (!(x && z) || y) && (!(y && z) || x)) = true := by decide
    exact all9_intro fun s u => k _ _ _ ((t s u).2.1 hE) ((t s u).2.2.1 hE) ((t s u).2.2.2 hE)

/-- The 34 partial injections of `Fin 3`. -/
def pinjs : List BMat :=
  ((List.range 512).map fun n => mkB (n.testBit 0) (n.testBit 1) (n.testBit 2) (n.testBit 3)
    (n.testBit 4) (n.testBit 5) (n.testBit 6) (n.testBit 7) (n.testBit 8)).filter pinjB

/-- Equal patterns. -/
def eqBM (E E' : BMat) : Bool := all9 fun a b => E a b == E' a b

theorem eqBM_spec {E E' : BMat} (h : eqBM E E' = true) : E = E' :=
  funext fun a => funext fun b => by have := all9_spec h a b; simpa using this

theorem pinjs_complete : allBMat (fun E => !pinjB E || pinjs.any (eqBM E)) = true := by
  decide +kernel

theorem mem_pinjs {E : BMat} (h : pinjB E = true) : E ∈ pinjs := by
  have := allBMat_spec pinjs_complete E
  rw [h, Bool.not_true, Bool.false_or, List.any_eq_true] at this
  obtain ⟨E', hE', he⟩ := this
  rwa [eqBM_spec he]

end Outerplanar.Full
