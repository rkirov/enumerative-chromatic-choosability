/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.LongWDefs
import Outerplanar.Full.SqXSound

/-!
# Long faces with one W side: the small pairs, soundness (milestone M8)

* **`checkC_sound`** — a record that passes `checkC` (`Outerplanar/Full/LongWDefs.lean`) bounds
  the product over the root cells of any `F i ≥ ∑_z t1 · V z`, if the loaded values `V` have
  six-family product at least `B` on the child matchings of positive weight:
  `(Rn / Rd) · B · (3 d)⁶ ≤ ∏ F`. The proof is that of `checkX_sound`
  (`Outerplanar/Full/SqXSound.lean`): `gibbs_pow` with the masses read off the entry list;
* `servesC_spec`, `fcOf_cast`, `wpath_t1` — the composite weight is the path `K^p · W · K^q` of a
  W side in the frame of its W-square.

The certificate format is agy's pure-integer Gibbs format (2026-11-28 interactive session).
Formal statements new to this project; formalized by Claude.
-/

namespace Outerplanar.Full

open Finset

/-- **The middle side**: a cell marginal `∑_f μ_f · 1_{perms6 f}` gives the product of the child
six-family products. -/
theorem loadedC_prod (B : ℝ) (hB : 0 ≤ B) (mu : Fin 6 → ℕ) (V : Cell → ℝ)
    (hld : ∀ f, mu f ≠ 0 → B ≤ ∏ k, V (gp (perms6 f) k)) :
    B ^ musumM mu ≤ ∏ z : Cell, V z ^ tgtM mu z := by
  have e1 : ∀ z : Cell, V z ^ tgtM mu z
      = ∏ f : Fin 6, (if inFam (perms6 f) z = true then V z else 1) ^ mu f := by
    intro z
    rw [tgtM_eq, ← prod_pow_eq_pow_sum]
    refine prod_congr rfl fun f _ => ?_
    split_ifs <;> simp
  simp only [e1]
  rw [prod_comm, musumM_eq, ← prod_pow_eq_pow_sum]
  refine prod_le_prod₀ (fun f _ => pow_nonneg hB _) fun f _ => ?_
  rw [prod_pow, fam_prod f V]
  by_cases hf : mu f = 0
  · simp [hf]
  · exact pow_le_pow_left₀ hB (hld f hf) _

/-- The loaded paths of a record are its composite weights. -/
theorem sum_pathTC (g : CRec) (V : Cell → ℝ) (i : Fin 6) :
    ∑ y : Cells, (pathTC g i y : ℝ) * V (ycomp y 1)
      = ∑ z : Cell, (t1 g.p g.q g.wc (gp (perms6 g.s0) i).1 (gp (perms6 g.s0) i).2 z : ℝ) * V z := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single ((0, 0) : Cell)]
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun z _ => ?_
    rw [Finset.sum_eq_single ((0, 0) : Cell)]
    · simp [pathTC, ycomp]
    · intro b _ hb; simp [pathTC, hb]
    · simp
  · intro b _ hb
    refine sum_eq_zero fun y _ => ?_
    simp [pathTC, hb]
  · simp

/-- **Soundness of a small-pair record.** -/
theorem checkC_sound {g : CRec} (h : checkC g = true) (V : Cell → ℝ) (hV0 : ∀ c, 0 ≤ V c)
    (B : ℝ) (hB : 0 ≤ B) (hld : ∀ f, g.mu f ≠ 0 → B ≤ ∏ k, V (gp (perms6 f) k)) (F : Fin 6 → ℝ)
    (hF : ∀ i, ∑ z : Cell,
      (t1 g.p g.q g.wc (gp (perms6 g.s0) i).1 (gp (perms6 g.s0) i).2 z : ℝ) * V z ≤ F i) :
    (g.Rn : ℝ) / g.Rd * B * (kcC g : ℝ) ≤ ∏ i, F i := by
  set es := unpack g.cnt g.pk with hes
  have h' : checkEC g es = true := h
  simp only [checkEC, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at h'
  obtain ⟨⟨⟨⟨⟨hr, hRd⟩, hk⟩, hrow⟩, hmarg⟩, hbig⟩ := h'
  have hnd := keysOK_nodup hk
  set f : Fin 6 → Cells → ℕ := fun i y => fl es (i, y) with hf
  set w : Cells → ℝ := fun y => V (ycomp y 1) with hw
  have hw0 : ∀ y, 0 ≤ w y := fun y => hV0 _
  have hrowF : ∀ i, ∑ y, f i y = g.r := by
    intro i
    have := beq_iff_eq.mp (allFin6_spec hrow i)
    rw [lsum_eq] at this
    simp only [decide_eq_true_eq] at this
    rw [sum_row] at this
    exact this
  have hcol : musumM g.mu = g.r ∧ ∀ z,
      (∑ y : Cells, if ycomp y 1 = z then ∑ i, f i y else 0) = tgtM g.mu z := by
    simp only [margOKC, Bool.and_eq_true, beq_iff_eq] at hmarg
    refine ⟨hmarg.1, fun z => ?_⟩
    have := beq_iff_eq.mp (allCell_spec hmarg.2 z)
    rw [lsum_eq, sum_pair, sum_comm] at this
    rw [← this]
    refine sum_congr rfl fun y _ => ?_
    simp only [decide_eq_true_eq]
    split_ifs <;> simp [hf]
  have hP : B ^ g.r ≤ ∏ y, w y ^ (∑ i, f i y) := by
    rw [hw, fiber_prod V (fun y => ∑ i, f i y) 1]
    simp only [hcol.2]
    rw [← hcol.1]
    exact loadedC_prod B hB g.mu V hld
  have hNn : ∏ i, ∏ y, ((f i y : ℕ) : ℝ) ^ f i y = (prodNn es : ℝ) := by
    rw [← Fintype.prod_prod_type' (fun i y => ((fl es (i, y) : ℕ) : ℝ) ^ fl es (i, y))]
    rw [prod_fl es hnd (fun _ m => ((m : ℕ) : ℝ) ^ m) (fun _ => by simp)]
    simp [prodNn, Nat.cast_list_prod, List.map_map, Function.comp_def]
  have hTn : ∏ i, ∏ y, ((pathTC g i y : ℕ) : ℝ) ^ f i y = (prodTnC g es : ℝ) := by
    rw [← Fintype.prod_prod_type' (fun i y => ((pathTC g i y : ℕ) : ℝ) ^ fl es (i, y))]
    rw [prod_fl es hnd (fun x m => ((pathTC g x.1 x.2 : ℕ) : ℝ) ^ m) (fun _ => by simp)]
    simp [prodTnC, Nat.cast_list_prod, List.map_map, Function.comp_def]
  set X : ℝ := (g.Rn : ℝ) / g.Rd * B * (kcC g : ℝ) with hX
  have hX0 : 0 ≤ X := by positivity
  have hRdp : (0 : ℝ) < g.Rd := by exact_mod_cast hRd
  have hbig' : ((g.Rn : ℝ) ^ g.r * (kcC g : ℝ) ^ g.r * prodNn es)
      ≤ (g.Rd : ℝ) ^ g.r * (g.r : ℝ) ^ (6 * g.r) * prodTnC g es := by exact_mod_cast hbig
  have hnum : (∏ i, ∏ y, ((f i y : ℕ) : ℝ) ^ f i y) * X ^ g.r
      ≤ (g.r : ℝ) ^ (g.r * Fintype.card (Fin 6)) * (∏ i, ∏ y, ((pathTC g i y : ℕ) : ℝ) ^ f i y)
        * B ^ g.r := by
    rw [hNn, hTn, Fintype.card_fin]
    have hq : (0 : ℝ) ≤ B ^ g.r / (g.Rd : ℝ) ^ g.r := by positivity
    calc (prodNn es : ℝ) * X ^ g.r
        = ((g.Rn : ℝ) ^ g.r * (kcC g : ℝ) ^ g.r * prodNn es) * (B ^ g.r / (g.Rd : ℝ) ^ g.r) := by
          rw [hX, mul_pow, mul_pow, div_pow]; field_simp
      _ ≤ ((g.Rd : ℝ) ^ g.r * (g.r : ℝ) ^ (6 * g.r) * prodTnC g es)
            * (B ^ g.r / (g.Rd : ℝ) ^ g.r) := mul_le_mul_of_nonneg_right hbig' hq
      _ = _ := by rw [mul_comm g.r 6]; field_simp
  have key := gibbs_pow F w hw0 (pathTC g) f
    (fun i => by rw [hw, sum_pathTC]; exact hF i) g.r hrowF (B ^ g.r) (X ^ g.r) hP hnum
  have hF0 : 0 ≤ ∏ i, F i := by
    have : ∀ i, 0 ≤ F i := fun i => le_trans (sum_nonneg fun z _ =>
      mul_nonneg (Nat.cast_nonneg _) (hV0 z)) (hF i)
    exact prod_nonneg fun i _ => this i
  exact (pow_le_pow_iff_left₀ hX0 hF0 (Nat.pos_iff_ne_zero.mp hr)).mp key

theorem checkC_Rd {g : CRec} (h : checkC g = true) : 0 < g.Rd := by
  have h' : checkEC g (unpack g.cnt g.pk) = true := h
  simp only [checkEC, Bool.and_eq_true, decide_eq_true_eq] at h'
  exact h'.1.1.1.1.2

theorem servesC_spec {g : CRec} {p q : ℕ} {c : SqCode} {s0 : Fin 6}
    (h : servesC g p q c s0 = true) :
    g.p = p ∧ g.q = q ∧ g.wc = c ∧ g.s0 = s0 ∧ g.Rd ≤ g.Rn ∧ muCompat g.mu c.d1 = true := by
  simp only [servesC, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, sqEqB_spec h3, h4, h5, h6⟩

theorem c9slice_spec {recs : List CRec} {p q : ℕ} {cs : List SqCode} (h : c9Slice recs p q cs = true)
    {c : SqCode} (hc : c ∈ cs) (s0 : Fin 6) :
    bareC p q c s0 = true ∧ ∃ g : CRec, checkC g = true ∧ servesC g p q c s0 = true := by
  simp only [c9Slice, Bool.and_eq_true, List.all_eq_true] at h
  have h2 := allFin6_spec (h.2 c hc) s0
  simp only [Bool.and_eq_true, List.any_eq_true] at h2
  obtain ⟨hb, g, hg, hs⟩ := h2
  exact ⟨hb, g, h.1 g hg, hs⟩

/-! ### The composite weight on a face -/

theorem three_dvd_fc (n : ℕ) :
    (n % 2 = 0 → 3 ∣ 2 ^ (n + 1) + 1) ∧ (n % 2 ≠ 0 → 3 ∣ 2 ^ (n + 1) - 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => exact ⟨fun _ => by norm_num, fun h => absurd rfl h⟩
    | 1, _ => exact ⟨fun h => absurd h (by norm_num), fun _ => by norm_num⟩
    | n + 2, ih =>
      obtain ⟨i1, i2⟩ := ih n (by omega)
      have e : 2 ^ (n + 2 + 1) = 4 * 2 ^ (n + 1) := by ring
      have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨k, hk⟩ := i1 (by omega)
        exact ⟨4 * k - 1, by rw [e]; omega⟩
      · obtain ⟨k, hk⟩ := i2 (by omega)
        exact ⟨4 * k + 1, by rw [e]; omega⟩

/-- The face constant as a natural number. -/
theorem fcOf_cast (n : ℕ) : (fcOf n : ℝ) = faceConst3 n := by
  unfold fcOf faceConst3
  obtain ⟨d1, d2⟩ := three_dvd_fc n
  have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
  split_ifs with h
  · rw [Nat.cast_div (d1 h) (by norm_num)]
    have : (-1 : ℝ) ^ (n + 1) = -1 := by
      rw [pow_succ, (Nat.even_iff.mpr h).neg_one_pow]; norm_num
    rw [this]; push_cast; ring
  · rw [Nat.cast_div (d2 h) (by norm_num)]
    have : (-1 : ℝ) ^ (n + 1) = 1 := by
      rw [pow_succ, (Nat.odd_iff.mpr (by omega)).neg_one_pow]; norm_num
    rw [this, Nat.cast_sub hpos]; push_cast; ring

/-- The indicator of a pair of different colours. -/
noncomputable def eInd (E : BMat) (x y : Fin 3) : ℝ := if E x y = true then 0 else 1

theorem ite_eInd (E : BMat) (x y : Fin 3) (v : ℝ) :
    (if E x y = true then 0 else v) = eInd E x y * v := by
  unfold eInd; split_ifs <;> simp

/-- **The composite weight is the path `K^p · W · K^q`** of a W side in the frame of its
W-square. -/
theorem wpath_t1 (p q : ℕ) (c : SqCode) (X : Fin 3 → Fin 3 → ℝ) (A1 : ℝ) (a b : Fin 3) :
    wpath p q (fun x y => if c.E x y = true then 0 else wsum c X x y / (3 * A1)) a b
      = (∑ z : Cell, (t1 p q c a b z : ℝ) * (X z.1 z.2 / A1)) / 3 := by
  have ht : ∀ z : Cell, (t1 p q c a b z : ℝ) = ∑ x, ∑ y, eInd c.E x y *
      (kpow p a x * nbd c.d0 x z.1 * nbd c.d2 z.2 y * kpow q y b) := by
    intro z
    simp only [t1, t1x, Fin.sum_univ_three]
    push_cast [Nat.cast_ite, kN_cast]
    simp only [ite_eInd]
    ring
  simp only [ht, wpath, wsum, ite_eInd, Fintype.sum_prod_type, Fin.sum_univ_three]
  ring

end Outerplanar.Full
