/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.SqXDefs

/-!
# Composite records: soundness (milestone M7)

**`checkX_sound`**: a composite record that passes `checkX` (`Outerplanar/Full/SqXDefs.lean`)
bounds the output `sqH H` of a three-sided path whose (scaled) side tables `H j` dominate the side
weights: `∑_c sw (sd j) x y c · V j c ≤ H j x y` with `V j` the loaded values on loaded kinds and
`1` on the others, and the loaded values have product at least `B j` on every child matching of
positive weight. Then

  `(Rn / Rd) · ∏_{loaded} B j · kcX ≤ ∏_k sqH H (root cell k)`.

The proof is that of `checkG_sound` (`Outerplanar/Full/SqGSound.lean`): `gibbs_pow` with the masses
read off the entry list. **`xQ_le`**: the exact output of a composite without loaded sides is below
`sqH H`.

The certificate format is agy's pure-integer Gibbs format (2026-11-28 interactive session). Formal
statements new to this project; formalized by Claude.
-/

namespace Outerplanar.Full

open Finset

/-- The loaded value of side `j` at the cell `c`: `V j c` on loaded kinds, `1` otherwise. -/
noncomputable def wl (g : XRec) (V : Fin 3 → Cell → ℝ) (j : Fin 3) (c : Cell) : ℝ :=
  if ldk (g.sd j) = true then V j c else 1

theorem tgtM_eq (m : Fin 6 → ℕ) (c : Cell) :
    tgtM m c = ∑ f : Fin 6, m f * (if inFam (perms6 f) c = true then 1 else 0) := by
  simp only [tgtM, b2n, Fin.sum_univ_six]

theorem musumM_eq (m : Fin 6 → ℕ) : musumM m = ∑ f : Fin 6, m f := by
  simp only [musumM, Fin.sum_univ_six]

theorem sum_cells3 (f g h : Cell → ℝ) :
    ∑ y : Cells, f y.1 * g y.2.1 * h y.2.2 = (∑ c, f c) * (∑ c, g c) * (∑ c, h c) := by
  have e1 : ∑ y : Cells, f y.1 * g y.2.1 * h y.2.2
      = ∑ a : Cell, ∑ p : Cell × Cell, f a * g p.1 * h p.2 :=
    Fintype.sum_prod_type (fun y : Cells => f y.1 * g y.2.1 * h y.2.2)
  have e2 : ∀ a : Cell, ∑ p : Cell × Cell, f a * g p.1 * h p.2
      = ∑ b : Cell, ∑ c : Cell, f a * g b * h c := fun a =>
    Fintype.sum_prod_type (fun p : Cell × Cell => f a * g p.1 * h p.2)
  rw [e1, Finset.sum_congr rfl fun a _ => e2 a, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_comm

section sound

variable {g : XRec} {H : Fin 3 → Fin 3 → Fin 3 → ℝ} {V : Fin 3 → Cell → ℝ}

theorem wl_nonneg (hV0 : ∀ j c, 0 ≤ V j c) (j : Fin 3) (c : Cell) : 0 ≤ wl g V j c := by
  unfold wl; split_ifs; exacts [hV0 _ _, zero_le_one]

theorem pathX_cast (a b : Fin 3) (y : Cells) :
    (pathX g a b y : ℝ) = ∑ s, ∑ u, (sw (g.sd 0) a s y.1 : ℝ) * sw (g.sd 1) s u y.2.1 *
      sw (g.sd 2) u b y.2.2 := by
  simp only [pathX, Fin.sum_univ_three]; push_cast; ring

/-- **The paths through a root cell.** -/
theorem pathX_le (hV0 : ∀ j c, 0 ≤ V j c)
    (hside : ∀ j x y, ∑ c : Cell, (sw (g.sd j) x y c : ℝ) * wl g V j c ≤ H j x y) (a b : Fin 3) :
    ∑ y : Cells, (pathX g a b y : ℝ) * ∏ j, wl g V j (ycomp y j) ≤ sqH H a b := by
  have e : ∀ y : Cells, (pathX g a b y : ℝ) * ∏ j, wl g V j (ycomp y j)
      = ∑ s, ∑ u, ((sw (g.sd 0) a s y.1 : ℝ) * wl g V 0 y.1) *
          ((sw (g.sd 1) s u y.2.1 : ℝ) * wl g V 1 y.2.1) *
          ((sw (g.sd 2) u b y.2.2 : ℝ) * wl g V 2 y.2.2) := by
    intro y
    rw [pathX_cast, sum_mul, Fin.prod_univ_three]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun u _ => ?_
    simp only [ycomp]
    norm_num
    ring
  simp only [e]
  rw [sum_comm]
  unfold sqH
  refine sum_le_sum fun s _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun u _ => ?_
  rw [sum_cells3 (fun c => (sw (g.sd 0) a s c : ℝ) * wl g V 0 c)
    (fun c => (sw (g.sd 1) s u c : ℝ) * wl g V 1 c) (fun c => (sw (g.sd 2) u b c : ℝ) * wl g V 2 c)]
  have n : ∀ j x y, 0 ≤ ∑ c : Cell, (sw (g.sd j) x y c : ℝ) * wl g V j c := fun j x y =>
    sum_nonneg fun c _ => mul_nonneg (Nat.cast_nonneg _) (wl_nonneg hV0 _ _)
  exact mul_le_mul (mul_le_mul (hside 0 a s) (hside 1 s u) (n 1 s u) ((n 0 a s).trans (hside 0 a s)))
    (hside 2 u b) (n 2 u b) (mul_nonneg ((n 0 a s).trans (hside 0 a s)) ((n 1 s u).trans (hside 1 s u)))

/-- **A loaded side**: a cell marginal `∑_f μ_f · 1_{perms6 f}` gives the product of the child
six-family products. -/
theorem loadedX_prod (Bj : ℝ) (hB : 0 ≤ Bj) (j : Fin 3) (hj : ldk (g.sd j) = true)
    (hld : ∀ f, g.mu j f ≠ 0 → Bj ≤ ∏ k, V j (gp (perms6 f) k)) :
    Bj ^ musumM (g.mu j) ≤ ∏ z : Cell, wl g V j z ^ tgtM (g.mu j) z := by
  have e1 : ∀ z : Cell, wl g V j z ^ tgtM (g.mu j) z
      = ∏ f : Fin 6, (if inFam (perms6 f) z = true then V j z else 1) ^ g.mu j f := by
    intro z
    rw [tgtM_eq, ← prod_pow_eq_pow_sum]
    refine prod_congr rfl fun f _ => ?_
    simp only [wl, hj, if_true]
    split_ifs <;> simp [mul_comm]
  simp only [e1]
  rw [prod_comm, musumM_eq, ← prod_pow_eq_pow_sum]
  refine prod_le_prod₀ (fun f _ => pow_nonneg hB _) fun f _ => ?_
  rw [prod_pow, fam_prod f (fun c => V j c)]
  by_cases hf : g.mu j f = 0
  · simp [hf]
  · exact pow_le_pow_left₀ hB (hld f hf) _

/-- **Soundness of a composite record.** -/
theorem checkX_sound (h : checkX g = true) (B : Fin 3 → ℝ) (hH0 : ∀ j s u, 0 ≤ H j s u)
    (hV0 : ∀ j c, 0 ≤ V j c) (hB : ∀ j, 0 ≤ B j)
    (hside : ∀ j x y, ∑ c : Cell, (sw (g.sd j) x y c : ℝ) * wl g V j c ≤ H j x y)
    (hld : ∀ j, ldk (g.sd j) = true → ∀ f, g.mu j f ≠ 0 → B j ≤ ∏ k, V j (gp (perms6 f) k)) :
    (g.Rn : ℝ) / g.Rd * (∏ j, if ldk (g.sd j) = true then B j else 1) * (kcX g : ℝ) ≤
      ∏ k, sqH H (gp (perms6 g.s0) k).1 (gp (perms6 g.s0) k).2 := by
  set es := unpack g.cnt g.pk with hes
  have h' : checkEX g es = true := h
  simp only [checkEX, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at h'
  obtain ⟨⟨⟨⟨⟨hr, hRd⟩, hk⟩, hrow⟩, hmarg⟩, hbig⟩ := h'
  have hnd := keysOK_nodup hk
  set B' : ℝ := ∏ j, if ldk (g.sd j) = true then B j else 1 with hB'
  have hB'0 : 0 ≤ B' := prod_nonneg fun j _ => by split_ifs; exacts [hB j, zero_le_one]
  set f : Fin 6 → Cells → ℕ := fun i y => fl es (i, y) with hf
  set w : Cells → ℝ := fun y => ∏ j, wl g V j (ycomp y j) with hw
  have hw0 : ∀ y, 0 ≤ w y := fun y => prod_nonneg fun j _ => wl_nonneg hV0 _ _
  have hrowF : ∀ i, ∑ y, f i y = g.r := by
    intro i
    have := beq_iff_eq.mp (allFin6_spec hrow i)
    rw [lsum_eq] at this
    simp only [decide_eq_true_eq] at this
    rw [sum_row] at this
    exact this
  have hcol : ∀ j, ldk (g.sd j) = true → musumM (g.mu j) = g.r ∧ ∀ z,
      (∑ y : Cells, if ycomp y j = z then ∑ i, f i y else 0) = tgtM (g.mu j) z := by
    intro j hj
    have hm := allFin3_spec hmarg j
    rw [hj, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hm
    refine ⟨hm.1, fun z => ?_⟩
    have := beq_iff_eq.mp (allCell_spec hm.2 z)
    rw [lsum_eq, sum_pair, sum_comm] at this
    rw [← this]
    refine sum_congr rfl fun y _ => ?_
    simp only [decide_eq_true_eq]
    split_ifs <;> simp [hf]
  have hP : B' ^ g.r ≤ ∏ y, w y ^ (∑ i, f i y) := by
    have e1 : ∏ y, w y ^ (∑ i, f i y)
        = ∏ j, ∏ y : Cells, wl g V j (ycomp y j) ^ (∑ i, f i y) := by
      simp only [hw, ← prod_pow]; rw [prod_comm]
    rw [e1, hB', ← prod_pow]
    refine prod_le_prod₀ (fun j _ => by
      split_ifs; exacts [pow_nonneg (hB j) _, by simp]) fun j _ => ?_
    rw [fiber_prod (wl g V j) (fun y => ∑ i, f i y) j]
    by_cases hj : ldk (g.sd j) = true
    · rw [if_pos hj]
      obtain ⟨hmu, hz⟩ := hcol j hj
      simp only [hz]
      rw [← hmu]
      exact loadedX_prod (B j) (hB j) j hj (hld j hj)
    · rw [if_neg hj]
      simp [wl, hj]
  have hNn : ∏ i, ∏ y, ((f i y : ℕ) : ℝ) ^ f i y = (prodNn es : ℝ) := by
    rw [← Fintype.prod_prod_type' (fun i y => ((fl es (i, y) : ℕ) : ℝ) ^ fl es (i, y))]
    rw [prod_fl es hnd (fun _ m => ((m : ℕ) : ℝ) ^ m) (fun _ => by simp)]
    simp [prodNn, Nat.cast_list_prod, List.map_map, Function.comp_def]
  have hTn : ∏ i, ∏ y, ((pathTX g i y : ℕ) : ℝ) ^ f i y = (prodTnX g es : ℝ) := by
    rw [← Fintype.prod_prod_type' (fun i y => ((pathTX g i y : ℕ) : ℝ) ^ fl es (i, y))]
    rw [prod_fl es hnd (fun x m => ((pathTX g x.1 x.2 : ℕ) : ℝ) ^ m) (fun _ => by simp)]
    simp [prodTnX, Nat.cast_list_prod, List.map_map, Function.comp_def]
  set X : ℝ := (g.Rn : ℝ) / g.Rd * B' * (kcX g : ℝ) with hX
  have hX0 : 0 ≤ X := by positivity
  have hRdp : (0 : ℝ) < g.Rd := by exact_mod_cast hRd
  have hbig' : ((g.Rn : ℝ) ^ g.r * (kcX g : ℝ) ^ g.r * prodNn es)
      ≤ (g.Rd : ℝ) ^ g.r * (g.r : ℝ) ^ (6 * g.r) * prodTnX g es := by exact_mod_cast hbig
  have hnum : (∏ i, ∏ y, ((f i y : ℕ) : ℝ) ^ f i y) * X ^ g.r
      ≤ (g.r : ℝ) ^ (g.r * Fintype.card (Fin 6)) * (∏ i, ∏ y, ((pathTX g i y : ℕ) : ℝ) ^ f i y)
        * B' ^ g.r := by
    rw [hNn, hTn, Fintype.card_fin]
    have hq : (0 : ℝ) ≤ B' ^ g.r / (g.Rd : ℝ) ^ g.r := by positivity
    calc (prodNn es : ℝ) * X ^ g.r
        = ((g.Rn : ℝ) ^ g.r * (kcX g : ℝ) ^ g.r * prodNn es) * (B' ^ g.r / (g.Rd : ℝ) ^ g.r) := by
          rw [hX, mul_pow, mul_pow, div_pow]; field_simp
      _ ≤ ((g.Rd : ℝ) ^ g.r * (g.r : ℝ) ^ (6 * g.r) * prodTnX g es)
            * (B' ^ g.r / (g.Rd : ℝ) ^ g.r) := mul_le_mul_of_nonneg_right hbig' hq
      _ = _ := by rw [mul_comm g.r 6]; field_simp
  have key := gibbs_pow (fun i => sqH H (gp (perms6 g.s0) i).1 (gp (perms6 g.s0) i).2) w hw0
    (pathTX g) f (fun i => pathX_le hV0 hside _ _) g.r hrowF (B' ^ g.r) (X ^ g.r) hP hnum
  have hF0 : 0 ≤ ∏ k, sqH H (gp (perms6 g.s0) k).1 (gp (perms6 g.s0) k).2 :=
    prod_nonneg fun k _ => sum_nonneg fun s _ => sum_nonneg fun u _ =>
      mul_nonneg (mul_nonneg (hH0 _ _ _) (hH0 _ _ _)) (hH0 _ _ _)
  exact (pow_le_pow_iff_left₀ hX0 hF0 (Nat.pos_iff_ne_zero.mp hr)).mp key

end sound

/-- **The exact output of a composite without loaded sides.** -/
theorem xQ_le {k0 k1 k2 : XSide} {H : Fin 3 → Fin 3 → Fin 3 → ℝ} (hH0 : ∀ j s u, 0 ≤ H j s u)
    (h0 : ∀ x y, (sw k0 x y (0, 0) : ℝ) ≤ H 0 x y) (h1 : ∀ x y, (sw k1 x y (0, 0) : ℝ) ≤ H 1 x y)
    (h2 : ∀ x y, (sw k2 x y (0, 0) : ℝ) ≤ H 2 x y) (a b : Fin 3) :
    (xQ k0 k1 k2 a b : ℝ) ≤ sqH H a b := by
  unfold xQ sqH
  rw [cntX_eq]
  push_cast
  refine sum_le_sum fun s _ => sum_le_sum fun u _ => ?_
  exact mul_le_mul (mul_le_mul (h0 a s) (h1 s u) (Nat.cast_nonneg _) (hH0 _ _ _)) (h2 u b)
    (Nat.cast_nonneg _) (mul_nonneg (hH0 _ _ _) (hH0 _ _ _))

end Outerplanar.Full
