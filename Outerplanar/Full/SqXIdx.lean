/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.SqXFace

/-!
# Composite records: frames in index form, and realignment (milestone M7)

For the squares of the steps out of W (agy, 2026-11-28 interactive session;
`ai_research_notes/OUTERPLANAR_FULL_3ECC_2026-11-28.md`, components C6-T2/T3):

* **`sqI_frame`** — `sq_frame` for arbitrary tables `G` whose path sum is below the output in the
  indices `α`, `β` of the root lists;
* `rhoIdx E` — a matching through the cells of the pattern `E`; for a W code `c`, the enumeration
  `β ∘ perms6 (rhoIdx c.E)` of the second list of a W side is aligned with the first
  (`eqPat_rho`: the pattern becomes `diagP (rowHit c.E)`); this turns the frame of a W-square into
  an aligned frame;
* `sqH_rho0`, `sqH_rho1`, `sqH_rho2` — the path sum after renumbering the indices behind side `p`;
* `sideOK_mm_rho` — an unloaded side renumbered at both ends.

Formal statements new to this project; formalized by Claude.
-/

namespace Outerplanar.Full

open Finset

variable {Wk : Finset ℕ → Finset ℕ → (ℕ → ℕ → ℝ) → ℝ → Prop}

/-- **A square in a frame, in index form.** -/
theorem sqI_frame {S T : Finset ℕ} (hS : S.card = 3) (hT : T.card = 3) {α β : Fin 3 → ℕ}
    (hα : Function.Injective α) (hβ : Function.Injective β) (hαm : ∀ a, α a ∈ S)
    (hβm : ∀ b, β b ∈ T) {F : ℕ → ℕ → ℝ} (G : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hF : ∀ a b, sqH G a b ≤ F (α a) (β b)) {A : Fin 3 → ℝ} (hA : ∀ j, 0 < A j)
    (ks : Fin 3 → XSide) (V : Fin 3 → Cell → ℝ) (B : Fin 3 → ℝ) (hB : ∀ j, 0 ≤ B j)
    (hok : ∀ j, SideOK (ks j) (G j) (A j) (V j) (B j))
    (hbare : (∀ j, ldk (ks j) = false) →
      verdictX (eqPat α β) (xTab (ks 0) (ks 1) (ks 2)) (kX 3 (ks 0) (ks 1) (ks 2)) = true)
    (hrec : (∃ j, ldk (ks j) = true) → ∃ Rn Rd : ℕ, 0 < Rd ∧ 3 ≤ (Rn : ℝ) / Rd * ldB ks B ∧
      ∀ s0 : Fin 6, compatB (perms6 s0) (eqPat α β) = true →
        ∃ g : XRec, checkX g = true ∧ servesX g ks 3 s0 Rn Rd = true) :
    AutoCls Wk S T F (3 * ∏ j, A j) := by
  have hP0 : 0 < ∏ j, A j := prod_pos fun j _ => hA j
  have hG0 : ∀ j x y, 0 ≤ G j x y := fun j => (hok j).1
  have hsq0 : ∀ a b, 0 ≤ sqH G a b := fun a b => sum_nonneg fun s _ => sum_nonneg fun u _ =>
    mul_nonneg (mul_nonneg (hG0 _ _ _) (hG0 _ _ _)) (hG0 _ _ _)
  by_cases hl : ∃ j, ldk (ks j) = true
  · obtain ⟨Rn, Rd, hRd, hR3, hs⟩ := hrec hl
    right; right; right
    refine hexB_of_idx hS hT hα hβ hαm hβm fun σ hσ => ?_
    obtain ⟨s0, rfl⟩ := exists_perms6 σ hσ.1
    obtain ⟨g, hg, hsv⟩ := hs s0 (compatB_of_compat hσ)
    have key := xrec_face hg hsv hRd G A hA V B hB hok
    simp only [Nat.cast_ofNat] at key
    have hP : 0 ≤ (3 * ∏ j, A j) ^ 6 := by positivity
    unfold ldB at hR3
    calc 3 * (3 * ∏ j, A j) ^ 6 ≤ (Rn : ℝ) / Rd * (∏ j, if ldk (ks j) = true then B j else 1) *
          (3 * ∏ j, A j) ^ 6 := by nlinarith
      _ ≤ _ := key
      _ ≤ _ := prod_le_prod₀ (fun k _ => hsq0 _ _) fun k _ => hF _ _
  · push_neg at hl
    have hks : ∀ j, ldk (ks j) = false := fun j => by simpa using hl j
    have hv := hbare hks
    have hq := xQ_face hks G A hA V B hok
    refine autoCls_of_verdictX hS hT hα hβ hαm hβm (by positivity)
      (Nat.mul_pos (by norm_num) (Nat.mul_pos (Nat.mul_pos (by exact_mod_cast sclX_pos (ks 0))
        (by exact_mod_cast sclX_pos (ks 1))) (by exact_mod_cast sclX_pos (ks 2)))) (fun a b => ?_) hv
    have := (hq a b).trans (hF a b)
    simp only [kX, Nat.cast_mul, Nat.cast_ofNat, xTab]
    calc 3 * (∏ j, A j) / (3 * ((sclX (ks 0) : ℝ) * sclX (ks 1) * sclX (ks 2))) *
          (xQ (ks 0) (ks 1) (ks 2) a b : ℝ)
        = (∏ j, A j) / ((sclX (ks 0) : ℝ) * sclX (ks 1) * sclX (ks 2)) *
          (xQ (ks 0) (ks 1) (ks 2) a b : ℝ) := by
          rw [mul_div_mul_left _ _ (by norm_num : (3 : ℝ) ≠ 0)]
      _ ≤ _ := this

/-! ### Realignment -/

/-- A matching through the cells of the pattern `E` (the identity if there is none). -/
def rhoIdx (E : BMat) : Fin 6 :=
  if compatB (perms6 0) E then 0 else if compatB (perms6 1) E then 1
  else if compatB (perms6 2) E then 2 else if compatB (perms6 3) E then 3
  else if compatB (perms6 4) E then 4 else 5

/-- The realigning matching of a W code. -/
def rhoW (c : SqCode) : Fin 3 → Fin 3 := perms6 (rhoIdx c.E)

/-- The pattern after realignment. -/
def rePat (E : BMat) (ρ : Fin 3 → Fin 3) : BMat := fun a b => E a (ρ b)

theorem rho_wCodes : (wCodes.all fun c => eqBM (rePat c.E (rhoW c)) (diagP (rowHit c.E))) = true := by
  decide +kernel

theorem eqPat_rho {c : SqCode} (hc : c ∈ wCodes) {ζ ζ' : Fin 3 → ℕ} (h : eqPat ζ ζ' = c.E) :
    eqPat ζ (ζ' ∘ rhoW c) = diagP (rowHit c.E) := by
  have := List.all_eq_true.mp rho_wCodes c hc
  rw [← eqBM_spec this, ← h]
  rfl

theorem rhoW_inj (c : SqCode) : Function.Injective (rhoW c) := perms6_inj _

theorem aligned_of_diag {ζ ζ' : Fin 3 → ℕ} {d : Fin 3 → Bool} (h : eqPat ζ ζ' = diagP d) :
    ∀ s a, ζ' s = ζ a → a = s := by
  intro s a e
  have : eqPat ζ ζ' a s = true := by simp [eqPat, e]
  rw [h] at this
  simp only [diagP, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1

theorem sum_perm {ρ : Fin 3 → Fin 3} (hρ : Function.Injective ρ) (f : Fin 3 → ℝ) :
    ∑ u, f (ρ u) = ∑ u, f u :=
  Function.Bijective.sum_comp ⟨hρ, Finite.injective_iff_surjective.mp hρ⟩ f

/-- Renumbering behind side `2`. -/
theorem sqH_rho2 (G : Fin 3 → Fin 3 → Fin 3 → ℝ) (ρ : Fin 3 → Fin 3) (a b : Fin 3) :
    sqH ![G 0, G 1, fun x y => G 2 x (ρ y)] a b = sqH G a (ρ b) := by
  simp [sqH]

/-- Renumbering behind side `1`. -/
theorem sqH_rho1 (G : Fin 3 → Fin 3 → Fin 3 → ℝ) {ρ : Fin 3 → Fin 3}
    (hρ : Function.Injective ρ) (a b : Fin 3) :
    sqH ![G 0, fun x y => G 1 x (ρ y), fun x y => G 2 (ρ x) (ρ y)] a b = sqH G a (ρ b) := by
  simp only [sqH, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  refine sum_congr rfl fun s _ => ?_
  exact sum_perm hρ (fun u => G 0 a s * G 1 s u * G 2 u (ρ b))

/-- Renumbering behind side `0`. -/
theorem sqH_rho0 (G : Fin 3 → Fin 3 → Fin 3 → ℝ) {ρ : Fin 3 → Fin 3}
    (hρ : Function.Injective ρ) (a b : Fin 3) :
    sqH ![fun x y => G 0 x (ρ y), fun x y => G 1 (ρ x) (ρ y), fun x y => G 2 (ρ x) (ρ y)] a b
      = sqH G a (ρ b) := by
  simp only [sqH, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [sum_perm hρ (fun s => ∑ u, G 0 a s * G 1 s (ρ u) * G 2 (ρ u) (ρ b))]
  refine sum_congr rfl fun s _ => ?_
  exact sum_perm hρ (fun u => G 0 a s * G 1 s u * G 2 u (ρ b))

theorem m12_rho {ρ : Fin 3 → Fin 3} (hρ : Function.Injective ρ) (t : Bool) (d : Fin 3 → Bool)
    (x y : Fin 3) : m12 t (d ∘ ρ) x y = m12 t d (ρ x) (ρ y) := by
  unfold m12
  simp only [Function.comp_apply, hρ.eq_iff]

/-- **An unloaded side renumbered at both ends.** -/
theorem sideOK_mm_rho {m : Fin 3} {d : Fin 3 → Bool} {G : Fin 3 → Fin 3 → ℝ} {A : ℝ}
    {V : Cell → ℝ} {B : ℝ} {ρ : Fin 3 → Fin 3} (hρ : Function.Injective ρ)
    (h : SideOK (sMM m d) G A V B) :
    SideOK (sMM m (d ∘ ρ)) (fun x y => G (ρ x) (ρ y)) A V B := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨fun x y => h0 _ _, h1, ?_⟩
  simp only [sMM, if_true] at h2 ⊢
  intro x y
  rw [m12_rho hρ]
  exact h2 _ _

end Outerplanar.Full
