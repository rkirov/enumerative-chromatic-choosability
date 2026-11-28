/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.LongOneSPath
import Outerplanar.Full.LongOneSDefs

/-!
# Long faces with one S(3) side: capacities of 6 × 6 matrices (milestone M10b, L10.9–L10.11)

Long-face blueprint (`ai_research_notes/OUTERPLANAR_LONG_FACES_LEAN_BLUEPRINT_2026-11-28.md`,
L10.9–L10.11, round R14; refereed correct in round R15). `Cap6 C c` says that `c⁶ ∏ X ≤ ∏_p ∑_q C_{pq} X_q`
for every `X ≥ 0`, i.e. the capacity of `C` is at least `c⁶`.

* `Cap6.mono`, **`cap6_ds`** (constant line sums `s` give `Cap6 _ s`, weighted AM–GM),
  **`Cap6.add`** (superadditivity of `cap^{1/6}` with natural-number constants, from the integer
  AM–GM `amgm_real` on two terms: no roots);
* `cm PA PB σ` — the 6 × 6 matrix `PA i x · PB y (σ j)` on the cells `offPair`; `shapeC` — the
  shapes of the induction (the boosted arc before or after the loaded side);
* **`capCheck_sound`** — a certificate passing `capCheck` gives `Cap6 (shapeC …) 11`, through
  `gibbs_pow`; `cap_of_tab` — the same for a slice.

The automaton proof is agy's (2026-11-28 interactive session); `Cap6` and its superadditivity are
the R14 blueprint's (refereed in R15). Formalized by Claude.
-/

namespace Outerplanar.Full

open Finset

/-! ### Capacities -/

/-- `C` has capacity at least `c⁶`. -/
def Cap6 (C : Fin 6 → Fin 6 → ℝ) (c : ℝ) : Prop :=
  ∀ X : Fin 6 → ℝ, (∀ q, 0 ≤ X q) → c ^ 6 * ∏ q, X q ≤ ∏ p, ∑ q, C p q * X q

theorem Cap6.mono {C C' : Fin 6 → Fin 6 → ℝ} {c : ℝ} (h : Cap6 C c) (h0 : ∀ p q, 0 ≤ C p q)
    (hle : ∀ p q, C p q ≤ C' p q) : Cap6 C' c := fun X hX =>
  (h X hX).trans (prod_le_prod₀ (fun p _ => sum_nonneg fun q _ => mul_nonneg (h0 p q) (hX q))
    fun p _ => sum_le_sum fun q _ => mul_le_mul_of_nonneg_right (hle p q) (hX q))

/-- **Constant line sums**: a nonnegative matrix whose rows and columns all sum to `s > 0` has
capacity at least `s⁶` (weighted AM–GM on every row). -/
theorem cap6_ds (C : Fin 6 → Fin 6 → ℝ) (s : ℝ) (hs : 0 < s) (h0 : ∀ p q, 0 ≤ C p q)
    (hrow : ∀ p, ∑ q, C p q = s) (hcol : ∀ q, ∑ p, C p q = s) : Cap6 C s := by
  intro X hX
  have hz : ∀ q, 0 ≤ s * X q := fun q => mul_nonneg hs.le (hX q)
  have hamgm : ∀ p, ∏ q, (s * X q) ^ (C p q / s) ≤ ∑ q, C p q * X q := fun p => by
    have h := Real.geom_mean_le_arith_mean_weighted (s := univ) (fun q => C p q / s)
      (fun q => s * X q) (fun q _ => div_nonneg (h0 p q) hs.le)
      (by rw [← sum_div, hrow p, div_self hs.ne']) (fun q _ => hz q)
    refine h.trans_eq (sum_congr rfl fun q _ => ?_)
    field_simp
  have e : ∏ p, ∏ q, (s * X q) ^ (C p q / s) = s ^ 6 * ∏ q, X q := by
    rw [prod_comm]
    have : ∀ q, ∏ p, (s * X q) ^ (C p q / s) = s * X q := fun q => by
      rw [← Real.rpow_sum_of_nonneg (hz q) fun p _ => div_nonneg (h0 p q) hs.le, ← sum_div,
        hcol q, div_self hs.ne', Real.rpow_one]
    simp only [this]
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  rw [← e]
  exact prod_le_prod₀ (fun p _ => prod_nonneg fun q _ => Real.rpow_nonneg (hz q) _)
    fun p _ => hamgm p

/-- **Superadditivity of `cap^{1/6}`** (natural-number constants): weighted AM–GM on the two
terms of every row, with weights `a` and `b`. -/
theorem Cap6.add {C₁ C₂ : Fin 6 → Fin 6 → ℝ} {a b : ℕ} (h1 : Cap6 C₁ a) (h2 : Cap6 C₂ b)
    (h01 : ∀ p q, 0 ≤ C₁ p q) (h02 : ∀ p q, 0 ≤ C₂ p q) :
    Cap6 (fun p q => C₁ p q + C₂ p q) ((a + b : ℕ) : ℝ) := by
  intro X hX
  set u : Fin 6 → ℝ := fun p => ∑ q, C₁ p q * X q with hu
  set v : Fin 6 → ℝ := fun p => ∑ q, C₂ p q * X q with hv
  have hu0 : ∀ p, 0 ≤ u p := fun p => sum_nonneg fun q _ => mul_nonneg (h01 p q) (hX q)
  have hv0 : ∀ p, 0 ≤ v p := fun p => sum_nonneg fun q _ => mul_nonneg (h02 p q) (hX q)
  have hsum : ∀ p, ∑ q, (C₁ p q + C₂ p q) * X q = u p + v p := fun p => by
    simp only [hu, hv, add_mul, sum_add_distrib]
  simp only [hsum]
  set P := ∏ q, X q with hP
  have hP0 : 0 ≤ P := prod_nonneg fun q _ => hX q
  have hua : (a : ℝ) ^ 6 * P ≤ ∏ p, u p := h1 X hX
  have hvb : (b : ℝ) ^ 6 * P ≤ ∏ p, v p := h2 X hX
  have hle_u : ∏ p, u p ≤ ∏ p, (u p + v p) :=
    prod_le_prod₀ (fun p _ => hu0 p) fun p _ => le_add_of_nonneg_right (hv0 p)
  have hle_v : ∏ p, v p ≤ ∏ p, (u p + v p) :=
    prod_le_prod₀ (fun p _ => hv0 p) fun p _ => le_add_of_nonneg_left (hu0 p)
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using hvb.trans hle_v
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simpa using hua.trans hle_u
  -- AM–GM on every row
  have hrow : ∀ p, ((a : ℝ) + b) ^ (a + b) * (u p ^ a * v p ^ b) ≤
      ((a : ℝ) ^ a * (b : ℝ) ^ b) * (u p + v p) ^ (a + b) := fun p => by
    have := amgm_real univ ![u p, v p] ![a, b] (fun i _ => by fin_cases i <;> simp [hu0, hv0])
    simpa [Fin.sum_univ_two, Fin.prod_univ_two] using this
  have hprod : ∏ p, (((a : ℝ) + b) ^ (a + b) * (u p ^ a * v p ^ b)) ≤
      ∏ p, (((a : ℝ) ^ a * (b : ℝ) ^ b) * (u p + v p) ^ (a + b)) :=
    prod_le_prod₀ (fun p _ => mul_nonneg (by positivity)
      (mul_nonneg (pow_nonneg (hu0 p) _) (pow_nonneg (hv0 p) _))) fun p _ => hrow p
  simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow] at hprod
  have hua' : ((a : ℝ) ^ 6 * P) ^ a ≤ (∏ p, u p) ^ a :=
    pow_le_pow_left₀ (mul_nonneg (by positivity) hP0) hua a
  have hvb' : ((b : ℝ) ^ 6 * P) ^ b ≤ (∏ p, v p) ^ b :=
    pow_le_pow_left₀ (mul_nonneg (by positivity) hP0) hvb b
  set K := ((a : ℝ) ^ a * (b : ℝ) ^ b) ^ 6 with hK
  have hKpos : 0 < K := by positivity
  have hmain : K * ((((a : ℝ) + b)) ^ 6 * P) ^ (a + b) ≤ K * (∏ p, (u p + v p)) ^ (a + b) := by
    calc K * ((((a : ℝ) + b)) ^ 6 * P) ^ (a + b)
        = (((a : ℝ) + b) ^ (a + b)) ^ 6 * (((a : ℝ) ^ 6 * P) ^ a * ((b : ℝ) ^ 6 * P) ^ b) := by
          rw [hK]; generalize (a : ℝ) + b = N; ring
      _ ≤ (((a : ℝ) + b) ^ (a + b)) ^ 6 * ((∏ p, u p) ^ a * (∏ p, v p) ^ b) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hua' hvb' (by positivity)
            (pow_nonneg (prod_nonneg fun p _ => hu0 p) _)) (by positivity)
      _ ≤ ((a : ℝ) ^ a) ^ 6 * ((b : ℝ) ^ b) ^ 6 * (∏ p, (u p + v p)) ^ (a + b) := hprod
      _ = K * (∏ p, (u p + v p)) ^ (a + b) := by rw [hK]; ring
  have h' := le_of_mul_le_mul_left hmain hKpos
  push_cast
  exact (pow_le_pow_iff_left₀ (mul_nonneg (by positivity) hP0)
    (prod_nonneg fun p _ => add_nonneg (hu0 p) (hv0 p)) (by omega)).mp h'

/-! ### The shapes -/

/-- The 6 × 6 matrix `PA i x · PB y (σ j)`, rows `(i, j)` and columns `(x, y)` by `offPair`. -/
noncomputable def cm (PA PB : Fin 3 → Fin 3 → ℝ) (σ : Fin 3 → Fin 3) (P Q : Fin 6) : ℝ :=
  PA (offPair P).1 (offPair Q).1 * PB (offPair Q).2 (σ (offPair P).2)

/-- **The shapes**: the boosted arc `K^p (K + ⅔ E_zz) K^q` before (`true`) or after (`false`) the
loaded side, the plain arc `K^b` on the other side. -/
noncomputable def shapeC (side : Bool) (p q b : ℕ) (z : Fin 3) (σ : Fin 3 → Fin 3) :
    Fin 6 → Fin 6 → ℝ :=
  match side with
  | true => cm (arcB p q z) (kpow b) σ
  | false => cm (kpow b) (arcB p q z) σ

theorem b3N_cast (z x y : Fin 3) : (b3N z x y : ℝ) = 3 * b23 z x y := by
  fin_cases z <;> fin_cases x <;> fin_cases y <;> simp [b3N, b23, k23] <;> norm_num

theorem arc3N_cast (p q : ℕ) (z a b : Fin 3) : (arc3N p q z a b : ℝ) = 3 * arcB p q z a b := by
  simp only [arc3N, sum3N, arcB, Fin.sum_univ_three]
  push_cast
  simp only [kN_cast, b3N_cast]
  ring

theorem t3_cast (side : Bool) (p q b : ℕ) (z : Fin 3) (σ : Fin 3 → Fin 3) (P Q : Fin 6) :
    (t3 side p q b z σ P Q : ℝ) = 3 * shapeC side p q b z σ P Q := by
  cases side <;> simp only [t3, shapeC, cm] <;> push_cast <;> simp only [kN_cast, arc3N_cast] <;>
    ring

/-! ### Soundness of the certificates -/

theorem sum6N_eq (g : Fin 6 → ℕ) : sum6N g = ∑ i, g i := by
  simp [sum6N, Fin.sum_univ_six]

theorem prod6N_eq (g : Fin 6 → ℕ) : prod6N g = ∏ i, g i := by
  simp [prod6N, Fin.prod_univ_six]

theorem all6B_spec {g : Fin 6 → Bool} (h : all6B g = true) (i : Fin 6) : g i = true := by
  simp only [all6B, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  fin_cases i <;> assumption

theorem all3B_spec {g : Fin 3 → Bool} (h : all3B g = true) (i : Fin 3) : g i = true := by
  simp only [all3B, Bool.and_eq_true] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  fin_cases i <;> assumption

/-- **A certificate gives capacity `11⁶`.** -/
theorem capCheck_sound {side : Bool} {p q b : ℕ} {z : Fin 3} {s : Fin 6} {r : ℕ} {f : List ℕ}
    (h : capCheck side p q b z s r f = true) : Cap6 (shapeC side p q b z (perms6 s)) 11 := by
  simp only [capCheck, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hr, hrow⟩, hcol⟩, hnum⟩ := h
  have hr1 : 1 ≤ r := Nat.le_of_ble_eq_true hr
  have hrow' : ∀ P, ∑ Q, fE f P Q = r := fun P => by
    have := all6B_spec hrow P
    rwa [beq_iff_eq, sum6N_eq] at this
  have hcol' : ∀ Q, ∑ P, fE f P Q = r := fun Q => by
    have := all6B_spec hcol Q
    rwa [beq_iff_eq, sum6N_eq] at this
  have hnum' := Nat.le_of_ble_eq_true hnum
  simp only [prod6N_eq] at hnum'
  set T : Fin 6 → Fin 6 → ℕ := fun P Q => t3 side p q b z (perms6 s) P Q with hT
  intro X hX
  have hP0 : 0 ≤ ∏ q, X q := prod_nonneg fun q _ => hX q
  have hc : ((∏ P, ∏ Q, fE f P Q ^ fE f P Q : ℕ) : ℝ) * 33 ^ (6 * r) ≤
      (r : ℝ) ^ (6 * r) * ((∏ P, ∏ Q, T P Q ^ fE f P Q : ℕ) : ℝ) := by
    exact_mod_cast hnum'
  push_cast at hc
  have key : (33 ^ 6 * ∏ q, X q) ^ r ≤ (∏ P, ∑ Q, (T P Q : ℝ) * X Q) ^ r := by
    refine gibbs_pow (fun P => ∑ Q, (T P Q : ℝ) * X Q) X hX T (fE f) (fun P => le_rfl) r hrow'
      ((∏ q, X q) ^ r) _ ?_ ?_
    · simp only [hcol', prod_pow]
      exact le_rfl
    · rw [Fintype.card_fin, mul_pow, ← pow_mul, mul_comm r 6]
      generalize (∏ i, ∏ y, ((fE f i y : ℕ) : ℝ) ^ fE f i y) = A at hc ⊢
      generalize (∏ i, ∏ y, ((T i y : ℕ) : ℝ) ^ fE f i y) = B at hc ⊢
      generalize ((33 : ℝ) ^ (6 * r)) = R at hc ⊢
      generalize ((r : ℝ) ^ (6 * r)) = Rr at hc ⊢
      have hY : 0 ≤ (∏ q, X q) ^ r := pow_nonneg hP0 r
      generalize (∏ q, X q) ^ r = Y at hY ⊢
      calc A * (R * Y) = (A * R) * Y := by ring
        _ ≤ (Rr * B) * Y := mul_le_mul_of_nonneg_right hc hY
        _ = Rr * B * Y := by ring
  have hS0 : 0 ≤ ∏ P, ∑ Q, (T P Q : ℝ) * X Q :=
    prod_nonneg fun P _ => sum_nonneg fun Q _ => mul_nonneg (Nat.cast_nonneg _) (hX Q)
  have key' := (pow_le_pow_iff_left₀ (mul_nonneg (by norm_num) hP0) hS0 (by omega)).mp key
  have hsh : ∀ P Q, shapeC side p q b z (perms6 s) P Q = (T P Q : ℝ) / 3 := fun P Q => by
    rw [hT]; simp only; rw [t3_cast]; ring
  have e1 : ∀ P, ∑ Q, shapeC side p q b z (perms6 s) P Q * X Q
      = (∑ Q, (T P Q : ℝ) * X Q) / 3 := fun P => by
    rw [sum_div]
    exact sum_congr rfl fun Q _ => by rw [hsh]; ring
  have e : ∏ P, ∑ Q, shapeC side p q b z (perms6 s) P Q * X Q
      = (∏ P, ∑ Q, (T P Q : ℝ) * X Q) / 3 ^ 6 := by
    simp only [e1]
    rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
  rw [e, le_div_iff₀ (by norm_num)]
  nlinarith

/-- **A slice of certificates gives capacity `11⁶`** to each of its shapes. -/
theorem cap_of_tab {side : Bool} {p q b : ℕ} {D : List (ℕ × List ℕ)}
    (h : capTab side p q b D = true) (z : Fin 3) (s : Fin 6) (hz : perms6 s z ≠ z) :
    Cap6 (shapeC side p q b z (perms6 s)) 11 := by
  have := all6B_spec (all3B_spec h z) s
  rw [Bool.or_eq_true, decide_eq_true_iff] at this
  exact capCheck_sound (this.resolve_left hz)

end Outerplanar.Full
