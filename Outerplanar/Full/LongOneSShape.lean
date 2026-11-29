/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.LongOneSCap
import Outerplanar.Full.LongOneSData0
import Outerplanar.Full.LongOneSData1
import Outerplanar.Full.LongOneSData2
import Outerplanar.Full.LongOneSData3

/-!
# Long faces with one S(3) side: the shape induction (milestone M10b, L10.10–L10.12)

Long-face blueprint (`ai_research_notes/OUTERPLANAR_LONG_FACES_LEAN_BLUEPRINT_2026-11-28.md`,
L10.10–L10.12, round R14; refereed correct in round R15). Every shape `(side, p, q, b, z, σ)` with
`p + q + b = n` odd `≥ 3` and `σ z ≠ z` has capacity at least `d_{n+2}⁶`:

* the base `n = 3` is the 240 certificates (`shape_base`, through `cap_of_tab` and the data
  modules `LongOneSData0`–`3`), `d_5 = 11`;
* the step lowers an exponent `≥ 2` by two: `K^{r+2} = K^r + 2^r J` adds a matrix with all line sums
  exactly `2^n` (`cmJK_row`, `cmKJ_row`, …), the boosted arc dominates `K^{p+q+1}` (`arcB_ge`), and
  `Cap6.add` with `d_{n+2} = d_n + 2^n` closes the step (`cap_step`).

Also `cmKK_row`/`cmKK_col`: `cm (K^a) (K^b) id` has all line sums `d_{a+b+1}` (the untwisted case
(A) of the face lemma).

The automaton proof is agy's (2026-11-28 interactive session); the shape induction is new in the
R14 blueprint (refereed in R15). Formalized by Claude.
-/

namespace Outerplanar.Full

open Finset

/-! ### Sums over the six cells -/

theorem sumOff_fst (f : Fin 3 → ℝ) : ∑ P : Fin 6, f (offPair P).1 = 2 * ∑ y, f y := by
  simp [Fin.sum_univ_six, Fin.sum_univ_three, offPair]; ring

theorem sumOff_snd (f : Fin 3 → ℝ) : ∑ P : Fin 6, f (offPair P).2 = 2 * ∑ y, f y := by
  simp [Fin.sum_univ_six, Fin.sum_univ_three, offPair]; ring

theorem sumOff_K (g : Fin 3 → Fin 3 → ℝ) :
    ∑ P : Fin 6, g (offPair P).1 (offPair P).2 = ∑ x, ∑ y, (if x = y then 0 else 1) * g x y := by
  simp [Fin.sum_univ_six, Fin.sum_univ_three, offPair]; ring

/-- The six off-diagonal terms of a nonnegative table are at most its full sum. -/
theorem sumOff_le (g : Fin 3 → Fin 3 → ℝ) (h0 : ∀ x y, 0 ≤ g x y) :
    ∑ P : Fin 6, g (offPair P).1 (offPair P).2 ≤ ∑ x, ∑ y, g x y := by
  simp only [Fin.sum_univ_six, Fin.sum_univ_three, offPair]
  simp
  linarith [h0 0 0, h0 1 1, h0 2 2]

/-! ### Powers of `K` -/

theorem kpow_perm {σ : Fin 3 → Fin 3} (hσ : Function.Injective σ) (n : ℕ) (a b : Fin 3) :
    kpow n (σ a) (σ b) = kpow n a b := by
  simp only [kpow, hσ.eq_iff]

theorem kpow_symm (n : ℕ) (a b : Fin 3) : kpow n a b = kpow n b a := by
  unfold kpow; simp only [eq_comm]

theorem kpow_off (n : ℕ) {a b : Fin 3} (h : a ≠ b) : kpow n a b = dN n := by
  rw [kpow_cnt]; simp [cnt, h]

theorem dN_add_two_pow (n : ℕ) : dN (n + 2) = dN n + 2 ^ n := by
  have h1 := dN_add_two n
  have h2 := dN_succ n
  have h3 := two_pow_eq n
  omega

/-! ### The boosted arc -/

theorem arcB_nonneg (p q : ℕ) (z a b : Fin 3) : 0 ≤ arcB p q z a b :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (kpow_nonneg _ _ _) (k23_nonneg _ _ _)) (kpow_nonneg _ _ _)

theorem b23_colsum (z y : Fin 3) : 2 ≤ ∑ x, b23 z x y := by
  fin_cases z <;> fin_cases y <;> simp [b23, k23, Fin.sum_univ_three] <;> norm_num

theorem b23_rowsum (z x : Fin 3) : 2 ≤ ∑ y, b23 z x y := by
  fin_cases z <;> fin_cases x <;> simp [b23, k23, Fin.sum_univ_three] <;> norm_num

/-- The boosted arc dominates `K^{p+q+1}`. -/
theorem arcB_ge (p q : ℕ) (z a b : Fin 3) : kpow (p + q + 1) a b ≤ arcB p q z a b := by
  rw [show p + q + 1 = p + (q + 1) by ring, ← kpow_mul]
  unfold arcB
  refine sum_le_sum fun x _ => ?_
  rw [kpow_succ, mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (k23_ge _ x y) (kpow_nonneg _ _ _))
    (kpow_nonneg _ _ _)

/-- Lowering `p` by two removes at least `2^{p+q+1}`. -/
theorem arcB_red_p (p q : ℕ) (z a b : Fin 3) :
    arcB p q z a b + 2 ^ (p + q + 1) ≤ arcB (p + 2) q z a b := by
  have h1 : arcB (p + 2) q z a b = arcB p q z a b + 2 ^ p * ∑ y, (∑ x, b23 z x y) * kpow q y b := by
    simp only [arcB, kpow_add_two, Fin.sum_univ_three]; ring
  have h2 : 2 * 2 ^ q ≤ ∑ y, (∑ x, b23 z x y) * kpow q y b := by
    calc (2 : ℝ) * 2 ^ q = ∑ y, 2 * kpow q y b := by rw [← mul_sum, kpow_colsum]
      _ ≤ _ := sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (b23_colsum z y) (kpow_nonneg _ _ _)
  rw [h1]
  have : (2 : ℝ) ^ (p + q + 1) = 2 ^ p * (2 * 2 ^ q) := by ring
  rw [this]
  have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 ^ p)
  linarith

/-- Lowering `q` by two removes at least `2^{p+q+1}`. -/
theorem arcB_red_q (p q : ℕ) (z a b : Fin 3) :
    arcB p q z a b + 2 ^ (p + q + 1) ≤ arcB p (q + 2) z a b := by
  have h1 : arcB p (q + 2) z a b = arcB p q z a b + 2 ^ q * ∑ x, kpow p a x * (∑ y, b23 z x y) := by
    simp only [arcB, kpow_add_two, Fin.sum_univ_three]; ring
  have h2 : 2 * 2 ^ p ≤ ∑ x, kpow p a x * (∑ y, b23 z x y) := by
    calc (2 : ℝ) * 2 ^ p = ∑ x, kpow p a x * 2 := by rw [← sum_mul, kpow_rowsum]; ring
      _ ≤ _ := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (b23_rowsum z x) (kpow_nonneg _ _ _)
  rw [h1]
  have : (2 : ℝ) ^ (p + q + 1) = 2 ^ q * (2 * 2 ^ p) := by ring
  rw [this]
  have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 ^ q)
  linarith

/-! ### Line sums of the `J` terms -/

theorem cm_nonneg {PA PB : Fin 3 → Fin 3 → ℝ} (hA : ∀ a b, 0 ≤ PA a b) (hB : ∀ a b, 0 ≤ PB a b)
    (σ : Fin 3 → Fin 3) (P Q : Fin 6) : 0 ≤ cm PA PB σ P Q :=
  mul_nonneg (hA _ _) (hB _ _)

theorem shapeC_nonneg (side : Bool) (p q b : ℕ) (z : Fin 3) (σ : Fin 3 → Fin 3) (P Q : Fin 6) :
    0 ≤ shapeC side p q b z σ P Q := by
  cases side
  · exact cm_nonneg (kpow_nonneg b) (arcB_nonneg p q z) σ P Q
  · exact cm_nonneg (arcB_nonneg p q z) (kpow_nonneg b) σ P Q

theorem cmJK_row (c : ℝ) (b : ℕ) (σ : Fin 3 → Fin 3) (P : Fin 6) :
    ∑ Q, cm (fun _ _ => c) (kpow b) σ P Q = c * 2 ^ (b + 1) := by
  have h := sumOff_snd (fun y => kpow b y (σ (offPair P).2))
  simp only [cm, ← mul_sum, h, kpow_colsum]
  ring

theorem cmJK_col (c : ℝ) (b : ℕ) {σ : Fin 3 → Fin 3} (hσ : Function.Injective σ) (Q : Fin 6) :
    ∑ P, cm (fun _ _ => c) (kpow b) σ P Q = c * 2 ^ (b + 1) := by
  have h := sumOff_snd (fun j => kpow b (offPair Q).2 (σ j))
  have hbij : Function.Bijective σ := ⟨hσ, Finite.injective_iff_surjective.mp hσ⟩
  have h2 := hbij.sum_comp (fun j => kpow b (offPair Q).2 j)
  simp only [cm, ← mul_sum, h, h2, kpow_rowsum]
  ring

theorem cmKJ_row (a : ℕ) (c : ℝ) (σ : Fin 3 → Fin 3) (P : Fin 6) :
    ∑ Q, cm (kpow a) (fun _ _ => c) σ P Q = c * 2 ^ (a + 1) := by
  have h := sumOff_fst (fun x => kpow a (offPair P).1 x)
  simp only [cm, ← sum_mul, h, kpow_rowsum]
  ring

theorem cmKJ_col (a : ℕ) (c : ℝ) (σ : Fin 3 → Fin 3) (Q : Fin 6) :
    ∑ P, cm (kpow a) (fun _ _ => c) σ P Q = c * 2 ^ (a + 1) := by
  have h := sumOff_fst (fun i => kpow a i (offPair Q).1)
  simp only [cm, ← sum_mul, h, kpow_colsum]
  ring

/-- `cm (K^a) (K^b) id` has all row sums `d_{a+b+1}`. -/
theorem cmKK_row (a b : ℕ) (P : Fin 6) :
    ∑ Q, cm (kpow a) (kpow b) id P Q = dN (a + b + 1) := by
  have h := sumOff_K (fun x y => kpow a (offPair P).1 x * kpow b y (offPair P).2)
  have e : ∑ x, ∑ y, (if x = y then (0 : ℝ) else 1) * (kpow a (offPair P).1 x * kpow b y (offPair P).2)
      = ∑ x, kpow a (offPair P).1 x * kpow (b + 1) x (offPair P).2 := by
    refine sum_congr rfl fun x _ => ?_
    rw [kpow_succ, mul_sum]
    exact sum_congr rfl fun y _ => by ring
  simp only [cm, id, h, e]
  rw [kpow_mul, show a + (b + 1) = a + b + 1 by ring, kpow_off _ (offPair_ne P)]

/-- `cm (K^a) (K^b) id` has all column sums `d_{a+b+1}`. -/
theorem cmKK_col (a b : ℕ) (Q : Fin 6) :
    ∑ P, cm (kpow a) (kpow b) id P Q = dN (a + b + 1) := by
  have h := sumOff_K (fun i j => kpow a i (offPair Q).1 * kpow b (offPair Q).2 j)
  have e : ∑ i, ∑ j, (if i = j then (0 : ℝ) else 1) * (kpow a i (offPair Q).1 * kpow b (offPair Q).2 j)
      = ∑ i, kpow a (offPair Q).1 i * kpow (b + 1) i (offPair Q).2 := by
    refine sum_congr rfl fun i _ => ?_
    rw [kpow_succ, mul_sum, kpow_symm a i]
    exact sum_congr rfl fun j _ => by rw [kpow_symm b (offPair Q).2 j]; ring
  simp only [cm, id, h, e]
  rw [kpow_mul, show a + (b + 1) = a + b + 1 by ring, kpow_off _ (offPair_ne Q)]

/-! ### The induction (L10.12) -/

/-- **One step of the induction**: a matrix dominating `C' + G`, `G` with line sums `2^n`. -/
theorem cap_step {C C' G : Fin 6 → Fin 6 → ℝ} {n : ℕ} (hC' : Cap6 C' (dN n))
    (h0' : ∀ P Q, 0 ≤ C' P Q) (hG0 : ∀ P Q, 0 ≤ G P Q) (hGr : ∀ P, ∑ Q, G P Q = 2 ^ n)
    (hGc : ∀ Q, ∑ P, G P Q = 2 ^ n) (hle : ∀ P Q, C' P Q + G P Q ≤ C P Q) :
    Cap6 C (dN (n + 2)) := by
  have hG : Cap6 G ((2 ^ n : ℕ) : ℝ) := by
    push_cast
    exact cap6_ds G _ (by positivity) hG0 hGr hGc
  have := Cap6.add hC' hG h0' hG0
  rw [dN_add_two_pow]
  exact this.mono (fun P Q => add_nonneg (h0' P Q) (hG0 P Q)) hle

theorem pow_split {x y n : ℕ} (h : x + y = n) : (2 : ℝ) ^ x * 2 ^ y = 2 ^ n := by
  rw [← pow_add, h]

/-- **The base** (L10.11): the 240 certificates. -/
theorem shape_base (side : Bool) (p q b : ℕ) (z : Fin 3) (s : Fin 6) (h3 : p + q + b = 3)
    (hz : perms6 s z ≠ z) : Cap6 (shapeC side p q b z (perms6 s)) 11 := by
  have hp : p ≤ 3 := by omega
  have hq : q ≤ 3 := by omega
  have hb : b ≤ 3 := by omega
  interval_cases p <;> interval_cases q <;> interval_cases b <;> (try omega) <;> cases side
  exacts [cap_of_tab capD_f_0_0_ok z s hz, cap_of_tab capD_t_0_0_ok z s hz,
    cap_of_tab capD_f_0_1_ok z s hz, cap_of_tab capD_t_0_1_ok z s hz,
    cap_of_tab capD_f_0_2_ok z s hz, cap_of_tab capD_t_0_2_ok z s hz,
    cap_of_tab capD_f_0_3_ok z s hz, cap_of_tab capD_t_0_3_ok z s hz,
    cap_of_tab capD_f_1_0_ok z s hz, cap_of_tab capD_t_1_0_ok z s hz,
    cap_of_tab capD_f_1_1_ok z s hz, cap_of_tab capD_t_1_1_ok z s hz,
    cap_of_tab capD_f_1_2_ok z s hz, cap_of_tab capD_t_1_2_ok z s hz,
    cap_of_tab capD_f_2_0_ok z s hz, cap_of_tab capD_t_2_0_ok z s hz,
    cap_of_tab capD_f_2_1_ok z s hz, cap_of_tab capD_t_2_1_ok z s hz,
    cap_of_tab capD_f_3_0_ok z s hz, cap_of_tab capD_t_3_0_ok z s hz]

/-- **The shape induction** (L10.12): every shape of odd total exponent `n ≥ 3` with `σ z ≠ z` has
capacity at least `d_{n+2}⁶`. -/
theorem shape_cap : ∀ n, Odd n → 3 ≤ n → ∀ (side : Bool) (p q b : ℕ) (z : Fin 3)
    (σ : Fin 3 → Fin 3), p + q + b = n → Function.Injective σ → σ z ≠ z →
    Cap6 (shapeC side p q b z σ) (dN (n + 2)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hodd h3 side p q b z σ hsum hσ hz
  rcases Nat.lt_or_ge n 5 with hlt | hge
  · have hn : n = 3 := by obtain ⟨k, rfl⟩ := hodd; omega
    subst hn
    obtain ⟨s, rfl⟩ := exists_perms6 σ hσ
    have h11 : ((dN (3 + 2) : ℕ) : ℝ) = 11 := by
      rw [show dN (3 + 2) = 11 from rfl]; norm_num
    rw [h11]
    exact shape_base side p q b z s hsum hz
  · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
    have hodd' : Odd n' := by
      obtain ⟨k, hk⟩ := hodd; exact ⟨k - 1, by omega⟩
    have IH := ih n' (by omega) hodd' (by omega)
    rcases (by omega : 2 ≤ p ∨ 2 ≤ q ∨ 2 ≤ b) with hp | hq | hb
    · obtain ⟨p', rfl⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
      have IH' := IH side p' q b z σ (by omega) hσ hz
      have hpw : (2 : ℝ) ^ (p' + q + 1) * 2 ^ (b + 1) = 2 ^ (n' + 2) := pow_split (by omega)
      cases side
      · refine cap_step (G := cm (kpow b) (fun _ _ => 2 ^ (p' + q + 1)) σ) IH'
          (shapeC_nonneg _ _ _ _ _ _) (cm_nonneg (kpow_nonneg b) (fun _ _ => by positivity) σ)
          (fun P => by rw [cmKJ_row, hpw]) (fun Q => by rw [cmKJ_col, hpw])
          fun P Q => ?_
        simp only [shapeC, cm]
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (arcB_red_p _ _ _ _ _) (kpow_nonneg _ _ _)
      · refine cap_step (G := cm (fun _ _ => 2 ^ (p' + q + 1)) (kpow b) σ) IH'
          (shapeC_nonneg _ _ _ _ _ _) (cm_nonneg (fun _ _ => by positivity) (kpow_nonneg b) σ)
          (fun P => by rw [cmJK_row, hpw]) (fun Q => by rw [cmJK_col _ _ hσ, hpw])
          fun P Q => ?_
        simp only [shapeC, cm]
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (arcB_red_p _ _ _ _ _) (kpow_nonneg _ _ _)
    · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 2 := ⟨q - 2, by omega⟩
      have IH' := IH side p q' b z σ (by omega) hσ hz
      have hpw : (2 : ℝ) ^ (p + q' + 1) * 2 ^ (b + 1) = 2 ^ (n' + 2) := pow_split (by omega)
      cases side
      · refine cap_step (G := cm (kpow b) (fun _ _ => 2 ^ (p + q' + 1)) σ) IH'
          (shapeC_nonneg _ _ _ _ _ _) (cm_nonneg (kpow_nonneg b) (fun _ _ => by positivity) σ)
          (fun P => by rw [cmKJ_row, hpw]) (fun Q => by rw [cmKJ_col, hpw])
          fun P Q => ?_
        simp only [shapeC, cm]
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (arcB_red_q _ _ _ _ _) (kpow_nonneg _ _ _)
      · refine cap_step (G := cm (fun _ _ => 2 ^ (p + q' + 1)) (kpow b) σ) IH'
          (shapeC_nonneg _ _ _ _ _ _) (cm_nonneg (fun _ _ => by positivity) (kpow_nonneg b) σ)
          (fun P => by rw [cmJK_row, hpw]) (fun Q => by rw [cmJK_col _ _ hσ, hpw])
          fun P Q => ?_
        simp only [shapeC, cm]
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (arcB_red_q _ _ _ _ _) (kpow_nonneg _ _ _)
    · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
      have IH' := IH side p q b' z σ (by omega) hσ hz
      have hpw : (2 : ℝ) ^ b' * 2 ^ (p + q + 1 + 1) = 2 ^ (n' + 2) := pow_split (by omega)
      cases side
      · refine cap_step (G := cm (fun _ _ => 2 ^ b') (kpow (p + q + 1)) σ) IH'
          (shapeC_nonneg _ _ _ _ _ _) (cm_nonneg (fun _ _ => by positivity) (kpow_nonneg _) σ)
          (fun P => by rw [cmJK_row, hpw]) (fun Q => by rw [cmJK_col _ _ hσ, hpw])
          fun P Q => ?_
        simp only [shapeC, cm]
        rw [kpow_add_two b', add_mul]
        have := mul_le_mul_of_nonneg_left (arcB_ge p q z (offPair Q).2 (σ (offPair P).2))
          (by positivity : (0 : ℝ) ≤ 2 ^ b')
        nlinarith [kpow_nonneg b' (offPair P).1 (offPair Q).1,
          arcB_nonneg p q z (offPair Q).2 (σ (offPair P).2)]
      · refine cap_step (G := cm (kpow (p + q + 1)) (fun _ _ => 2 ^ b') σ) IH'
          (shapeC_nonneg _ _ _ _ _ _) (cm_nonneg (kpow_nonneg _) (fun _ _ => by positivity) σ)
          (fun P => by rw [cmKJ_row, hpw]) (fun Q => by rw [cmKJ_col, hpw])
          fun P Q => ?_
        simp only [shapeC, cm]
        rw [kpow_add_two b', mul_add]
        have := mul_le_mul_of_nonneg_right (arcB_ge p q z (offPair P).1 (offPair Q).1)
          (by positivity : (0 : ℝ) ≤ 2 ^ b')
        nlinarith [kpow_nonneg b' (offPair Q).2 (σ (offPair P).2),
          arcB_nonneg p q z (offPair P).1 (offPair Q).1]

end Outerplanar.Full
