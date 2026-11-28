/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.KPath
import Outerplanar.Full.Gibbs

/-!
# Long faces with one W side: the path `K^p · W · K^q` (milestone M8)

A face whose sides are all D1 or DX except one side `p` (the W side of component C9 of
`ai_research_notes/OUTERPLANAR_FULL_3ECC_2026-11-28.md`) is read in enumerations aligned outward
from that side: the `p` sides before it dominate `K^p`, the `q = m - p` sides after it `K^q`
(`K = J − I`, `Outerplanar/Full/KPath.lean`), whatever the enumerations of the W side.

* `wpath p q Wt a b` — the entries of `K^p · Wt · K^q`;
* **`path_w`** — a face with one side bounded below by a table `Wt` (in any enumerations of its two
  lists) and all other sides in `KDom` dominates `(∏ A) · K^p · Wt · K^q`;
* `kN` — the entries of `K^p` as natural numbers (for the kernel), `kN_cast`;
* `kmin p` — the least entry of `K^p`;
* **`cap_ds`** — the capacity bound for a matrix with constant row and column sums `s`:
  `s³ ∏ c ≤ ∏_b ∑_y c_y Q_{y b}` (weighted AM–GM); `cap_kpow`: for `K^q`, `s = 2^q`;
* **`tail_col`**, **`tail_row`** — the six-family product of `K^p · Wt · K^q` is at least
  `kmin p⁶ · 2^{6q} · (∏ column sums)²`, resp. `kmin q⁶ · 2^{6p} · (∏ row sums)²`: the analytic
  tail of component C9;
* **`tail_arith`** — `40 · d_{p+q+1} ≤ 43 · 2 · kmin p · 2^q` for `p ≥ 4`, `(p, q) ≠ (4, 0)`
  (`d` = `faceConst3`); the worst cases `(4, 2)` and `(5, 1)` are equalities (the referee's
  check, `coord/tasks/R10-ref-logic/REPORT.md` §5 C9).

The automaton proof and component C9 are agy's (2026-11-28 interactive session). Formal statements
new to this project; formalized by Claude.
-/

namespace Outerplanar.Full

open Finset

/-! ### The composite -/

/-- The entries of `K^p · Wt · K^q`. -/
noncomputable def wpath (p q : ℕ) (Wt : Fin 3 → Fin 3 → ℝ) (a b : Fin 3) : ℝ :=
  ∑ x, ∑ y, kpow p a x * Wt x y * kpow q y b

theorem kpow_zero (a b : Fin 3) : kpow 0 a b = if a = b then 1 else 0 := by
  simp [kpow]

theorem wpath_zero_left (q : ℕ) (Wt : Fin 3 → Fin 3 → ℝ) (a b : Fin 3) :
    wpath 0 q Wt a b = ∑ y, Wt a y * kpow q y b := by
  unfold wpath
  simp only [kpow_zero, Fin.sum_univ_three]
  fin_cases a <;> simp

theorem wpath_zero_zero (Wt : Fin 3 → Fin 3 → ℝ) (a b : Fin 3) : wpath 0 0 Wt a b = Wt a b := by
  rw [wpath_zero_left]
  simp only [kpow_zero, Fin.sum_univ_three]
  fin_cases b <;> simp

theorem wpath_succ (p q : ℕ) (Wt : Fin 3 → Fin 3 → ℝ) (a b : Fin 3) :
    wpath (p + 1) q Wt a b = ∑ s, (if a = s then 0 else 1) * wpath p q Wt s b := by
  unfold wpath
  simp only [kpow_succ, Fin.sum_univ_three]
  ring

theorem wpath_nonneg {p q : ℕ} {Wt : Fin 3 → Fin 3 → ℝ} (h0 : ∀ x y, 0 ≤ Wt x y) (a b : Fin 3) :
    0 ≤ wpath p q Wt a b :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (kpow_nonneg _ _ _) (h0 _ _)) (kpow_nonneg _ _ _)

/-! ### Faces -/

/-- **A face with one side bounded by a table**: aligned outward from that side, the other sides
(in `KDom`) contribute `K^p` and `K^q`. -/
theorem path_w : ∀ (m : ℕ) (Lu Lv : Finset ℕ) (Li : Fin m → Finset ℕ), Lu.card = 3 →
    Lv.card = 3 → (∀ j, (Li j).card = 3) → ∀ (E : Fin (m + 1) → ℕ → ℕ → ℝ),
    (∀ j c d, 0 ≤ E j c d) → ∀ (A : Fin (m + 1) → ℝ), (∀ j, 0 ≤ A j) →
    ∀ (p : Fin (m + 1)) (Wt : Fin 3 → Fin 3 → ℝ), (∀ x y, 0 ≤ Wt x y) →
    ∀ (ζ ζ' : Fin 3 → ℕ), Function.Injective ζ → Function.Injective ζ' →
    (∀ x, ζ x ∈ pathList Lu Lv Li p.castSucc) → (∀ y, ζ' y ∈ pathList Lu Lv Li p.succ) →
    (∀ x y, A p * Wt x y ≤ E p (ζ x) (ζ' y)) →
    (∀ j, j ≠ p → KDom (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j)) →
    ∃ α β : Fin 3 → ℕ, Function.Injective α ∧ Function.Injective β ∧ (∀ a, α a ∈ Lu) ∧
      (∀ b, β b ∈ Lv) ∧
      ∀ a b, (∏ j, A j) * wpath p.val (m - p.val) Wt a b ≤ faceSum Li (fun _ _ => 1) E (α a) (β b)
  | 0, Lu, Lv, Li, hLu, hLv, hLi, E, hE0, A, hA, p, Wt, hW0, ζ, ζ', hζ, hζ', hζm, hζm', hWp,
      hK => by
    have hp : p = 0 := Fin.fin_one_eq_zero p
    subst hp
    refine ⟨ζ, ζ', hζ, hζ', fun a => ?_, fun b => ?_, fun a b => ?_⟩
    · have := hζm a; rwa [pathList_zero] at this
    · have := hζm' b; rwa [pathList_one'] at this
    · rw [faceSum_zero, Fin.prod_univ_one]
      simp only [Fin.val_zero, Nat.sub_zero, wpath_zero_zero]
      exact hWp a b
  | m + 1, Lu, Lv, Li, hLu, hLv, hLi, E, hE0, A, hA, p, Wt, hW0, ζ, ζ', hζ, hζ', hζm, hζm', hWp,
      hK => by
    have hpT : 0 ≤ ∏ j, Fin.tail A j := prod_nonneg fun j _ => hA j.succ
    have hKt : ∀ j : Fin (m + 1), j.succ ≠ p →
        KDom (pathList (Li 0) Lv (Fin.tail Li) j.castSucc) (pathList (Li 0) Lv (Fin.tail Li) j.succ)
          (Fin.tail E j) (Fin.tail A j) := fun j hj => by
      have := hK j.succ hj
      rw [← Fin.succ_castSucc, ← pathList_tail Lu Lv Li, ← pathList_tail Lu Lv Li] at this
      exact this
    induction p using Fin.cases with
    | zero =>
      -- the W side is the first side
      have hζm1 : ∀ y, ζ' y ∈ Li 0 := fun y => by
        have := hζm' y; rwa [pathList_one] at this
      obtain ⟨β, hβ, hβm, hb⟩ := path_kpow m (Li 0) Lv (Fin.tail Li) (hLi 0) hLv
        (fun j => hLi j.succ) (Fin.tail E) (fun j => hE0 j.succ) (Fin.tail A) (fun j => hA j.succ)
        (fun j => hKt j (Fin.succ_ne_zero j)) ζ' hζ' hζm1
      refine ⟨ζ, β, hζ, hβ, fun a => ?_, hβm, fun a b => ?_⟩
      · have := hζm a; rwa [pathList_zero] at this
      · rw [faceSum_succ, sum_enum (hLi 0) hζ' hζm1, Fin.prod_univ_succ]
        simp only [Fin.val_zero, Nat.sub_zero, wpath_zero_left, mul_sum]
        refine sum_le_sum fun s _ => ?_
        have h1 := hb s b
        calc A 0 * (∏ i : Fin (m + 1), A i.succ) * (Wt a s * kpow (m + 1) s b)
            = (A 0 * Wt a s) * ((∏ j, Fin.tail A j) * kpow (m + 1) s b) := by
              simp only [Fin.tail]; ring
          _ ≤ E 0 (ζ a) (ζ' s) * faceSum (Fin.tail Li) (fun _ _ => 1) (Fin.tail E) (ζ' s) (β b) :=
              mul_le_mul (hWp a s) h1 (mul_nonneg hpT (kpow_nonneg _ _ _)) (hE0 _ _ _)
    | succ p' =>
      -- the W side lies further on: induction on the tail
      have hζmt : ∀ x, ζ x ∈ pathList (Li 0) Lv (Fin.tail Li) p'.castSucc := fun x => by
        have := hζm x
        rwa [← Fin.succ_castSucc, ← pathList_tail Lu Lv Li] at this
      have hζmt' : ∀ y, ζ' y ∈ pathList (Li 0) Lv (Fin.tail Li) p'.succ := fun y => by
        have := hζm' y
        rwa [← pathList_tail Lu Lv Li] at this
      obtain ⟨γ, β, hγ, hβ, hγm, hβm, hb⟩ := path_w m (Li 0) Lv (Fin.tail Li) (hLi 0) hLv
        (fun j => hLi j.succ) (Fin.tail E) (fun j => hE0 j.succ) (Fin.tail A) (fun j => hA j.succ)
        p' Wt hW0 ζ ζ' hζ hζ' hζmt hζmt' hWp
        (fun j hj => hKt j fun e => hj (Fin.succ_injective _ e))
      obtain ⟨α, hα, hαm, hαa⟩ := exists_aligned hLu hγ
      have hK0 := hK 0 (Fin.succ_ne_zero p').symm
      rw [pathList_zero, pathList_one] at hK0
      refine ⟨α, β, hα, hβ, hαm, hβm, fun a b => ?_⟩
      have hedge : ∀ s, A 0 * (if a = s then 0 else 1) ≤ E 0 (α a) (γ s) := fun s => by
        split_ifs with has
        · simpa using hE0 0 (α a) (γ s)
        · rw [mul_one]
          exact hK0 α γ hα hγ hαm hγm (fun a' b' e => (hαa a' b' e.symm).symm) a s has
      rw [faceSum_succ, sum_enum (hLi 0) hγ hγm, Fin.prod_univ_succ, Fin.val_succ,
        Nat.succ_sub_succ, wpath_succ, mul_sum]
      refine sum_le_sum fun s _ => ?_
      have h1 := hb s b
      calc A 0 * (∏ i : Fin (m + 1), A i.succ) * ((if a = s then 0 else 1) * wpath (↑p') (m - ↑p') Wt s b)
          = (A 0 * (if a = s then 0 else 1)) * ((∏ j, Fin.tail A j) * wpath p' (m - p') Wt s b) := by
            simp only [Fin.tail]; ring
        _ ≤ E 0 (α a) (γ s) * faceSum (Fin.tail Li) (fun _ _ => 1) (Fin.tail E) (γ s) (β b) :=
            mul_le_mul (hedge s) h1 (mul_nonneg hpT (wpath_nonneg hW0 _ _)) (hE0 _ _ _)

/-! ### `K^p` for the kernel -/

/-- The entries of `K^p` as natural numbers. -/
def kN : ℕ → Fin 3 → Fin 3 → ℕ
  | 0, a, b => if a = b then 1 else 0
  | p + 1, a, b => (if a = 0 then 0 else kN p 0 b) + (if a = 1 then 0 else kN p 1 b) +
      (if a = 2 then 0 else kN p 2 b)

theorem kN_cast : ∀ (p : ℕ) (a b : Fin 3), (kN p a b : ℝ) = kpow p a b
  | 0, a, b => by
    rw [kpow_zero]; simp only [kN]; split_ifs <;> simp
  | p + 1, a, b => by
    rw [kpow_succ, Fin.sum_univ_three]
    simp only [kN]
    push_cast
    rw [kN_cast p 0 b, kN_cast p 1 b, kN_cast p 2 b]
    fin_cases a <;> simp

/-! ### The least entry of `K^p` -/

/-- The least entry of `K^p`. -/
noncomputable def kmin (p : ℕ) : ℝ := min (kpow p 0 0) (kpow p 0 1)

theorem kpow_cases (p : ℕ) (a b : Fin 3) : kpow p a b = kpow p 0 0 ∨ kpow p a b = kpow p 0 1 := by
  unfold kpow
  by_cases h : a = b <;> simp [h]

theorem kmin_le (p : ℕ) (a b : Fin 3) : kmin p ≤ kpow p a b := by
  rcases kpow_cases p a b with h | h <;> rw [h]
  exacts [min_le_left _ _, min_le_right _ _]

theorem kmin_nonneg (p : ℕ) : 0 ≤ kmin p := le_min (kpow_nonneg _ _ _) (kpow_nonneg _ _ _)

/-! ### Capacity -/

/-- **Capacity of a matrix with constant line sums** (weighted AM–GM). -/
theorem cap_ds (Q : Fin 3 → Fin 3 → ℝ) (s : ℝ) (hs : 0 < s) (hQ0 : ∀ y b, 0 ≤ Q y b)
    (hcol : ∀ b, ∑ y, Q y b = s) (hrow : ∀ y, ∑ b, Q y b = s) (c : Fin 3 → ℝ)
    (hc : ∀ y, 0 ≤ c y) : s ^ 3 * ∏ y, c y ≤ ∏ b, ∑ y, c y * Q y b := by
  have hz : ∀ y, 0 ≤ s * c y := fun y => mul_nonneg hs.le (hc y)
  have hamgm : ∀ b, ∏ y, (s * c y) ^ (Q y b / s) ≤ ∑ y, c y * Q y b := fun b => by
    have h := Real.geom_mean_le_arith_mean_weighted (s := univ) (fun y => Q y b / s)
      (fun y => s * c y) (fun y _ => div_nonneg (hQ0 y b) hs.le)
      (by rw [← sum_div, hcol b, div_self hs.ne']) (fun y _ => hz y)
    refine h.trans_eq (sum_congr rfl fun y _ => ?_)
    field_simp
  have e : ∏ b, ∏ y, (s * c y) ^ (Q y b / s) = s ^ 3 * ∏ y, c y := by
    rw [prod_comm]
    have : ∀ y, ∏ b, (s * c y) ^ (Q y b / s) = s * c y := fun y => by
      rw [← Real.rpow_sum_of_nonneg (hz y) fun b _ => div_nonneg (hQ0 y b) hs.le, ← sum_div,
        hrow y, div_self hs.ne', Real.rpow_one]
    simp only [this]
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  rw [← e]
  exact prod_le_prod₀ (fun b _ => prod_nonneg fun y _ => Real.rpow_nonneg (hz y) _)
    fun b _ => hamgm b

theorem kpow_rowsum (q : ℕ) (y : Fin 3) : ∑ b, kpow q y b = 2 ^ q := by
  unfold kpow
  rw [Fin.sum_univ_three]
  fin_cases y <;> simp <;> ring

theorem kpow_colsum (q : ℕ) (b : Fin 3) : ∑ y, kpow q y b = 2 ^ q := by
  unfold kpow
  rw [Fin.sum_univ_three]
  fin_cases b <;> simp <;> ring

/-- **Capacity of `K^q`.** -/
theorem cap_kpow (q : ℕ) (c : Fin 3 → ℝ) (hc : ∀ y, 0 ≤ c y) :
    2 ^ (3 * q) * ∏ y, c y ≤ ∏ b, ∑ y, c y * kpow q y b := by
  rw [mul_comm 3 q, pow_mul]
  exact cap_ds (fun y b => kpow q y b) (2 ^ q) (by positivity) (fun y b => kpow_nonneg _ _ _)
    (kpow_colsum q) (kpow_rowsum q) c hc

/-- Capacity of `K^p` read along its rows. -/
theorem cap_kpow' (p : ℕ) (c : Fin 3 → ℝ) (hc : ∀ x, 0 ≤ c x) :
    2 ^ (3 * p) * ∏ x, c x ≤ ∏ a, ∑ x, c x * kpow p a x := by
  rw [mul_comm 3 p, pow_mul]
  exact cap_ds (fun x a => kpow p a x) (2 ^ p) (by positivity) (fun x a => kpow_nonneg _ _ _)
    (kpow_rowsum p) (kpow_colsum p) c hc

/-! ### The analytic tail -/

theorem prod_offPair_snd (f : Fin 3 → ℝ) : ∏ k : Fin 6, f (offPair k).2 = (∏ b, f b) ^ 2 := by
  simp [Fin.prod_univ_six, Fin.prod_univ_three, offPair]; ring

theorem prod_offPair_fst (f : Fin 3 → ℝ) : ∏ k : Fin 6, f (offPair k).1 = (∏ b, f b) ^ 2 := by
  simp [Fin.prod_univ_six, Fin.prod_univ_three, offPair]; ring

/-- **The tail through the column sums of the W side.** -/
theorem tail_col (p q : ℕ) {Wt : Fin 3 → Fin 3 → ℝ} (h0 : ∀ x y, 0 ≤ Wt x y)
    {σ : Fin 3 → Fin 3} (hσ : Function.Injective σ) :
    kmin p ^ 6 * (2 ^ (3 * q) * ∏ y, ∑ x, Wt x y) ^ 2 ≤
      ∏ k, wpath p q Wt (gp σ k).1 (gp σ k).2 := by
  set G : Fin 3 → ℝ := fun b => ∑ y, (∑ x, Wt x y) * kpow q y b with hGd
  have hG0 : ∀ b, 0 ≤ G b := fun b => sum_nonneg fun y _ =>
    mul_nonneg (sum_nonneg fun x _ => h0 x y) (kpow_nonneg _ _ _)
  have hG : ∀ a b, kmin p * G b ≤ wpath p q Wt a b := by
    intro a b
    have e : kmin p * G b = ∑ x, ∑ y, kmin p * Wt x y * kpow q y b := by
      simp only [hGd, mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    rw [e]
    exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (kmin_le p a x) (h0 x y))
        (kpow_nonneg _ _ _)
  have hbij : Function.Bijective σ := ⟨hσ, Finite.injective_iff_surjective.mp hσ⟩
  have e1 : ∏ k, kmin p * G (gp σ k).2 = kmin p ^ 6 * (∏ b, G b) ^ 2 := by
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    congr 1
    simp only [gp]
    rw [prod_offPair_snd (fun b => G (σ b)),
      Fintype.prod_bijective σ hbij (fun b => G (σ b)) G (fun _ => rfl)]
  have hcap := cap_kpow q (fun y => ∑ x, Wt x y) fun y => sum_nonneg fun x _ => h0 x y
  calc kmin p ^ 6 * (2 ^ (3 * q) * ∏ y, ∑ x, Wt x y) ^ 2
      ≤ kmin p ^ 6 * (∏ b, G b) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (by positivity)
          (prod_nonneg fun y _ => sum_nonneg fun x _ => h0 x y)) hcap 2)
          (pow_nonneg (kmin_nonneg p) 6)
    _ = ∏ k, kmin p * G (gp σ k).2 := e1.symm
    _ ≤ _ := prod_le_prod₀ (fun k _ => mul_nonneg (kmin_nonneg p) (hG0 _)) fun k _ => hG _ _

/-- **The tail through the row sums of the W side.** -/
theorem tail_row (p q : ℕ) {Wt : Fin 3 → Fin 3 → ℝ} (h0 : ∀ x y, 0 ≤ Wt x y)
    (σ : Fin 3 → Fin 3) :
    kmin q ^ 6 * (2 ^ (3 * p) * ∏ x, ∑ y, Wt x y) ^ 2 ≤
      ∏ k, wpath p q Wt (gp σ k).1 (gp σ k).2 := by
  set H : Fin 3 → ℝ := fun a => ∑ x, (∑ y, Wt x y) * kpow p a x with hHd
  have hH0 : ∀ a, 0 ≤ H a := fun a => sum_nonneg fun x _ =>
    mul_nonneg (sum_nonneg fun y _ => h0 x y) (kpow_nonneg _ _ _)
  have hH : ∀ a b, kmin q * H a ≤ wpath p q Wt a b := by
    intro a b
    have e : kmin q * H a = ∑ x, ∑ y, kpow p a x * Wt x y * kmin q := by
      simp only [hHd, mul_sum, sum_mul]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    rw [e]
    exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (kmin_le q y b)
        (mul_nonneg (kpow_nonneg _ _ _) (h0 x y))
  have e1 : ∏ k, kmin q * H (gp σ k).1 = kmin q ^ 6 * (∏ a, H a) ^ 2 := by
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    congr 1
    simp only [gp]
    exact prod_offPair_fst H
  have hcap := cap_kpow' p (fun x => ∑ y, Wt x y) fun x => sum_nonneg fun y _ => h0 x y
  calc kmin q ^ 6 * (2 ^ (3 * p) * ∏ x, ∑ y, Wt x y) ^ 2
      ≤ kmin q ^ 6 * (∏ a, H a) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (by positivity)
          (prod_nonneg fun x _ => sum_nonneg fun y _ => h0 x y)) hcap 2)
          (pow_nonneg (kmin_nonneg q) 6)
    _ = ∏ k, kmin q * H (gp σ k).1 := e1.symm
    _ ≤ _ := prod_le_prod₀ (fun k _ => mul_nonneg (kmin_nonneg q) (hH0 _)) fun k _ => hH _ _

/-! ### The arithmetic of the tail -/

theorem two_pow_ge (n k : ℕ) (h : k ≤ n) : (2 : ℝ) ^ k ≤ 2 ^ n :=
  pow_le_pow_right₀ (by norm_num) h

/-- **The tail ratio is at least `40/43`**: `40 · d_{p+q+1} ≤ 43 · 2 · kmin p · 2^q` for `p ≥ 4`,
`(p, q) ≠ (4, 0)`. -/
theorem tail_arith {p q : ℕ} (hp : 4 ≤ p) (hpq : ¬ (p = 4 ∧ q = 0)) :
    40 * faceConst3 (p + q) ≤ 43 * (2 * kmin p * 2 ^ q) := by
  have hfc : faceConst3 (p + q) = (2 * 2 ^ p * 2 ^ q + (-1) ^ p * (-1) ^ q) / 3 := by
    unfold faceConst3; push_cast; rw [pow_succ, pow_succ, pow_add, pow_add]; ring
  have hkm : kmin p = min ((2 ^ p - (-1) ^ p) / 3 + (-1) ^ p) ((2 ^ p - (-1) ^ p) / 3) := by
    simp [kmin, kpow]
  have hY1 : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
  have hX : (16 : ℝ) ≤ 2 ^ p := by
    have := two_pow_ge p 4 hp; norm_num at this; linarith
  rw [hfc, hkm]
  rcases Nat.even_or_odd p with hpe | hpo <;> rcases Nat.even_or_odd q with hqe | hqo
  · rw [hpe.neg_one_pow, hqe.neg_one_pow, min_eq_right (by linarith)]
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · have h6 : 6 ≤ p := by
        obtain ⟨s, rfl⟩ := hpe; omega
      have hX6 : (64 : ℝ) ≤ 2 ^ p := by
        have := two_pow_ge p 6 h6; norm_num at this; linarith
      norm_num; nlinarith
    · have h2 : 2 ≤ q := by
        obtain ⟨s, rfl⟩ := hqe; omega
      have hY4 : (4 : ℝ) ≤ 2 ^ q := by
        have := two_pow_ge q 2 h2; norm_num at this; linarith
      nlinarith [mul_le_mul hX hY4 (by norm_num) (by linarith)]
  · rw [hpe.neg_one_pow, hqo.neg_one_pow, min_eq_right (by linarith)]
    nlinarith [mul_le_mul hX hY1 (by norm_num) (by linarith)]
  · rw [hpo.neg_one_pow, hqe.neg_one_pow, min_eq_left (by linarith)]
    have h5 : 5 ≤ p := by
      obtain ⟨s, rfl⟩ := hpo; omega
    have hX5 : (32 : ℝ) ≤ 2 ^ p := by
      have := two_pow_ge p 5 h5; norm_num at this; linarith
    nlinarith [mul_le_mul hX5 hY1 (by norm_num) (by linarith)]
  · rw [hpo.neg_one_pow, hqo.neg_one_pow, min_eq_left (by linarith)]
    have h5 : 5 ≤ p := by
      obtain ⟨s, rfl⟩ := hpo; omega
    have hX5 : (32 : ℝ) ≤ 2 ^ p := by
      have := two_pow_ge p 5 h5; norm_num at this; linarith
    have hY2 : (2 : ℝ) ≤ 2 ^ q := by
      have := two_pow_ge q 1 (by obtain ⟨s, rfl⟩ := hqo; omega); norm_num at this; linarith
    nlinarith [mul_le_mul hX5 hY2 (by norm_num) (by linarith)]

/-- The tail constant: `(40/43)⁶ · (20/9)² ≥ 3`. -/
theorem tail_const : (3 : ℝ) ≤ (40 / 43) ^ 6 * (20 / 9) ^ 2 := by norm_num

end Outerplanar.Full
