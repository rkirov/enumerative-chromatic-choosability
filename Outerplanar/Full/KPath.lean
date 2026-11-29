/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.Index
import Outerplanar.PathSum

/-!
# Paths of D1 and DX edges dominate powers of `K = J − I` (milestone M4)

In enumerations aligned along a path (a common colour of two consecutive lists has the same index),
the minimum of D1 and of DX is at least `K = J − I` off the diagonal: the seventh cell of a DX edge is
a diagonal cell. Hence a path of `n` such edges dominates `Kⁿ = d_n J + (−1)ⁿ I`, with
`d_n = (2ⁿ − (−1)ⁿ)/3` (the notation of `coord/tasks/R11-gaps/REPORT.md`).

* `KDom S T W A` — `W ≥ A` on the cells `(α a, β b)`, `a ≠ b`, of aligned enumerations;
  `Dominant.kDom`, `DomX.kDom`;
* `kpow n a b` — the entries of `Kⁿ`; `kpow_succ`, `kpow_nonneg`;
* **`path_kpow`** — for every enumeration `α` of the first list there is an enumeration `β` of the
  last one with `faceSum ≥ (∏ A) · Kⁿ` entrywise;
* `lemmaA1_two` — **Lemma A1(2)** of the note: a path of two edges dominates `J + I` (the
  permutation of the note is the identity in aligned enumerations);
* **`oddFace_dom`** — **component C8.1**: an odd face (`m` odd interior vertices count, length
  `m + 2`) whose sides are all D1 or DX gives D1 on its root, since `d_{m+1} = faceConst3 m`.

Part of the formalization of the full outerplanar 3-ECC proof (agy, 2026-11-28 interactive session;
`ai_research_notes/OUTERPLANAR_FULL_3ECC_2026-11-28.md`; the `K`-power form follows the R11-gaps
worker). Formal statements new to this project; formalized by Claude.
-/

namespace Outerplanar.Full

open Finset

variable {S T : Finset ℕ} {W : ℕ → ℕ → ℝ} {A : ℝ}

/-- `W` dominates `A · K` in every pair of aligned enumerations. -/
def KDom (S T : Finset ℕ) (W : ℕ → ℕ → ℝ) (A : ℝ) : Prop :=
  ∀ α β : Fin 3 → ℕ, Function.Injective α → Function.Injective β → (∀ a, α a ∈ S) →
    (∀ b, β b ∈ T) → (∀ a b, β b = α a → a = b) → ∀ a b, a ≠ b → A ≤ W (α a) (β b)

theorem Dominant.kDom (h : Dominant S T W A) : KDom S T W A :=
  fun _ _ _ _ hαm hβm hal a b hab => h _ (hαm a) _ (hβm b) fun e => hab (hal a b e.symm)

theorem DomX.kDom (hS : S.card = 3) (hT : T.card = 3) (h : DomX S T W A) (hA : 0 ≤ A) :
    KDom S T W A := by
  intro α β hα hβ hαm hβm hal a b hab
  have hne : α a ≠ β b := fun e => hab (hal a b e.symm)
  refine le_trans ?_ (h.2 _ (hαm a) _ (hβm b) hne)
  have hm : Matched S T (fun k => α (offPair k).1) (fun k => β (offPair k).2) :=
    ⟨α, β, hα, hβ, hαm, hβm, fun x y hxy =>
      ⟨offIdx x y, by show α (offPair (offIdx x y)).1 = α x; rw [offPair_offIdx x y hxy],
        by show β (offPair (offIdx x y)).2 = β y; rw [offPair_offIdx x y hxy]⟩⟩
  have hpq : ∀ k, α (offPair k).1 ≠ β (offPair k).2 := fun k e =>
    offPair_ne k (hal _ _ e.symm)
  have h7 := matched_not_seventh hS hT h.1 hm hpq (offIdx a b)
  have h7' : ¬ (α a ∉ T ∧ β b ∉ S) := by
    have := h7; rwa [show offPair (offIdx a b) = (a, b) from offPair_offIdx a b hab] at this
  have : 1 ≤ dxMin S T (α a) (β b) := by
    unfold dxMin
    split_ifs <;> first | (exfalso; tauto) | norm_num
  nlinarith

/-! ### Powers of `K` -/

/-- The entries of `Kⁿ`, `K = J − I` on `Fin 3`. -/
noncomputable def kpow (n : ℕ) (a b : Fin 3) : ℝ :=
  ((2 : ℝ) ^ n - (-1) ^ n) / 3 + (-1) ^ n * (if a = b then 1 else 0)

theorem kpow_succ (n : ℕ) (a b : Fin 3) :
    kpow (n + 1) a b = ∑ s, (if a = s then 0 else 1) * kpow n s b := by
  simp only [kpow, Fin.sum_univ_three, pow_succ]
  fin_cases a <;> fin_cases b <;> simp <;> ring

theorem kpow_nonneg (n : ℕ) (a b : Fin 3) : 0 ≤ kpow n a b := by
  unfold kpow
  have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  rcases neg_one_pow_eq_or ℝ n with h | h
  · rw [h]; split_ifs <;> linarith
  · rw [h]
    have hn : n ≠ 0 := by rintro rfl; norm_num at h
    have h2 : (2 : ℝ) ≤ 2 ^ n := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (Nat.one_le_iff_ne_zero.mpr hn)
    split_ifs <;> linarith

/-! ### Paths -/

theorem faceSum_zero (Li : Fin 0 → Finset ℕ) (E : Fin 1 → ℕ → ℕ → ℝ) (c d : ℕ) :
    faceSum Li (fun _ _ => 1) E c d = E 0 c d := by
  simp [faceSum, pathCol, Fin.snoc]

theorem pathList_tail {m : ℕ} (Lu Lv : Finset ℕ) (Li : Fin (m + 1) → Finset ℕ) (j : Fin (m + 2)) :
    pathList (Li 0) Lv (Fin.tail Li) j = pathList Lu Lv Li j.succ := by
  simp only [pathList, Fin.cons_succ]
  rw [Fin.cons_snoc_eq_snoc_cons, Fin.cons_self_tail]

theorem pathList_zero {m : ℕ} (Lu Lv : Finset ℕ) (Li : Fin m → Finset ℕ) :
    pathList Lu Lv Li (Fin.castSucc 0) = Lu := by
  simp [pathList]

theorem pathList_one {m : ℕ} (Lu Lv : Finset ℕ) (Li : Fin (m + 1) → Finset ℕ) :
    pathList Lu Lv Li (Fin.succ 0) = Li 0 := by
  simp only [pathList, Fin.cons_succ]
  exact Fin.snoc_castSucc (α := fun _ => Finset ℕ) (p := Li) (x := Lv) (i := 0)

theorem pathList_one' (Lu Lv : Finset ℕ) (Li : Fin 0 → Finset ℕ) :
    pathList Lu Lv Li (Fin.succ 0) = Lv := by
  simp [pathList, Fin.snoc]

/-- **A path of D1 and DX edges dominates `Kⁿ`**, in an enumeration of the last list aligned
along the path. -/
theorem path_kpow : ∀ (m : ℕ) (Lu Lv : Finset ℕ) (Li : Fin m → Finset ℕ), Lu.card = 3 →
    Lv.card = 3 → (∀ j, (Li j).card = 3) → ∀ (E : Fin (m + 1) → ℕ → ℕ → ℝ),
    (∀ j c d, 0 ≤ E j c d) → ∀ (A : Fin (m + 1) → ℝ), (∀ j, 0 ≤ A j) →
    (∀ j, KDom (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j)) →
    ∀ α : Fin 3 → ℕ, Function.Injective α → (∀ a, α a ∈ Lu) →
    ∃ β : Fin 3 → ℕ, Function.Injective β ∧ (∀ b, β b ∈ Lv) ∧
      ∀ a b, (∏ j, A j) * kpow (m + 1) a b ≤ faceSum Li (fun _ _ => 1) E (α a) (β b)
  | 0, Lu, Lv, Li, hLu, hLv, hLi, E, hE0, A, hA, hK, α, hα, hαm => by
    obtain ⟨β, hβ, hβm, hβa⟩ := exists_aligned hLv hα
    refine ⟨β, hβ, hβm, fun a b => ?_⟩
    rw [faceSum_zero, Fin.prod_univ_one]
    have hK0 := hK 0
    rw [pathList_zero, pathList_one'] at hK0
    by_cases hab : a = b
    · subst hab
      simp only [kpow, ite_true]
      norm_num
      exact hE0 _ _ _
    · have := hK0 α β hα hβ hαm hβm (fun a b e => hβa b a e) a b hab
      simp only [kpow, hab, ite_false]
      norm_num
      exact this
  | m + 1, Lu, Lv, Li, hLu, hLv, hLi, E, hE0, A, hA, hK, α, hα, hαm => by
    obtain ⟨γ, hγ, hγm, hγa⟩ := exists_aligned (hLi 0) hα
    obtain ⟨β, hβ, hβm, hb⟩ := path_kpow m (Li 0) Lv (Fin.tail Li) (hLi 0) hLv
      (fun j => hLi j.succ) (Fin.tail E) (fun j => hE0 j.succ) (Fin.tail A) (fun j => hA j.succ)
      (fun j => by
        have := hK j.succ
        rw [← Fin.succ_castSucc, ← pathList_tail Lu Lv Li, ← pathList_tail Lu Lv Li] at this
        exact this) γ hγ hγm
    refine ⟨β, hβ, hβm, fun a b => ?_⟩
    have hK0 := hK 0
    rw [pathList_zero, pathList_one] at hK0
    have hedge : ∀ s, A 0 * (if a = s then 0 else 1) ≤ E 0 (α a) (γ s) := fun s => by
      split_ifs with has
      · simpa using hE0 0 (α a) (γ s)
      · rw [mul_one]
        exact hK0 α γ hα hγ hαm hγm (fun a b e => hγa b a e) a s has
    have hpT : 0 ≤ ∏ j, Fin.tail A j := prod_nonneg fun j _ => hA j.succ
    rw [faceSum_succ, sum_enum (hLi 0) hγ hγm, Fin.prod_univ_succ, kpow_succ, mul_sum]
    refine sum_le_sum fun s _ => ?_
    have h1 := hb s b
    calc (A 0 * ∏ i : Fin (m + 1), A i.succ) * ((if a = s then 0 else 1) * kpow (m + 1) s b)
        = (A 0 * (if a = s then 0 else 1)) * ((∏ j, Fin.tail A j) * kpow (m + 1) s b) := by
          simp only [Fin.tail]; ring
      _ ≤ E 0 (α a) (γ s) * faceSum (Fin.tail Li) (fun _ _ => 1) (Fin.tail E) (γ s) (β b) :=
          mul_le_mul (hedge s) h1 (mul_nonneg hpT (kpow_nonneg _ _ _)) (hE0 _ _ _)

/-- **Lemma A1(2)**: a path of two D1 or DX edges dominates `J + I`. -/
theorem lemmaA1_two (a b : Fin 3) : kpow 2 a b = 1 + (if a = b then 1 else 0) := by
  simp only [kpow]; norm_num

/-- **Component C8.1: odd faces of D1 and DX sides give D1.** -/
theorem oddFace_dom {m : ℕ} (hm : Odd m) (Lu Lv : Finset ℕ) (Li : Fin m → Finset ℕ)
    (hLu : Lu.card = 3) (hLv : Lv.card = 3) (hLi : ∀ j, (Li j).card = 3)
    (E : Fin (m + 1) → ℕ → ℕ → ℝ) (hE0 : ∀ j c d, 0 ≤ E j c d) (A : Fin (m + 1) → ℝ)
    (hA : ∀ j, 0 ≤ A j)
    (hK : ∀ j, KDom (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j)) :
    Dominant Lu Lv (faceSum Li (fun _ _ => 1) E) (faceConst3 m * ∏ j, A j) := by
  obtain ⟨α, hα, hαm⟩ := exists_enum hLu
  obtain ⟨β, hβ, hβm, hb⟩ := path_kpow m Lu Lv Li hLu hLv hLi E hE0 A hA hK α hα hαm
  intro c hc d hd _
  obtain ⟨a, rfl⟩ := exists_idx hLu hα hαm hc
  obtain ⟨b, rfl⟩ := exists_idx hLv hβ hβm hd
  refine le_trans ?_ (hb a b)
  have hev : Even (m + 1) := hm.add_one
  have hk : faceConst3 m ≤ kpow (m + 1) a b := by
    unfold kpow faceConst3
    rw [hev.neg_one_pow]
    push_cast
    split_ifs <;> norm_num
  have hP : 0 ≤ ∏ j, A j := prod_nonneg fun j _ => hA j
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hk hP

end Outerplanar.Full
