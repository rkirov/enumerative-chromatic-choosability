/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.K2n

/-!
# The hub profile of a weighted path

A path strip is `x – z₀ – z₁ – … – z_m – y` (`m + 1` interior vertices). With lists `L j` and
weights `ω j` on the interior vertices, its *profile* `pathW m L ω c d` is the weighted number of
proper colourings of `z₀, …, z_m` with `z₀ ≠ c` and `z_m ≠ d`. It is computed by peeling the last
vertex:

  `pathW (m + 1) L ω c d = Σ_{e ∈ L_last, e ≠ d} pathW m L' ω' c e · ω_last e`.

* `sum_pathCols` — the profile is the weighted sum over the proper colourings of the path;
* `pathW_const` — for constant lists `range k` and unit weights the profile is `pD k m` on the
  diagonal and `pA k m` off it, with `pD (m + 1) = (k - 1) pA m`,
  `pA (m + 1) = pD m + (k - 2) pA m`;
* `pathW_pos` — the profile is positive for `k ≥ 3`;
* `pD_sub_pA`, `pRatio_mem` — `pD m - pA m = (-1)ᵐ`, and the ratio `pD m / pA m` lies in
  `[pD 1 / pA 1, (k - 1) / (k - 2)]`.

## Provenance

`ai_research_notes/k24free/FABLE_SI_PATHS.md`, §1 (path constants `A_m`, `D_m`, their
recurrences), refereed in `ai_research_notes/k24free/REFEREE_SI_PATHS.md` (§4, the range of
`t_j`) (2026-11 AI research collaboration on this repository).

Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc

open Finset

/-- The hub profile of the path `x – z₀ – … – z_m – y`. -/
noncomputable def pathW : (m : ℕ) → (Fin (m + 1) → Finset ℕ) → (Fin (m + 1) → ℕ → ℝ) →
    ℕ → ℕ → ℝ
  | 0, L, ω => oneW (L 0) (ω 0)
  | m + 1, L, ω => fun c d => ∑ e ∈ L (Fin.last (m + 1)) with e ≠ d,
      pathW m (fun j => L j.castSucc) (fun j => ω j.castSucc) c e * ω (Fin.last (m + 1)) e

theorem pathW_zero (L : Fin 1 → Finset ℕ) (ω : Fin 1 → ℕ → ℝ) :
    pathW 0 L ω = oneW (L 0) (ω 0) := rfl

theorem pathW_succ {m : ℕ} (L : Fin (m + 2) → Finset ℕ) (ω : Fin (m + 2) → ℕ → ℝ) (c d : ℕ) :
    pathW (m + 1) L ω c d = ∑ e ∈ L (Fin.last (m + 1)) with e ≠ d,
      pathW m (fun j => L j.castSucc) (fun j => ω j.castSucc) c e * ω (Fin.last (m + 1)) e := rfl

/-! ### Positivity -/

theorem pathW_pos {k : ℕ} (hk : 3 ≤ k) : ∀ (m : ℕ) (L : Fin (m + 1) → Finset ℕ)
    (ω : Fin (m + 1) → ℕ → ℝ), (∀ j, (L j).card = k) → (∀ j, ∀ e ∈ L j, 0 < ω j e) →
    ∀ c d, 0 < pathW m L ω c d
  | 0, L, ω, hL, hω, c, d => oneW_pos_of_card hk (hL 0) (hω 0) c d
  | m + 1, L, ω, hL, hω, c, d => by
    rw [pathW_succ]
    refine Finset.sum_pos (fun e he => mul_pos (pathW_pos hk m _ _ (fun j => hL _)
      (fun j => hω _) c e) (hω _ e (mem_filter.mp he).1)) ?_
    refine Finset.Nonempty.mono (fun e he => ?_) (?_ : ((L (Fin.last (m + 1))).erase d).Nonempty)
    · exact mem_filter.mpr ⟨(mem_erase.mp he).2, (mem_erase.mp he).1⟩
    · rw [← Finset.card_pos]
      have := Finset.pred_card_le_card_erase (s := L (Fin.last (m + 1))) (a := d)
      rw [hL] at this
      omega

/-! ### The constant profile -/

/-- The pair `(D, A)` of constants of a path with `m + 1` interior vertices. -/
noncomputable def pDA (k : ℕ) : ℕ → ℝ × ℝ
  | 0 => ((k : ℝ) - 1, (k : ℝ) - 2)
  | m + 1 => (((k : ℝ) - 1) * (pDA k m).2, (pDA k m).1 + ((k : ℝ) - 2) * (pDA k m).2)

/-- The diagonal constant `D` of a path with `m + 1` interior vertices. -/
noncomputable def pD (k m : ℕ) : ℝ := (pDA k m).1

/-- The off-diagonal constant `A` of a path with `m + 1` interior vertices. -/
noncomputable def pA (k m : ℕ) : ℝ := (pDA k m).2

theorem pD_zero (k : ℕ) : pD k 0 = (k : ℝ) - 1 := rfl
theorem pA_zero (k : ℕ) : pA k 0 = (k : ℝ) - 2 := rfl
theorem pD_succ (k m : ℕ) : pD k (m + 1) = ((k : ℝ) - 1) * pA k m := rfl
theorem pA_succ (k m : ℕ) : pA k (m + 1) = pD k m + ((k : ℝ) - 2) * pA k m := rfl

theorem pathW_const {k : ℕ} (hk : 2 ≤ k) : ∀ (m : ℕ) {c d : ℕ}, c ∈ range k → d ∈ range k →
    pathW m (fun _ => range k) (fun _ _ => 1) c d = if c = d then pD k m else pA k m
  | 0, c, d, hc, hd => by
    rw [pathW_zero, oneW_const hc hd, pD_zero, pA_zero]
  | m + 1, c, d, hc, hd => by
    rw [pathW_succ]
    have h : ∀ e ∈ (range k).filter (fun e => e ≠ d),
        pathW m (fun _ => range k) (fun _ _ => (1 : ℝ)) c e * 1
          = (if e = c then pD k m else pA k m) := by
      intro e he
      rw [mul_one, pathW_const hk m hc (mem_filter.mp he).1]
      by_cases hce : c = e
      · subst hce; simp
      · rw [ite_eq_right hce, ite_eq_right (Ne.symm hce)]
    rw [Finset.sum_congr rfl h, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, pD_succ, pA_succ]
    by_cases hcd : c = d
    · subst hcd
      rw [ite_eq_left rfl]
      have e1 : ((range k).filter (fun e => e ≠ c)).filter (fun e => e = c) = ∅ := by
        ext e; simp only [mem_filter, Finset.notMem_empty, iff_false]; tauto
      have e2 : ((range k).filter (fun e => e ≠ c)).filter (fun e => ¬ e = c) = (range k).erase c := by
        ext e; simp only [mem_filter, mem_erase]; tauto
      rw [e1, e2, card_erase_of_mem hc, card_range, card_empty, Nat.cast_sub (by omega)]
      push_cast; ring
    · rw [ite_eq_right hcd]
      have e1 : ((range k).filter (fun e => e ≠ d)).filter (fun e => e = c) = {c} := by
        ext e; simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro rfl; exact ⟨⟨hc, hcd⟩, rfl⟩
      have e2 : ((range k).filter (fun e => e ≠ d)).filter (fun e => ¬ e = c)
          = ((range k).erase d).erase c := by
        ext e; simp only [mem_filter, mem_erase]; tauto
      rw [e1, e2, card_erase_of_mem (mem_erase.mpr ⟨hcd, hc⟩), card_erase_of_mem hd, card_range,
        card_singleton, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring

/-! ### The ratio `D / A` -/

theorem pD_sub_pA (k : ℕ) : ∀ m, pD k m - pA k m = (-1) ^ m
  | 0 => by rw [pD_zero, pA_zero]; ring
  | m + 1 => by
    rw [pD_succ, pA_succ, pow_succ, ← pD_sub_pA k m]; ring

theorem pA_pos_and {k : ℕ} (hk : 3 ≤ k) : ∀ m, 0 < pD k m ∧ 1 ≤ pA k m
  | 0 => by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    rw [pD_zero, pA_zero]; constructor <;> linarith
  | m + 1 => by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    obtain ⟨h1, h2⟩ := pA_pos_and hk m
    rw [pD_succ, pA_succ]
    constructor <;> nlinarith

theorem pA_pos {k : ℕ} (hk : 3 ≤ k) (m : ℕ) : 0 < pA k m := by
  linarith [(pA_pos_and hk m).2]

theorem pD_pos {k : ℕ} (hk : 3 ≤ k) (m : ℕ) : 0 < pD k m := (pA_pos_and hk m).1

theorem pA_mono {k : ℕ} (hk : 3 ≤ k) : ∀ m, pA k m ≤ pA k (m + 1) := by
  intro m
  have : (3 : ℝ) ≤ k := by exact_mod_cast hk
  rw [pA_succ]
  nlinarith [pD_pos hk m, pA_pos hk m]

theorem pA_mono' {k : ℕ} (hk : 3 ≤ k) {m n : ℕ} (h : m ≤ n) : pA k m ≤ pA k n := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans (pA_mono hk n)

/-- `ρ = (k - 1) / (k - 2)`, the ratio of a one-vertex strip. -/
noncomputable def rho (k : ℕ) : ℝ := ((k : ℝ) - 1) / ((k : ℝ) - 2)

/-- The smallest ratio, that of a two-vertex strip. -/
noncomputable def tLo (k : ℕ) : ℝ := pD k 1 / pA k 1

theorem pRatio_eq {k : ℕ} (hk : 3 ≤ k) (m : ℕ) : pD k m / pA k m = 1 + (-1) ^ m / pA k m := by
  have := pA_pos hk m
  rw [← pD_sub_pA k m]
  field_simp
  ring

theorem pRatio_mem {k : ℕ} (hk : 3 ≤ k) (m : ℕ) :
    tLo k ≤ pD k m / pA k m ∧ pD k m / pA k m ≤ rho k := by
  have hA0 := pA_pos hk 0
  have hA1 := pA_pos hk 1
  have hAm := pA_pos hk m
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hrho : rho k = 1 + (-1) ^ 0 / pA k 0 := by
    have h2 : (k : ℝ) - 2 ≠ 0 := by linarith
    rw [rho, pA_zero]; field_simp; ring
  have htLo : tLo k = 1 + (-1) ^ 1 / pA k 1 := pRatio_eq hk 1
  rw [pRatio_eq hk m, hrho, htLo]
  rcases neg_one_pow_eq_or ℝ m with h | h
  · rw [h]
    constructor
    · have : (-1 : ℝ) ^ 1 / pA k 1 ≤ 0 := by rw [pow_one]; exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hA1.le
      have : 0 ≤ 1 / pA k m := by positivity
      linarith
    · rw [pow_zero]
      have := pA_mono' hk (Nat.zero_le m)
      have : 1 / pA k m ≤ 1 / pA k 0 := one_div_le_one_div_of_le hA0 this
      linarith
  · rw [h]
    have hm : m ≠ 0 := by rintro rfl; norm_num at h
    constructor
    · rw [pow_one]
      have := pA_mono' hk (show 1 ≤ m by omega)
      have : 1 / pA k m ≤ 1 / pA k 1 := one_div_le_one_div_of_le hA1 this
      rw [neg_div, neg_div]
      linarith
    · rw [pow_zero]
      have : (-1 : ℝ) / pA k m ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hAm.le
      have : 0 ≤ 1 / pA k 0 := by positivity
      linarith

/-! ### The profile counts the colourings of the path -/

/-- The proper colourings of `z₀, …, z_m` from the lists `L` with `z₀ ≠ c` and `z_m ≠ d`. -/
def pathCols (m : ℕ) (L : Fin (m + 1) → Finset ℕ) (c d : ℕ) : Finset (Fin (m + 1) → ℕ) :=
  (Fintype.piFinset L).filter fun g =>
    g 0 ≠ c ∧ g (Fin.last m) ≠ d ∧ ∀ j : Fin m, g j.castSucc ≠ g j.succ

theorem sum_pathCols : ∀ (m : ℕ) (L : Fin (m + 1) → Finset ℕ) (ω : Fin (m + 1) → ℕ → ℝ)
    (c d : ℕ), ∑ g ∈ pathCols m L c d, ∏ j, ω j (g j) = pathW m L ω c d
  | 0, L, ω, c, d => by
    rw [pathW_zero, oneW]
    symm
    refine Finset.sum_nbij' (fun e => fun _ => e) (fun g => g 0) ?_ ?_ ?_ ?_ ?_
    · intro e he
      rw [mem_filter] at he
      simp only [pathCols, mem_filter, Fintype.mem_piFinset]
      refine ⟨fun j => ?_, he.2.1, he.2.2, fun j => j.elim0⟩
      rw [Fin.fin_one_eq_zero j]; exact he.1
    · intro g hg
      simp only [pathCols, mem_filter, Fintype.mem_piFinset] at hg
      exact mem_filter.mpr ⟨hg.1 0, hg.2.1, hg.2.2.1⟩
    · intro e _; rfl
    · intro g _; funext j; rw [Fin.fin_one_eq_zero j]
    · intro e _; simp
  | m + 1, L, ω, c, d => by
    rw [pathW_succ]
    simp_rw [← sum_pathCols m, Finset.sum_mul]
    rw [Finset.sum_sigma']
    symm
    refine Finset.sum_nbij' (fun p => Fin.snoc p.2 p.1) (fun g => ⟨g (Fin.last _), Fin.init g⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨e, h⟩ hp
      simp only [mem_sigma, mem_filter, pathCols, Fintype.mem_piFinset] at hp
      obtain ⟨⟨he, hed⟩, hh, hc, hlast, hadj⟩ := hp
      simp only [pathCols, mem_filter, Fintype.mem_piFinset]
      refine ⟨fun j => ?_, ?_, ?_, fun j => ?_⟩
      · refine Fin.lastCases ?_ (fun j => ?_) j
        · simpa using he
        · simpa using hh j
      · have : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
        rw [this, Fin.snoc_castSucc]; exact hc
      · simpa using hed
      · refine Fin.lastCases ?_ (fun j => ?_) j
        · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
          exact hlast
        · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
          exact hadj j
    · intro g hg
      simp only [pathCols, mem_filter, Fintype.mem_piFinset] at hg
      obtain ⟨hL, hc, hd, hadj⟩ := hg
      simp only [mem_sigma, mem_filter, pathCols, Fintype.mem_piFinset]
      refine ⟨⟨hL _, hd⟩, fun j => hL _, hc, ?_, fun j => ?_⟩
      · have := hadj (Fin.last m)
        simpa [Fin.init] using this
      · have := hadj j.castSucc
        simpa [Fin.init] using this
    · rintro ⟨e, h⟩ _
      simp
    · intro g _
      simp
    · rintro ⟨e, h⟩ _
      conv_rhs => rw [Fin.prod_univ_castSucc]
      simp

end Outerplanar.Wecc
