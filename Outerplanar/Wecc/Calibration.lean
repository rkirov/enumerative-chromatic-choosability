/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# Recovering reduced marginals even at forbidden configurations

Section 3.3 of MinorDichotomy.md. Two positive reduced densities f,g share
a nonnegative support factor P. Equality of the mass and one-site marginals
of Pf and Pg forces equality on the support if the log difference is unary.
A common extension of any two colours at any site upgrades the conclusion
to every configuration. Developed in this project.
-/

namespace Outerplanar.Wecc

open Finset Real

/-- The support of P allows any two colours at a site to be accompanied by
identical choices at all remaining sites. -/
def CommonExtension {ι α : Type} (P : (ι → α) → ℝ) : Prop :=
  ∀ i : ι, ∀ a b : α, ∃ x y : ι → α, 0 < P x ∧ 0 < P y ∧
    x i = a ∧ y i = b ∧ ∀ j, j ≠ i → x j = y j

/-- Off-support calibration. Marginal equality is expressed via test functions.
We use an explicit mass condition so the result also covers empty separators. -/
theorem reduced_marginal_unique {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq ι]
    (P f g : (ι → α) → ℝ) (hP : ∀ x, 0 ≤ P x)
    (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x)
    (hext : CommonExtension P) (hne : ∃ x, 0 < P x)
    (hmass : ∑ x, P x * f x = ∑ x, P x * g x)
    (hmarg : ∀ (i : ι) (u : α → ℝ),
      ∑ x, P x * f x * u (x i) = ∑ x, P x * g x * u (x i))
    (c : ℝ) (a : ι → α → ℝ)
    (hlog : ∀ x, log (f x) - log (g x) = c + ∑ i, a i (x i)) :
    f = g := by
  classical
  let d := fun x => P x * f x - P x * g x
  have hd : ∑ x, d x = 0 := by
    unfold d
    rw [sum_sub_distrib, hmass, sub_self]
  have hsingle (i : ι) : ∑ x, d x * a i (x i) = 0 := by
    simp only [d, sub_mul, sum_sub_distrib, hmarg i (a i), sub_self]
  have hz : (∑ x, d x * (log (f x) - log (g x))) = 0 := by
    simp_rw [hlog, mul_add, mul_sum]
    rw [sum_add_distrib, ← sum_mul, hd, zero_mul, zero_add, sum_comm]
    simp_rw [hsingle, sum_const_zero]
  have hstrict (x : ι → α) (hne : f x ≠ g x) :
      0 < (f x - g x) * (log (f x) - log (g x)) := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr h)
        (sub_neg.mpr (log_lt_log (hf x) h))
    · exact mul_pos (sub_pos.mpr h) (sub_pos.mpr (log_lt_log (hg x) h))
  have hterm (x : ι → α) :
      0 ≤ d x * (log (f x) - log (g x)) := by
    unfold d
    rw [← mul_sub, mul_assoc]
    by_cases h : f x = g x
    · simp [h]
    exact mul_nonneg (hP x) (hstrict x h).le
  have agree (x : ι → α) (hx : 0 < P x) : f x = g x := by
    by_contra h
    have hzero := (sum_eq_zero_iff_of_nonneg (fun i _ => hterm i)).mp hz x (mem_univ _)
    unfold d at hzero
    rw [← mul_sub, mul_assoc] at hzero
    exact (mul_pos hx (hstrict x h)).ne' hzero
  have const (i : ι) (u v : α) : a i u = a i v := by
    obtain ⟨x,y,hx,hy,hxu,hyv,hxy⟩ := hext i u v
    have Hx := hlog x
    have Hy := hlog y
    rw [agree x hx, ← add_sum_erase _ _ (mem_univ i), hxu] at Hx
    rw [agree y hy, ← add_sum_erase _ _ (mem_univ i), hyv] at Hy
    have rest : ∑ j ∈ univ.erase i, a j (x j) = ∑ j ∈ univ.erase i, a j (y j) :=
      sum_congr rfl fun j hj => congrArg (a j) (hxy j (ne_of_mem_erase hj))
    linarith only [Hx,Hy,rest]
  obtain ⟨y,hy⟩ := hne
  funext x
  have hh : log (f x) = log (g x) := by
    have H := hlog x
    rw [sum_congr rfl fun i _ => const i (x i) (y i), ← hlog y, agree y hy] at H
    linarith
  exact log_injOn_pos (hf x) (hg x) hh

end Outerplanar.Wecc

#print axioms Outerplanar.Wecc.reduced_marginal_unique
