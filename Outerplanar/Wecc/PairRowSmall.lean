/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.PairRowRect
import Outerplanar.Wecc.StripPath

/-!
# The pair-row inequality for every `k ≥ 4`

`prHyp_all`: `PRHyp k s t` for all `s ∈ [sLo k, ρ²]`, `t ∈ [tLo k, ρ]`, `k ≥ 4`, where
`ρ = (k - 1) / (k - 2)`.

* `k ≥ 6`: the hand proof `prHyp_big` on `[0.89, 1.5625] × [0.95, 1.25]`;
* `k = 5`: one rectangle certificate on `[5/6, 16/9] × [12/13, 4/3]`;
* `k = 4`: two rectangle certificates on `[7/10, 3/2] × [6/7, 3/2]` and
  `[3/2, 9/4] × [6/7, 3/2]`.

Each certificate gives affine H1/H2 plan families (rounded to `1/1000` from a least-squares fit
of the max-entropy plans at the corners) and, per corner and per plan entry, a 5-smooth tangent
point for the logarithm. All checks are `norm_num` on rationals.

## Provenance

`ai_research_notes/k24free/FABLE_SI_PATHS.md`, §5 (the pair-row inequality), refereed in
`ai_research_notes/k24free/REFEREE_SI_PATHS.md` (§5a–§5b). The certificates were generated
by Claude (2026-12-14) with a throwaway Python script (Sinkhorn max-entropy plans at the
corners, least-squares affine fit, nearest 5-smooth tangent points); they are self-contained,
since every check is done here by `norm_num`.

Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc

open Finset Real

/-- Rectangle certificate (worst corner slack 0.411). -/
theorem prHyp_four_a : ∀ s ∈ Set.Icc (7 / 10 : ℝ) (3 / 2 : ℝ), ∀ t ∈ Set.Icc (6 / 7 : ℝ) (3 / 2 : ℝ), PRHyp 4 s t :=
  prHyp_rect (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ((-129 / 250 : ℝ), (73 / 100 : ℝ), (557 / 1000 : ℝ)) ((51 / 500 : ℝ), (-189 / 1000 : ℝ), (687 / 1000 : ℝ)) ((493 / 1000 : ℝ), (71 / 250 : ℝ), (29 / 1000 : ℝ))
    ((-527 / 1000 : ℝ), (311 / 500 : ℝ), (671 / 1000 : ℝ)) ((111 / 1000 : ℝ), (83 / 125 : ℝ), (-43 / 250 : ℝ)) ((489 / 1000 : ℝ), (7 / 250 : ℝ), (287 / 1000 : ℝ))
    (smoothZ_pos _) (smoothZ_pos _) (logLo_le_log _) (logLo_le_log _)
    (cornerOK_of (by norm_num) (es := (0, 2, 3, 10, 0, 0)) (et := (5, 0, 0, 0, 3, 0))
      (E1 := ![(6, 0, 0, 0, 3, 1), (0, 0, 0, 0, 0, 0), (0, 0, 4, 8, 1, 0), (0, 0, 1, 0, 2, 0), (1, 2, 0, 0, 0, 2), (0, 4, 1, 9, 0, 0), (0, 0, 3, 1, 4, 0), (0, 4, 2, 11, 0, 0), (5, 0, 2, 0, 6, 0)])
      (E2 := ![(0, 0, 4, 4, 4, 0), (0, 0, 4, 1, 6, 0), (0, 5, 1, 11, 0, 0), (0, 0, 0, 0, 0, 0), (0, 1, 0, 2, 0, 0), (8, 0, 0, 0, 5, 0), (0, 0, 2, 3, 1, 0), (0, 5, 0, 6, 0, 1), (0, 3, 1, 7, 0, 0)])
      (by intro j; fin_cases j <;> norm_num [plan1v, aff])
      (by intro j; fin_cases j <;> norm_num [plan2v, aff])
      (by norm_num [Ufun, ent9LB, LBent, smoothZ, logUp, logLo, plan1v, plan2v, aff]))
    (cornerOK_of (by norm_num) (es := (0, 2, 3, 10, 0, 0)) (et := (5, 0, 0, 0, 3, 0))
      (E1 := ![(0, 3, 1, 7, 0, 0), (0, 0, 0, 0, 0, 0), (3, 3, 0, 0, 0, 3), (0, 0, 4, 9, 1, 0), (7, 0, 0, 0, 3, 1), (0, 1, 0, 2, 0, 0), (6, 3, 0, 0, 0, 5), (5, 0, 0, 0, 0, 2), (7, 0, 0, 0, 0, 3)])
      (E2 := ![(0, 0, 3, 7, 0, 0), (3, 1, 0, 0, 0, 2), (5, 0, 0, 0, 0, 2), (0, 0, 0, 0, 0, 0), (1, 5, 0, 0, 0, 4), (0, 0, 2, 3, 1, 0), (0, 4, 1, 9, 0, 0), (0, 2, 2, 8, 0, 0), (5, 0, 0, 0, 3, 0)])
      (by intro j; fin_cases j <;> norm_num [plan1v, aff])
      (by intro j; fin_cases j <;> norm_num [plan2v, aff])
      (by norm_num [Ufun, ent9LB, LBent, smoothZ, logUp, logLo, plan1v, plan2v, aff]))
    (cornerOK_of (by norm_num) (es := (0, 2, 3, 10, 0, 0)) (et := (5, 0, 0, 0, 3, 0))
      (E1 := ![(5, 4, 0, 0, 0, 5), (0, 0, 0, 0, 0, 0), (0, 4, 0, 7, 0, 0), (0, 0, 0, 0, 0, 0), (8, 2, 0, 0, 0, 5), (0, 2, 2, 8, 0, 0), (2, 0, 0, 0, 1, 0), (4, 0, 1, 0, 4, 0), (5, 0, 0, 0, 3, 0)])
      (E2 := ![(0, 1, 4, 11, 0, 0), (0, 4, 0, 8, 0, 0), (0, 0, 3, 5, 2, 0), (0, 0, 0, 0, 0, 0), (0, 1, 1, 4, 0, 0), (5, 0, 0, 0, 0, 2), (0, 2, 0, 0, 0, 1), (1, 2, 0, 0, 0, 2), (4, 0, 1, 0, 4, 0)])
      (by intro j; fin_cases j <;> norm_num [plan1v, aff])
      (by intro j; fin_cases j <;> norm_num [plan2v, aff])
      (by norm_num [Ufun, ent9LB, LBent, smoothZ, logUp, logLo, plan1v, plan2v, aff]))
    (cornerOK_of (by norm_num) (es := (0, 2, 3, 10, 0, 0)) (et := (5, 0, 0, 0, 3, 0))
      (E1 := ![(6, 0, 0, 0, 2, 1), (0, 0, 0, 0, 0, 0), (0, 0, 3, 0, 4, 0), (6, 0, 0, 0, 1, 2), (0, 0, 4, 3, 4, 0), (0, 3, 0, 5, 0, 0), (0, 2, 0, 3, 0, 0), (0, 4, 0, 6, 0, 0), (1, 0, 1, 0, 2, 0)])
      (E2 := ![(0, 2, 1, 5, 0, 0), (6, 0, 0, 0, 1, 2), (0, 2, 0, 3, 0, 0), (0, 0, 0, 0, 0, 0), (3, 1, 0, 0, 0, 2), (0, 4, 0, 6, 0, 0), (0, 0, 3, 0, 4, 0), (0, 3, 0, 5, 0, 0), (1, 0, 1, 0, 2, 0)])
      (by intro j; fin_cases j <;> norm_num [plan1v, aff])
      (by intro j; fin_cases j <;> norm_num [plan2v, aff])
      (by norm_num [Ufun, ent9LB, LBent, smoothZ, logUp, logLo, plan1v, plan2v, aff]))

/-- Rectangle certificate (worst corner slack 0.785). -/
theorem prHyp_four_b : ∀ s ∈ Set.Icc (3 / 2 : ℝ) (9 / 4 : ℝ), ∀ t ∈ Set.Icc (6 / 7 : ℝ) (3 / 2 : ℝ), PRHyp 4 s t :=
  prHyp_rect (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ((-689 / 1000 : ℝ), (297 / 500 : ℝ), (877 / 1000 : ℝ)) ((79 / 500 : ℝ), (-19 / 125 : ℝ), (591 / 1000 : ℝ)) ((61 / 125 : ℝ), (299 / 1000 : ℝ), (7 / 500 : ℝ))
    ((-599 / 1000 : ℝ), (43 / 100 : ℝ), (977 / 1000 : ℝ)) ((103 / 1000 : ℝ), (373 / 500 : ℝ), (-27 / 100 : ℝ)) ((63 / 125 : ℝ), (13 / 500 : ℝ), (139 / 500 : ℝ))
    (smoothZ_pos _) (smoothZ_pos _) (logLo_le_log _) (logLo_le_log _)
    (cornerOK_of (by norm_num) (es := (0, 1, 1, 3, 0, 0)) (et := (5, 0, 0, 0, 3, 0))
      (E1 := ![(0, 5, 0, 8, 0, 0), (0, 0, 0, 0, 0, 0), (4, 0, 0, 0, 2, 0), (6, 0, 1, 0, 6, 0), (7, 0, 0, 0, 3, 1), (8, 2, 0, 0, 0, 5), (4, 0, 0, 0, 3, 0), (5, 0, 0, 0, 0, 2), (0, 4, 2, 11, 0, 0)])
      (E2 := ![(0, 2, 2, 8, 0, 0), (0, 4, 2, 11, 0, 0), (6, 0, 1, 0, 5, 0), (0, 0, 0, 0, 0, 0), (0, 0, 2, 5, 0, 0), (3, 4, 0, 0, 0, 4), (0, 3, 0, 5, 0, 0), (2, 3, 0, 0, 0, 3), (4, 2, 0, 0, 0, 3)])
      (by intro j; fin_cases j <;> norm_num [plan1v, aff])
      (by intro j; fin_cases j <;> norm_num [plan2v, aff])
      (by norm_num [Ufun, ent9LB, LBent, smoothZ, logUp, logLo, plan1v, plan2v, aff]))
    (cornerOK_of (by norm_num) (es := (0, 1, 1, 3, 0, 0)) (et := (5, 0, 0, 0, 3, 0))
      (E1 := ![(0, 2, 1, 5, 0, 0), (0, 0, 0, 0, 0, 0), (3, 0, 0, 0, 1, 0), (0, 0, 4, 3, 5, 0), (0, 1, 2, 6, 0, 0), (8, 0, 0, 0, 1, 3), (5, 0, 0, 0, 1, 2), (6, 1, 0, 0, 0, 3), (0, 6, 1, 12, 0, 0)])
      (E2 := ![(1, 1, 0, 0, 0, 1), (2, 5, 0, 0, 0, 4), (1, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0), (2, 0, 0, 0, 0, 1), (1, 0, 3, 0, 5, 0), (8, 0, 0, 0, 1, 3), (0, 5, 0, 8, 0, 0), (8, 1, 0, 0, 0, 4)])
      (by intro j; fin_cases j <;> norm_num [plan1v, aff])
      (by intro j; fin_cases j <;> norm_num [plan2v, aff])
      (by norm_num [Ufun, ent9LB, LBent, smoothZ, logUp, logLo, plan1v, plan2v, aff]))
    (cornerOK_of (by norm_num) (es := (0, 1, 1, 3, 0, 0)) (et := (5, 0, 0, 0, 3, 0))
      (E1 := ![(0, 5, 0, 5, 0, 1), (0, 0, 0, 0, 0, 0), (0, 5, 2, 12, 0, 0), (0, 0, 4, 8, 1, 0), (3, 1, 0, 0, 0, 2), (2, 3, 0, 0, 0, 3), (0, 0, 4, 6, 2, 0), (0, 4, 0, 6, 0, 0), (4, 2, 0, 0, 0, 3)])
      (E2 := ![(0, 5, 0, 5, 0, 1), (0, 0, 4, 8, 1, 0), (0, 0, 4, 6, 2, 0), (0, 0, 0, 0, 0, 0), (3, 1, 0, 0, 0, 2), (0, 4, 0, 6, 0, 0), (0, 1, 0, 1, 0, 0), (2, 3, 0, 0, 0, 3), (0, 6, 0, 7, 0, 1)])
      (by intro j; fin_cases j <;> norm_num [plan1v, aff])
      (by intro j; fin_cases j <;> norm_num [plan2v, aff])
      (by norm_num [Ufun, ent9LB, LBent, smoothZ, logUp, logLo, plan1v, plan2v, aff]))
    (cornerOK_of (by norm_num) (es := (0, 1, 1, 3, 0, 0)) (et := (5, 0, 0, 0, 3, 0))
      (E1 := ![(0, 0, 3, 6, 0, 0), (0, 0, 0, 0, 0, 0), (2, 1, 0, 0, 0, 1), (0, 2, 1, 6, 0, 0), (5, 0, 0, 0, 3, 0), (0, 4, 0, 2, 0, 2), (0, 1, 4, 11, 0, 0), (6, 1, 0, 0, 0, 3), (8, 0, 0, 0, 5, 0)])
      (E2 := ![(0, 1, 4, 10, 0, 0), (0, 2, 4, 12, 0, 0), (4, 0, 0, 0, 2, 0), (0, 0, 0, 0, 0, 0), (0, 0, 3, 7, 0, 0), (0, 4, 0, 6, 0, 0), (2, 0, 0, 0, 1, 0), (7, 0, 0, 0, 3, 1), (0, 0, 4, 9, 0, 0)])
      (by intro j; fin_cases j <;> norm_num [plan1v, aff])
      (by intro j; fin_cases j <;> norm_num [plan2v, aff])
      (by norm_num [Ufun, ent9LB, LBent, smoothZ, logUp, logLo, plan1v, plan2v, aff]))

/-- Rectangle certificate (worst corner slack 0.498). -/
theorem prHyp_five : ∀ s ∈ Set.Icc (5 / 6 : ℝ) (16 / 9 : ℝ), ∀ t ∈ Set.Icc (12 / 13 : ℝ) (4 / 3 : ℝ), PRHyp 5 s t :=
  prHyp_rect (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ((-171 / 250 : ℝ), (179 / 250 : ℝ), (767 / 1000 : ℝ)) ((59 / 500 : ℝ), (-147 / 1000 : ℝ), (349 / 500 : ℝ)) ((597 / 1000 : ℝ), (43 / 200 : ℝ), (23 / 1000 : ℝ))
    ((-671 / 1000 : ℝ), (643 / 1000 : ℝ), (33 / 40 : ℝ)) ((57 / 500 : ℝ), (73 / 100 : ℝ), (-173 / 1000 : ℝ)) ((597 / 1000 : ℝ), (23 / 1000 : ℝ), (107 / 500 : ℝ))
    (smoothZ_pos _) (smoothZ_pos _) (logLo_le_log _) (logLo_le_log _)
    (cornerOK_of (by norm_num) (es := (0, 0, 3, 5, 1, 0)) (et := (0, 2, 0, 3, 0, 0))
      (E1 := ![(3, 5, 0, 0, 0, 5), (0, 0, 0, 0, 0, 0), (0, 2, 0, 1, 0, 1), (4, 0, 0, 0, 0, 2), (2, 0, 0, 0, 0, 1), (5, 4, 0, 0, 0, 5), (0, 4, 0, 2, 0, 2), (0, 4, 0, 4, 0, 1), (8, 0, 0, 0, 5, 0)])
      (E2 := ![(0, 0, 1, 3, 0, 0), (0, 2, 0, 4, 0, 0), (0, 6, 0, 10, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 4, 8, 1, 0), (3, 4, 0, 0, 0, 4), (7, 0, 0, 0, 0, 3), (3, 0, 2, 0, 5, 0), (0, 0, 2, 3, 1, 0)])
      (by intro j; fin_cases j <;> norm_num [plan1v, aff])
      (by intro j; fin_cases j <;> norm_num [plan2v, aff])
      (by norm_num [Ufun, ent9LB, LBent, smoothZ, logUp, logLo, plan1v, plan2v, aff]))
    (cornerOK_of (by norm_num) (es := (0, 0, 3, 5, 1, 0)) (et := (0, 2, 0, 3, 0, 0))
      (E1 := ![(1, 4, 0, 0, 0, 3), (0, 0, 0, 0, 0, 0), (0, 5, 0, 0, 0, 3), (0, 0, 0, 1, 0, 0), (0, 0, 0, 0, 0, 0), (0, 4, 0, 2, 0, 2), (8, 0, 0, 0, 4, 1), (0, 4, 0, 6, 0, 0), (0, 4, 0, 4, 0, 1)])
      (E2 := ![(2, 0, 2, 0, 4, 0), (0, 0, 1, 2, 0, 0), (0, 0, 3, 0, 4, 0), (0, 0, 0, 0, 0, 0), (0, 0, 1, 1, 1, 0), (1, 0, 3, 0, 5, 0), (3, 0, 2, 0, 5, 0), (0, 2, 0, 1, 0, 1), (7, 3, 0, 0, 0, 5)])
      (by intro j; fin_cases j <;> norm_num [plan1v, aff])
      (by intro j; fin_cases j <;> norm_num [plan2v, aff])
      (by norm_num [Ufun, ent9LB, LBent, smoothZ, logUp, logLo, plan1v, plan2v, aff]))
    (cornerOK_of (by norm_num) (es := (0, 0, 3, 5, 1, 0)) (et := (0, 2, 0, 3, 0, 0))
      (E1 := ![(0, 1, 1, 4, 0, 0), (0, 0, 0, 0, 0, 0), (2, 0, 0, 0, 0, 1), (0, 0, 2, 0, 3, 0), (0, 4, 0, 2, 0, 2), (0, 0, 3, 4, 2, 0), (0, 0, 3, 2, 3, 0), (0, 4, 0, 4, 0, 1), (0, 0, 4, 6, 2, 0)])
      (E2 := ![(0, 0, 4, 3, 4, 0), (3, 0, 1, 0, 4, 0), (0, 0, 1, 3, 0, 0), (0, 0, 0, 0, 0, 0), (0, 2, 0, 1, 0, 1), (0, 6, 0, 7, 0, 1), (0, 6, 0, 2, 0, 3), (0, 0, 4, 8, 1, 0), (1, 0, 3, 0, 5, 0)])
      (by intro j; fin_cases j <;> norm_num [plan1v, aff])
      (by intro j; fin_cases j <;> norm_num [plan2v, aff])
      (by norm_num [Ufun, ent9LB, LBent, smoothZ, logUp, logLo, plan1v, plan2v, aff]))
    (cornerOK_of (by norm_num) (es := (0, 0, 3, 5, 1, 0)) (et := (0, 2, 0, 3, 0, 0))
      (E1 := ![(0, 4, 0, 1, 0, 2), (0, 0, 0, 0, 0, 0), (0, 1, 4, 10, 0, 0), (6, 0, 0, 0, 4, 0), (0, 4, 0, 4, 0, 1), (0, 3, 0, 5, 0, 0), (0, 0, 3, 7, 0, 0), (0, 0, 1, 2, 0, 0), (8, 0, 0, 0, 5, 0)])
      (E2 := ![(7, 0, 0, 0, 4, 0), (5, 0, 0, 0, 3, 0), (0, 6, 0, 2, 0, 3), (0, 0, 0, 0, 0, 0), (6, 2, 0, 0, 0, 4), (8, 0, 0, 0, 2, 2), (0, 0, 1, 2, 0, 0), (0, 6, 1, 12, 0, 0), (5, 0, 2, 0, 6, 0)])
      (by intro j; fin_cases j <;> norm_num [plan1v, aff])
      (by intro j; fin_cases j <;> norm_num [plan2v, aff])
      (by norm_num [Ufun, ent9LB, LBent, smoothZ, logUp, logLo, plan1v, plan2v, aff]))

theorem tLo_eq (k : ℕ) : tLo k = ((k : ℝ) - 1) * ((k : ℝ) - 2) / ((k : ℝ) - 1 + ((k : ℝ) - 2) ^ 2) := by
  simp only [tLo, pD_succ, pA_succ, pD_zero, pA_zero]; ring_nf

theorem sLo_eq (k : ℕ) : sLo k = ((k : ℝ) - 1) / (rho k ^ 2 + (k : ℝ) - 2) := rfl

/-- The box of `prHyp_big` contains the parameter range for `k ≥ 6`. -/
theorem range_six {k : ℕ} (hk : 6 ≤ k) :
    89 / 100 ≤ sLo k ∧ rho k ^ 2 ≤ 25 / 16 ∧ 95 / 100 ≤ tLo k ∧ rho k ≤ 5 / 4 := by
  have hk' : (6 : ℝ) ≤ k := by exact_mod_cast hk
  have hr : rho k ≤ 5 / 4 := by
    rw [rho, div_le_iff₀ (by linarith)]; linarith
  have hr1 : 1 ≤ rho k := rho_ge_one (by omega)
  have hr2 : rho k ^ 2 ≤ 25 / 16 := by nlinarith
  refine ⟨?_, hr2, ?_, hr⟩
  · rw [sLo_eq, le_div_iff₀ (by nlinarith)]; nlinarith
  · rw [tLo_eq, le_div_iff₀ (by nlinarith)]; nlinarith

/-- **The pair-row inequality** for every `k ≥ 4` on the range used by the path chain. -/
theorem prHyp_all {k : ℕ} (hk : 4 ≤ k) :
    ∀ s ∈ Set.Icc (sLo k) (rho k ^ 2), ∀ t ∈ Set.Icc (tLo k) (rho k), PRHyp k s t := by
  intro s hs t ht
  rcases (show k = 4 ∨ k = 5 ∨ 6 ≤ k by omega) with rfl | rfl | h6
  · have e1 : sLo 4 = 12 / 17 := by
      rw [sLo_eq, rho]; norm_num
    have e2 : rho 4 = 3 / 2 := by rw [rho]; norm_num
    have e3 : tLo 4 = 6 / 7 := by rw [tLo_eq]; norm_num
    rw [e1, e2] at hs
    rw [e3, e2] at ht
    rcases le_total s (3 / 2) with h | h
    · exact prHyp_four_a s ⟨by linarith [hs.1], h⟩ t ht
    · exact prHyp_four_b s ⟨h, by linarith [hs.2]⟩ t ht
  · have e1 : sLo 5 = 36 / 43 := by
      rw [sLo_eq, rho]; norm_num
    have e2 : rho 5 = 4 / 3 := by rw [rho]; norm_num
    have e3 : tLo 5 = 12 / 13 := by rw [tLo_eq]; norm_num
    rw [e1, e2] at hs
    rw [e3, e2] at ht
    exact prHyp_five s ⟨by linarith [hs.1], by linarith [hs.2]⟩ t ht
  · obtain ⟨h1, h2, h3, h4⟩ := range_six h6
    exact prHyp_big h6 (by linarith [hs.1]) (by linarith [hs.2]) (by linarith [ht.1])
      (by linarith [ht.2])

end Outerplanar.Wecc
