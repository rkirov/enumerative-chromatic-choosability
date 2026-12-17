/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.WheelSpokeMass

/-!
# Wheels with a replaced spoke: the rim strips (Lemma R′)

`RimFacts k m j` collects the masses of rim strip `j` of `wheelSpoke p m` in the form
`k (A_sp n D_j (a_R + d_R) + D_sp B_E)` and `k (A_sp n A_j (n - 1) a_R + D_sp B_N)` with the
inequalities that `rim_ratio_bounds` needs. Proved for the strips away from the replaced spoke
(`rimFacts_far`) and for the two strips at its rim end (`rimFacts_pl`, `rimFacts_l`).

## Provenance

`ai_research_notes/k24free/FABLE_WHEELS.md`, §5.1 (Lemma R′), used in
`ai_research_notes/k24free/FABLE_CHAINS.md`, §5 (Theorem W★ with a replaced spoke); refereed in
`ai_research_notes/k24free/REFEREE_WHEELS.md` and `ai_research_notes/k24free/REFEREE_CHAINS.md`
(2026-12 AI research collaboration on this repository).

Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc

open Finset

/-- The profile constants of the edges of `wheelSpoke p m`. -/
noncomputable abbrev spDf (k : ℕ) {p : ℕ} (m : Option (Fin (p + 2)) → ℕ) :
    Option (Fin (p + 2)) → ℝ :=
  fun i => pD k (m i)

/-- The profile constants of the edges of `wheelSpoke p m`. -/
noncomputable abbrev spAf (k : ℕ) {p : ℕ} (m : Option (Fin (p + 2)) → ℕ) :
    Option (Fin (p + 2)) → ℝ :=
  fun i => pA k (m i)

/-- The masses of rim strip `j` and the inequalities of `rim_ratio_bounds`. -/
def RimFacts (k : ℕ) {p : ℕ} (m : Option (Fin (p + 2)) → ℕ) (j : Fin (p + 2)) : Prop :=
  ∃ aR dR BE BN : ℝ,
    coreEq (starS p) k (spU p) (spV p) (spDf k m) (spAf k m) (some j)
      = (k : ℝ) * (pA k (m none) * nK k * (pD k (m (some j)) * (aR + dR)) + pD k (m none) * BE) ∧
    coreNe (starS p) k (spU p) (spV p) (spDf k m) (spAf k m) (some j)
      = (k : ℝ) * (pA k (m none) * nK k * (pA k (m (some j)) * (nK k - 1) * aR)
        + pD k (m none) * BN) ∧
    (dR = 1 ∨ dR = -1) ∧ ((k : ℝ) - 2) * ((k : ℝ) ^ 2 - 3 * k + 4) ≤ aR ∧ 0 ≤ BN ∧
    ((k : ℝ) - 2) * pA k (m (some j)) * BE ≤ pD k (m (some j)) * BN ∧
    pD k (m none) * (pD k (m (some j)) * BN - ((k : ℝ) + 1) * pA k (m (some j)) * BE)
      ≤ pA k (m (some j)) * pA k (m none) * ((k : ℝ) - 1) * pD k (m (some j))
        * (3 * aR - ((k : ℝ) + 1))

theorem nK_eq {k : ℕ} (hk : 1 ≤ k) : nK k = (k : ℝ) - 1 := by
  rw [nK, Nat.cast_sub hk, Nat.cast_one]

theorem xE_sum {n D : ℝ} (x : JIp n) : (⟨0, D⟩ * x : JIp n).a + (⟨0, D⟩ * x : JIp n).d
    = D * (x.a + x.d) := by
  simp only [JIp.mul_a, JIp.mul_d]; ring

theorem xN_sum {n A : ℝ} (x : JIp n) : (⟨A, -A⟩ * x : JIp n).a + (⟨A, -A⟩ * x : JIp n).d
    = A * (n - 1) * x.a := by
  simp only [JIp.mul_a, JIp.mul_d]; ring

theorem xE_rs {n D : ℝ} (x : JIp n) : n * (⟨0, D⟩ * x : JIp n).a + (⟨0, D⟩ * x : JIp n).d
    = D * (n * x.a + x.d) := by
  simp only [JIp.mul_a, JIp.mul_d]; ring

theorem xN_rs {n A : ℝ} (x : JIp n) : n * (⟨A, -A⟩ * x : JIp n).a + (⟨A, -A⟩ * x : JIp n).d
    = A * (n - 1) * (n * x.a + x.d) := by
  simp only [JIp.mul_a, JIp.mul_d]; ring

theorem aR_big {k : ℕ} (hk : 4 ≤ k) :
    (k : ℝ) + 1 ≤ 3 * (((k : ℝ) - 2) * ((k : ℝ) ^ 2 - 3 * k + 4)) := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (8 : ℝ) ≤ (k : ℝ) ^ 2 - 3 * k + 4 := by nlinarith
  have := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ (k : ℝ) - 2)
  linarith

/-- The lower-bound inequality at the strips next to the replaced spoke, from `near_ineq`. -/
theorem near_hlo {k : ℕ} (hk : 4 ≤ k) {N Asp Dsp Aj Dj aL e qa qd aR B : ℝ}
    (hN : N = (k : ℝ) - 1) (hAj : 0 < Aj) (hDj : 0 < Dj)
    (hni : Dsp * (aL * (((k : ℝ) - 1) * qa + qd))
      ≤ Asp * (3 * (aL * (((k : ℝ) - 1) * qa + qd) + e * qa) - ((k : ℝ) + 1)))
    (hR : aR = N * qa * aL + qa * e + aL * qd) (hB : B = Aj * aL * (N * (N * qa + qd))) :
    Dsp * (Dj * B - ((k : ℝ) + 1) * Aj * 0)
      ≤ Aj * Asp * ((k : ℝ) - 1) * Dj * (3 * aR - ((k : ℝ) + 1)) := by
  subst hN hR hB
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : 0 ≤ Aj * ((k : ℝ) - 1) * Dj := by
    have : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
    positivity
  have := mul_le_mul_of_nonneg_left hni hpos
  calc Dsp * (Dj * (Aj * aL * (((k : ℝ) - 1) * (((k : ℝ) - 1) * qa + qd)))
        - ((k : ℝ) + 1) * Aj * 0)
      = Aj * ((k : ℝ) - 1) * Dj * (Dsp * (aL * (((k : ℝ) - 1) * qa + qd))) := by ring
    _ ≤ Aj * ((k : ℝ) - 1) * Dj * (Asp * (3 * (aL * (((k : ℝ) - 1) * qa + qd) + e * qa)
        - ((k : ℝ) + 1))) := this
    _ = _ := by ring

theorem dsp_le {k : ℕ} (hk : 3 ≤ k) (m : ℕ) : pD k m ≤ rho k * pA k m := by
  have h := (pRatio_mem hk m).2
  rwa [div_le_iff₀ (pA_pos hk m)] at h

section Cases

variable {k p : ℕ} (hk : 4 ≤ k) (hp : 1 ≤ p) (m : Option (Fin (p + 2)) → ℕ)
include hk hp

theorem rest_bound (j : Fin (p + 2)) :
    ((∏ i ∈ univ \ {j}, rimF (nK k) (spDf k m) (spAf k m) i).d = 1 ∨
      (∏ i ∈ univ \ {j}, rimF (nK k) (spDf k m) (spAf k m) i).d = -1) ∧
    ((k : ℝ) - 2) * ((k : ℝ) ^ 2 - 3 * k + 4)
      ≤ (∏ i ∈ univ \ {j}, rimF (nK k) (spDf k m) (spAf k m) i).a :=
  restJI_bound hk (by omega : 2 ≤ p + 1) (fun i => m (some i)) j

theorem nK_ge : 3 ≤ nK k := by
  rw [nK_eq (by omega)]
  have : (4 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

theorem facOK0_Q (s : Finset (Fin p)) :
    FacOK0 (∏ i ∈ s, rimF (nK k) (spDf k m) (spAf k m) i.castSucc.castSucc) :=
  facOK0_prod (nK_ge hk hp) s _ fun _ _ => facOK0_of_facOK (k := k) (by omega)
    (facOK_strip (by omega) _ _)

theorem facOK_Q :
    FacOK k (∏ i : Fin p, rimF (nK k) (spDf k m) (spAf k m) i.castSucc.castSucc) := by
  have hne : (univ : Finset (Fin p)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  exact Finset.prod_induction_nonempty _ (FacOK k)
    (fun _ _ => facOK_mul hk (nK_eq (by omega))) hne (fun _ _ => facOK_strip (by omega) _ _)

/-- **Rim strips away from the replaced spoke.** -/
theorem rimFacts_far (i0 : Fin p) : RimFacts k m i0.castSucc.castSucc := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hn := nK_eq (k := k) (by omega)
  obtain ⟨hRd, hRa⟩ := rest_bound hk hp m i0.castSucc.castSucc
  have hrs := rs_nonneg (by linarith [nK_ge hk hp]) (facOK0_Q hk hp m (univ \ {i0}))
  set j := i0.castSucc.castSucc with hj
  set F := rimF (nK k) (spDf k m) (spAf k m) with hF
  set Q2 := ∏ i ∈ univ \ {i0}, F i.castSucc.castSucc with hQ2
  have hupd : ∀ y : JIp (nK k),
      ∏ i : Fin p, Function.update F j y i.castSucc.castSucc = y * Q2 := by
    intro y
    have h1 : ∀ i : Fin p, Function.update F j y i.castSucc.castSucc
        = Function.update (fun i : Fin p => F i.castSucc.castSucc) i0 y i := by
      intro i
      by_cases h : i = i0
      · subst h; simp [hj]
      · rw [Function.update_of_ne h, Function.update_of_ne]
        exact fun e => h (Fin.castSucc_injective _ (Fin.castSucc_injective _ e))
    rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_update_of_mem (mem_univ i0)]
  have hpl : ∀ y, Function.update F j y (Fin.last p).castSucc = F (Fin.last p).castSucc :=
    fun y => Function.update_of_ne (cc_ne_pl i0).symm _ _
  have hl : ∀ y, Function.update F j y (Fin.last (p + 1)) = F (Fin.last (p + 1)) :=
    fun y => Function.update_of_ne (cc_ne_l i0).symm _ _
  have hAj := pA_pos (by omega : 3 ≤ k) (m (some j))
  have hDj := pD_pos (by omega : 3 ≤ k) (m (some j))
  have hAsp := pA_pos (by omega : 3 ≤ k) (m none)
  have hDsp := pD_pos (by omega : 3 ≤ k) (m none)
  have hapl : 0 < (F (Fin.last p).castSucc).a := pA_pos (by omega) _
  have hal : 0 < (F (Fin.last (p + 1))).a := pA_pos (by omega) _
  have hN0 : 0 ≤ nK k := by positivity
  have hN1 : nK k - 1 = (k : ℝ) - 2 := by rw [hn]; ring
  refine ⟨(∏ i ∈ univ \ {j}, F i).a, (∏ i ∈ univ \ {j}, F i).d,
    (F (Fin.last p).castSucc).a * (F (Fin.last (p + 1))).a *
      (nK k * (pD k (m (some j)) * (nK k * Q2.a + Q2.d))),
    (F (Fin.last p).castSucc).a * (F (Fin.last (p + 1))).a *
      (nK k * (pA k (m (some j)) * (nK k - 1) * (nK k * Q2.a + Q2.d))),
    ?_, ?_, hRd, hRa, ?_, ?_, ?_⟩
  · rw [rimEq_mass, hpl, hl, hupd, xE_sum, xE_rs]
  · rw [rimNe_mass, hpl, hl, hupd, xN_sum, xN_rs]
  · rw [hN1]
    have : 0 ≤ (k : ℝ) - 2 := by linarith
    positivity
  · rw [hN1]; apply le_of_eq; ring
  · have hR3 : 0 ≤ 3 * (∏ i ∈ univ \ {j}, F i).a - ((k : ℝ) + 1) := by
      linarith [aR_big hk]
    have hL : pD k (m none) * (pD k (m (some j)) * ((F (Fin.last p).castSucc).a *
          (F (Fin.last (p + 1))).a * (nK k * (pA k (m (some j)) * (nK k - 1) *
            (nK k * Q2.a + Q2.d)))) - ((k : ℝ) + 1) * pA k (m (some j)) *
          ((F (Fin.last p).castSucc).a * (F (Fin.last (p + 1))).a *
            (nK k * (pD k (m (some j)) * (nK k * Q2.a + Q2.d)))))
        = -3 * (pD k (m none) * (F (Fin.last p).castSucc).a * (F (Fin.last (p + 1))).a *
          nK k * pD k (m (some j)) * pA k (m (some j)) * (nK k * Q2.a + Q2.d)) := by
      rw [hN1]; ring
    rw [hL]
    have h1 : 0 ≤ pD k (m none) * (F (Fin.last p).castSucc).a * (F (Fin.last (p + 1))).a *
        nK k * pD k (m (some j)) * pA k (m (some j)) * (nK k * Q2.a + Q2.d) :=
      mul_nonneg (by positivity) hrs
    have h2 : 0 ≤ pA k (m (some j)) * pA k (m none) * ((k : ℝ) - 1) * pD k (m (some j))
        * (3 * (∏ i ∈ univ \ {j}, F i).a - ((k : ℝ) + 1)) := by
      have : 0 ≤ (k : ℝ) - 1 := by linarith
      positivity
    linarith

/-- **The rim strip ending at the replaced spoke** (from rim vertex `p` to `p + 1`). -/
theorem rimFacts_pl : RimFacts k m (Fin.last p).castSucc := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hn := nK_eq (k := k) (by omega)
  obtain ⟨hRd, hRa⟩ := rest_bound hk hp m (Fin.last p).castSucc
  have hQ := facOK_Q hk hp m
  have hFl := facOK_strip (k := k) (by omega) (nK k) (m (some (Fin.last (p + 1))))
  have hrs := rs_ge_one hk hQ
  set j := (Fin.last p).castSucc with hj
  set F := rimF (nK k) (spDf k m) (spAf k m) with hF
  set Q := ∏ i : Fin p, F i.castSucc.castSucc with hQdef
  have hcc : ∀ y, ∀ i : Fin p, Function.update F j y i.castSucc.castSucc = F i.castSucc.castSucc :=
    fun y i => Function.update_of_ne (cc_ne_pl i) _ _
  have hl : ∀ y, Function.update F j y (Fin.last (p + 1)) = F (Fin.last (p + 1)) :=
    fun y => Function.update_of_ne (pl_ne_l p).symm _ _
  have hQx : ∀ y, ∏ i : Fin p, Function.update F j y i.castSucc.castSucc = Q :=
    fun y => Finset.prod_congr rfl fun i _ => hcc y i
  have hR : ∏ i ∈ univ \ {j}, F i = Q * F (Fin.last (p + 1)) := by
    have h1 := Finset.prod_update_of_mem (mem_univ j) F 1
    rw [one_mul, prod3, hQx, Function.update_self, hl, mul_one] at h1
    exact h1.symm
  have hAj := pA_pos (by omega : 3 ≤ k) (m (some j))
  have hDj := pD_pos (by omega : 3 ≤ k) (m (some j))
  have hAsp := pA_pos (by omega : 3 ≤ k) (m none)
  have hal : 0 < (F (Fin.last (p + 1))).a := pA_pos (by omega) _
  have hN0 : 0 ≤ nK k := by positivity
  refine ⟨(∏ i ∈ univ \ {j}, F i).a, (∏ i ∈ univ \ {j}, F i).d, 0,
    pA k (m (some j)) * (F (Fin.last (p + 1))).a * (nK k * (nK k * Q.a + Q.d)),
    ?_, ?_, hRd, hRa, ?_, ?_, ?_⟩
  · rw [rimEq_mass, Function.update_self, hl, hQx, xE_sum]
    simp only [zero_mul, mul_zero]
    rfl
  · rw [rimNe_mass, Function.update_self, hl, hQx, xN_sum]
  · have : (0 : ℝ) ≤ nK k * Q.a + Q.d := by linarith
    positivity
  · rw [mul_zero]; have : (0 : ℝ) ≤ nK k * Q.a + Q.d := by linarith
    positivity
  · have hni := near_ineq hk hAsp (dsp_le (by omega) (m none)) hFl.2.1 hFl.1 hFl.2.2 hQ.2.1 hQ.1
    exact near_hlo hk hn hAj hDj hni (by rw [hR, JIp.mul_a]; rfl) rfl

/-- **The rim strip starting at the replaced spoke** (from rim vertex `p + 1` to `0`). -/
theorem rimFacts_l : RimFacts k m (Fin.last (p + 1)) := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hn := nK_eq (k := k) (by omega)
  obtain ⟨hRd, hRa⟩ := rest_bound hk hp m (Fin.last (p + 1))
  have hQ := facOK_Q hk hp m
  have hFpl := facOK_strip (k := k) (by omega) (nK k) (m (some (Fin.last p).castSucc))
  have hrs := rs_ge_one hk hQ
  set j := Fin.last (p + 1) with hj
  set F := rimF (nK k) (spDf k m) (spAf k m) with hF
  set Q := ∏ i : Fin p, F i.castSucc.castSucc with hQdef
  have hcc : ∀ y, ∀ i : Fin p, Function.update F j y i.castSucc.castSucc = F i.castSucc.castSucc :=
    fun y i => Function.update_of_ne (cc_ne_l i) _ _
  have hpl : ∀ y, Function.update F j y (Fin.last p).castSucc = F (Fin.last p).castSucc :=
    fun y => Function.update_of_ne (pl_ne_l p) _ _
  have hQx : ∀ y, ∏ i : Fin p, Function.update F j y i.castSucc.castSucc = Q :=
    fun y => Finset.prod_congr rfl fun i _ => hcc y i
  have hR : ∏ i ∈ univ \ {j}, F i = Q * F (Fin.last p).castSucc := by
    have h1 := Finset.prod_update_of_mem (mem_univ j) F 1
    rw [one_mul, prod3, hQx, Function.update_self, hpl, mul_one] at h1
    exact h1.symm
  have hAj := pA_pos (by omega : 3 ≤ k) (m (some j))
  have hDj := pD_pos (by omega : 3 ≤ k) (m (some j))
  have hAsp := pA_pos (by omega : 3 ≤ k) (m none)
  have hapl : 0 < (F (Fin.last p).castSucc).a := pA_pos (by omega) _
  have hN0 : 0 ≤ nK k := by positivity
  refine ⟨(∏ i ∈ univ \ {j}, F i).a, (∏ i ∈ univ \ {j}, F i).d, 0,
    (F (Fin.last p).castSucc).a * pA k (m (some j)) * (nK k * (nK k * Q.a + Q.d)),
    ?_, ?_, hRd, hRa, ?_, ?_, ?_⟩
  · rw [rimEq_mass, Function.update_self, hpl, hQx, xE_sum]
    simp only [zero_mul, mul_zero]
    rfl
  · rw [rimNe_mass, Function.update_self, hpl, hQx, xN_sum]
  · have : (0 : ℝ) ≤ nK k * Q.a + Q.d := by linarith
    positivity
  · rw [mul_zero]; have : (0 : ℝ) ≤ nK k * Q.a + Q.d := by linarith
    positivity
  · have hni := near_ineq hk hAsp (dsp_le (by omega) (m none)) hFpl.2.1 hFpl.1 hFpl.2.2
      hQ.2.1 hQ.1
    exact near_hlo hk hn hAj hDj hni (by rw [hR, JIp.mul_a]; rfl)
      (by rw [mul_comm ((F (Fin.last p).castSucc).a) (pA k (m (some j)))]; rfl)

/-- Every rim strip. -/
theorem rimFacts (j : Fin (p + 2)) : RimFacts k m j := by
  refine Fin.lastCases ?_ (fun j' => ?_) j
  · exact rimFacts_l hk hp m
  · refine Fin.lastCases ?_ (fun i => ?_) j'
    · exact rimFacts_pl hk hp m
    · exact rimFacts_far hk hp m i

end Cases

end Outerplanar.Wecc
