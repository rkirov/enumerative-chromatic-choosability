/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.WheelSpokeRatio

/-!
# Wheels with a replaced spoke: the masses of each edge (Lemma R′)

The constant masses of equal and unequal ends of the spoke and of every rim strip of
`wheelSpoke p m`, in the form needed by `rim_ratio_bounds` and `spoke_ratio_bounds`
(`WheelSpokeRatio.lean`). The rim strips fall into three cases: away from the replaced spoke
(`rim_far`), and the two strips at its rim end (`rim_pl`, `rim_l`).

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

/-- `n = k - 1`, the number of colours other than the hub colour. -/
abbrev nK (k : ℕ) : ℝ := ((k - 1 : ℕ) : ℝ)

/-! ### Products of strip factors -/

/-- Strip factors and their products: `d = ±1`, `a ≥ 0`, and `a ≥ 1` if `d = -1`. -/
def FacOK0 {n : ℝ} (x : JIp n) : Prop := (x.d = 1 ∨ x.d = -1) ∧ 0 ≤ x.a ∧ (x.d = -1 → 1 ≤ x.a)

theorem facOK0_one {n : ℝ} : FacOK0 (1 : JIp n) := by
  refine ⟨Or.inl JIp.one_d, by rw [JIp.one_a], fun h => ?_⟩
  rw [JIp.one_d] at h; norm_num at h

theorem facOK0_mul {n : ℝ} (hn : 3 ≤ n) {x y : JIp n} (hx : FacOK0 x) (hy : FacOK0 y) :
    FacOK0 (x * y) := by
  obtain ⟨hxd, hxa, hxm⟩ := hx
  obtain ⟨hyd, hya, hym⟩ := hy
  rw [FacOK0, JIp.mul_a, JIp.mul_d]
  rcases hxd with h1 | h1 <;> rcases hyd with h2 | h2 <;> rw [h1, h2]
  · refine ⟨Or.inl (by norm_num), by positivity, fun h => by norm_num at h⟩
  · have := hym h2
    have h3 := mul_nonneg hxa (by nlinarith : (0 : ℝ) ≤ n * y.a - 1)
    refine ⟨Or.inr (by norm_num), by nlinarith, fun _ => by nlinarith⟩
  · have := hxm h1
    have h3 := mul_nonneg hya (by nlinarith : (0 : ℝ) ≤ n * x.a - 1)
    refine ⟨Or.inr (by norm_num), by nlinarith, fun _ => by nlinarith⟩
  · have h4 := hxm h1
    have h5 := hym h2
    have h3 : 3 * (x.a * y.a) ≤ n * (x.a * y.a) := mul_le_mul_of_nonneg_right hn (by positivity)
    have h6 := mul_nonneg (by linarith : (0 : ℝ) ≤ x.a - 1) (by linarith : (0 : ℝ) ≤ y.a - 1)
    refine ⟨Or.inl (by norm_num), by nlinarith, fun h => by norm_num at h⟩

theorem facOK0_of_facOK {k : ℕ} (hk : 3 ≤ k) {n : ℝ} {x : JIp n} (hx : FacOK k x) :
    FacOK0 x := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  exact ⟨hx.1, by linarith [hx.2.1], fun _ => by linarith [hx.2.1]⟩

theorem facOK0_prod {ι : Type*} {n : ℝ} (hn : 3 ≤ n) (s : Finset ι) (f : ι → JIp n)
    (h : ∀ i ∈ s, FacOK0 (f i)) : FacOK0 (∏ i ∈ s, f i) :=
  Finset.prod_induction _ _ (fun _ _ => facOK0_mul hn) facOK0_one h

theorem rs_nonneg {n : ℝ} (hn : 1 ≤ n) {x : JIp n} (hx : FacOK0 x) : 0 ≤ n * x.a + x.d := by
  rcases hx.1 with h | h
  · rw [h]; nlinarith [hx.2.1]
  · have := hx.2.2 h; rw [h]; nlinarith

theorem rs_ge_one {k : ℕ} (hk : 4 ≤ k) {x : JIp (nK k)} (hx : FacOK k x) :
    1 ≤ (nK k) * x.a + x.d := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hn : (nK k) = (k : ℝ) - 1 := by rw [nK, Nat.cast_sub (by omega), Nat.cast_one]
  have hd : -1 ≤ x.d := by rcases hx.1 with h | h <;> linarith
  have ha := hx.2.1
  generalize x.a = a at ha ⊢
  generalize x.d = d at hd ⊢
  rw [hn]
  nlinarith

theorem prod3 {M : Type*} [CommMonoid M] {p : ℕ} (g : Fin (p + 2) → M) :
    ∏ i, g i = (∏ i : Fin p, g i.castSucc.castSucc) * g (Fin.last p).castSucc *
      g (Fin.last (p + 1)) := by
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]

theorem cc_ne_pl {p : ℕ} (i : Fin p) : i.castSucc.castSucc ≠ (Fin.last p).castSucc :=
  fun h => (Fin.castSucc_lt_last i).ne (Fin.castSucc_injective _ h)

theorem cc_ne_l {p : ℕ} (i : Fin p) : i.castSucc.castSucc ≠ Fin.last (p + 1) :=
  (Fin.castSucc_lt_last _).ne

theorem pl_ne_l (p : ℕ) : (Fin.last p).castSucc ≠ Fin.last (p + 1) :=
  (Fin.castSucc_lt_last _).ne

/-! ### The masses -/

section Masses

variable {k p : ℕ} (D A : Option (Fin (p + 2)) → ℝ)

/-- The product `Q` of the strips away from the last rim vertex. -/
def qJI (n : ℝ) (D A : Option (Fin (p + 2)) → ℝ) : JIp n :=
  ∏ i : Fin p, rimF n D A i.castSucc.castSucc

theorem spokeEq_mass :
    coreEq (starS p) k (spU p) (spV p) D A none
      = (k : ℝ) * (D none * ((rimF (nK k) D A (Fin.last p).castSucc).a *
          (rimF (nK k) D A (Fin.last (p + 1))).a *
          ((nK k) * ((nK k) * (qJI (nK k) D A).a + (qJI (nK k) D A).d)))) := by
  have h1 := spoke_filter_mass (k := k) D A (D none) 0 (fun c e => c = e)
    (by intro c e; unfold cW; split_ifs <;> rfl)
  have h2 := spoke_mass (p := p) (k := k) (rimF (nK k) D A) (D none) 0
  exact (h1.trans h2).trans (by rw [qJI]; ring)

theorem spokeNe_mass :
    coreNe (starS p) k (spU p) (spV p) D A none
      = (k : ℝ) * (A none * (nK k) *
          ((∏ i, rimF (nK k) D A i).a + (∏ i, rimF (nK k) D A i).d)) := by
  have h1 := spoke_filter_mass (k := k) D A 0 (A none) (fun c e => c ≠ e)
    (by intro c e; unfold cW; split_ifs <;> first | rfl | (exfalso; tauto))
  have h2 := spoke_mass (p := p) (k := k) (rimF (nK k) D A) 0 (A none)
  exact (h1.trans h2).trans (by ring)

/-- The masses of rim strip `j`, with the factor `x` in place of strip `j`. -/
theorem rim_mass (j : Fin (p + 2)) (x : JIp (nK k)) (P : ℕ → ℕ → Prop)
    [DecidableRel P]
    (hx : ∀ c e, (if P c e then cW (D (some j)) (A (some j)) c e else 0) = x.val c e) :
    ∑ φ ∈ (cCols (starS p) k).filter
        (fun φ => P (φ (spU p (some j))) (φ (spV p (some j)))), coreW (spU p) (spV p) D A φ
      = (k : ℝ) * (A none * (nK k) *
          ((x * ∏ i ∈ univ \ {j}, rimF (nK k) D A i).a +
            (x * ∏ i ∈ univ \ {j}, rimF (nK k) D A i).d) +
        D none * ((Function.update (rimF (nK k) D A) j x (Fin.last p).castSucc).a *
          (Function.update (rimF (nK k) D A) j x (Fin.last (p + 1))).a *
          ((nK k) * ((nK k) *
            (∏ i : Fin p, Function.update (rimF (nK k) D A) j x i.castSucc.castSucc).a +
            (∏ i : Fin p, Function.update (rimF (nK k) D A) j x i.castSucc.castSucc).d)))) := by
  rw [rim_filter_mass D A j x P hx, spoke_mass, Finset.prod_update_of_mem (mem_univ j)]

theorem hxE (j : Fin (p + 2)) (c e : ℕ) :
    (if c = e then cW (D (some j)) (A (some j)) c e else 0)
      = (⟨0, D (some j)⟩ : JIp (nK k)).val c e := by
  unfold cW JIp.val
  split_ifs <;> simp

theorem hxN (j : Fin (p + 2)) (c e : ℕ) :
    (if c ≠ e then cW (D (some j)) (A (some j)) c e else 0)
      = (⟨A (some j), -A (some j)⟩ : JIp (nK k)).val c e := by
  unfold cW JIp.val
  split_ifs <;> simp_all

theorem rimEq_mass (j : Fin (p + 2)) :
    coreEq (starS p) k (spU p) (spV p) D A (some j)
      = (k : ℝ) * (A none * (nK k) *
          ((⟨0, D (some j)⟩ * ∏ i ∈ univ \ {j}, rimF (nK k) D A i : JIp (nK k)).a +
            (⟨0, D (some j)⟩ * ∏ i ∈ univ \ {j}, rimF (nK k) D A i : JIp (nK k)).d) +
        D none * ((Function.update (rimF (nK k) D A) j ⟨0, D (some j)⟩ (Fin.last p).castSucc).a *
          (Function.update (rimF (nK k) D A) j ⟨0, D (some j)⟩ (Fin.last (p + 1))).a *
          ((nK k) * ((nK k) *
            (∏ i : Fin p, Function.update (rimF (nK k) D A) j ⟨0, D (some j)⟩
              i.castSucc.castSucc).a +
            (∏ i : Fin p, Function.update (rimF (nK k) D A) j ⟨0, D (some j)⟩
              i.castSucc.castSucc).d)))) :=
  rim_mass D A j _ (fun c e => c = e) (hxE D A j)

theorem rimNe_mass (j : Fin (p + 2)) :
    coreNe (starS p) k (spU p) (spV p) D A (some j)
      = (k : ℝ) * (A none * (nK k) *
          ((⟨A (some j), -A (some j)⟩ * ∏ i ∈ univ \ {j}, rimF (nK k) D A i :
              JIp (nK k)).a +
            (⟨A (some j), -A (some j)⟩ * ∏ i ∈ univ \ {j}, rimF (nK k) D A i :
              JIp (nK k)).d) +
        D none * ((Function.update (rimF (nK k) D A) j ⟨A (some j), -A (some j)⟩
            (Fin.last p).castSucc).a *
          (Function.update (rimF (nK k) D A) j ⟨A (some j), -A (some j)⟩ (Fin.last (p + 1))).a *
          ((nK k) * ((nK k) *
            (∏ i : Fin p, Function.update (rimF (nK k) D A) j ⟨A (some j), -A (some j)⟩
              i.castSucc.castSucc).a +
            (∏ i : Fin p, Function.update (rimF (nK k) D A) j ⟨A (some j), -A (some j)⟩
              i.castSucc.castSucc).d)))) :=
  rim_mass D A j _ (fun c e => c ≠ e) (hxN D A j)

end Masses

end Outerplanar.Wecc
