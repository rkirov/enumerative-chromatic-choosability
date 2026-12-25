/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Top.Closing

/-!
# The cavity at an edge under many small changes

`cav E P a e` is the marginal at the ends of the edge `e` with the matrix of `e` omitted, relative to the uniform
law. `edge_influence`: for a graph without a `K₂,ₜ` minor and a family of pairs of systems as in `Influence.lean`,
which agree at `e`, the changes of the cavity at `e` have a sum of order `t / k`, where for every member of the
family any cell may be tested.

## Provenance

Part of the proof in `Outerplanar/Wecc/LinearThreshold.md`. By Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k] {G : SimpleGraph V} {t : ℕ}
  {E : Finset (V × V)} {P : V × V → Fin k → Fin k → ℝ} {a : V → Fin k → ℝ} {e : V × V}

/-- The cavity at the edge `e`. -/
noncomputable def cav (E : Finset (V × V)) (P : V × V → Fin k → Fin k → ℝ) (a : V → Fin k → ℝ)
    (e : V × V) (i j : Fin k) : ℝ :=
  (𝔼 x : V → Fin k, Real.exp (field a x) * (if x e.1 = i ∧ x e.2 = j then 1 else 0)
    * edgeProd (E.erase e) P x) * k ^ 2 / Zf E P a

/-- The identity of the cavity against all matrices. -/
def CavId (E : Finset (V × V)) (P : V × V → Fin k → Fin k → ℝ) (a : V → Fin k → ℝ) (e : V × V)
    (Ce : Fin k → Fin k → ℝ) : Prop :=
  ∀ U : Fin k → Fin k → ℝ,
    𝔼 x : V → Fin k, Real.exp (field a x) * U (x e.1) (x e.2) * edgeProd (E.erase e) P x
      = Zf E P a * avg₂ fun i j => U i j * Ce i j

/-- The cavity is determined by the identity. -/
theorem CavId.eq {Ce : Fin k → Fin k → ℝ} (h : CavId E P a e Ce) (hZ : 0 < Zf E P a) :
    Ce = cav E P a e := by
  have hk : (0 : ℝ) < k := k_pos
  funext i j
  have h1 := h fun i' j' => if i' = i ∧ j' = j then 1 else 0
  rw [cav, h1, avg₂_eq_sum]
  have h2 : ∑ i', ∑ j', (if i' = i ∧ j' = j then (1 : ℝ) else 0) * Ce i' j' = Ce i j := by
    rw [sum_eq_single i, sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (mem_univ _) h
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (mem_univ _) h
  rw [h2]
  field_simp

section Main

variable (hG : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G) (ht : 1 ≤ t)
  (hN : Num k t (3 * t + 3)) (hO : Orients G E)
include hG ht hN hO

/-- The cavity in terms of the function at the end of the order. -/
theorem cavId_of_pos (hP : ∀ e ∈ E, Adm k (P e)) (hP0 : ∀ e ∈ E, ∀ i j, 0 < P e i j)
    (ha : Balanced E P a) (he : e ∈ E) : CavId E P a e (cav E P a e) := by
  obtain ⟨x, y⟩ := e
  obtain ⟨l, hl, hp, -⟩ := exists_plan (k := k) hG hN.small_zz hN.small_step ht
    ((hO.adj x y).mpr (Or.inl he))
  have H := bg hO hP hP0 ha hN l (hp.nice ((List.suffix_cons x l).trans (List.suffix_cons y _)))
  obtain ⟨A, Q, -, -, -, -, hU⟩ := last_pair hO he hl hP0 H.state.toLaw
  have h : CavId E P a (x, y) fun i j => lastM (Fs G E P a l) x y i j / Q := hU
  rwa [← h.eq ha.pos]

variable {J : Type} [Fintype J] {P₀ P₁ : J → V × V → Fin k → Fin k → ℝ} {a₀ a₁ : J → V → Fin k → ℝ}

/-- **The influence of disjoint changes on the cavity at an edge.** -/
theorem edge_influence (hF : Fam E P₀ P₁ a₀ a₁) (he : e ∈ E) (hsame : ∀ j, P₀ j e = P₁ j e)
    (i i' : J → Fin k) :
    ∑ j, |cav E (P₁ j) (a₁ j) e (i j) (i' j) - cav E (P₀ j) (a₀ j) e (i j) (i' j)|
      ≤ 14 * 10 ^ 7 * (Quadratic.rate k * (3 * t + 3 : ℕ)) := by
  obtain ⟨x, y⟩ := e
  have hxy : x ≠ y := hO.ne he
  obtain ⟨l, hl, hp, hR⟩ := exists_plan (k := k) hG hN.small_zz hN.small_step ht
    ((hO.adj x y).mpr (Or.inl he))
  have s1 : x :: l <:+ y :: x :: l := List.suffix_cons _ _
  have s0 : l <:+ y :: x :: l := (List.suffix_cons _ _).trans s1
  have nx := hp.head s1
  have ny : Nice G k (zz k) t (3 * t + 3) y l y := by
    simpa using hp.step y (x :: l) x (List.suffix_refl _) List.mem_cons_self
  -- one system
  have one : ∀ (P : V × V → Fin k → Fin k → ℝ) (a : V → Fin k → ℝ), (∀ e ∈ E, Adm k (P e)) →
      (∀ e ∈ E, ∀ i j, 0 < P e i j) → Balanced E P a →
      ∃ Q, 1 / 2 ≤ Q ∧ Q = avg₂ (fun i j => lastM (Fs G E P a l) x y i j * P (x, y) i j) ∧
        (∀ i j, cav E P a (x, y) i j = lastM (Fs G E P a l) x y i j / Q) ∧
        ∀ i j, lastM (Fs G E P a l) x y i j ≤ 2 := by
    intro P a hP hP0 ha
    have H := bg hO hP hP0 ha hN l (hp.nice s0)
    obtain ⟨A, Q, -, hQ0, hQ, -, hU⟩ := last_pair hO he hl hP0 H.state.toLaw
    have h : CavId E P a (x, y) fun i j => lastM (Fs G E P a l) x y i j / Q := hU
    have h1 := h.eq ha.pos
    have hlog : ∀ i j, |Real.log (lastM (Fs G E P a l) x y i j)| ≤ 1 / 100 := fun i j => by
      have dx := (H.density hO hP hP0 ha hN nx i).trans hN.err
      have dy := (H.density hO hP hP0 ha hN ny j).trans hN.err
      have di := (nx.sup _ H.state.dep H.marked H.state.pair fun v => if v = x then i else j).trans
        hN.beta
      rw [lastM, Real.log_mul (mul_pos (den_pos _ _ _) (den_pos _ _ _)).ne' (Real.exp_pos _).ne',
        Real.log_mul (den_pos _ _ _).ne' (den_pos _ _ _).ne', Real.log_exp]
      refine (abs_add_le _ _).trans ?_
      have := abs_add_le (Real.log (den (una (Fs G E P a l)) x i))
        (Real.log (den (una (Fs G E P a l)) y j))
      linarith
    have hb : ∀ i j, 1 / 2 ≤ lastM (Fs G E P a l) x y i j ∧ lastM (Fs G E P a l) x y i j ≤ 2 := by
      intro i j
      obtain ⟨h2, h3⟩ := abs_le.mp (hlog i j)
      have hp0 := lastM_pos (Fs G E P a l) x y i j
      rw [Real.le_log_iff_exp_le hp0] at h2
      rw [Real.log_le_iff_le_exp hp0] at h3
      have h4 := Real.add_one_le_exp (-(1 / 100) : ℝ)
      have h5 := (abs_le.mp (Real.abs_exp_sub_one_le (x := 1 / 100) (by norm_num [abs_of_pos]))).2
      norm_num [abs_of_pos] at h5
      constructor <;> linarith
    refine ⟨Q, ?_, hQ, fun i j => by rw [← h1], fun i j => (hb i j).2⟩
    have h6 : avg₂ (fun i j => 1 / 2 * P (x, y) i j) ≤ Q := hQ ▸
      avg₂_mono fun i j => mul_le_mul_of_nonneg_right (hb i j).1 ((hP _ he).nonneg i j)
    rwa [avg₂_const_mul, (hP _ he).avg₂, mul_one] at h6
  -- the summed changes
  obtain ⟨ix, iy, iz⟩ := hF.influence hO hN hxy hl hp hR
  set c := Quadratic.rate k * ((3 * t + 3 : ℕ) : ℝ)
  have hmax : ∀ j, ∃ z : V → Fin k, ∀ z', |inter x (Df G E P₀ P₁ a₀ a₁ j l) z'|
      ≤ |inter x (Df G E P₀ P₁ a₀ a₁ j l) z| := fun j => Finite.exists_max _
  choose z hz using hmax
  let δ : J → ℝ := fun j => 2 * vs G E P₀ P₁ a₀ a₁ j l x + 2 * vs G E P₀ P₁ a₀ a₁ j l y
    + |inter x (Df G E P₀ P₁ a₀ a₁ j l) (z j)|
  have hδ : ∑ j, δ j ≤ 7 * 10 ^ 6 * c := by
    simp only [δ]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
    have := iz z
    unfold vS at ix iy
    linarith
  have key : ∀ j, |cav E (P₁ j) (a₁ j) (x, y) (i j) (i' j) - cav E (P₀ j) (a₀ j) (x, y) (i j) (i' j)|
      ≤ 20 * δ j := by
    intro j
    obtain ⟨Q₀, q0, hQ₀, c0, b0⟩ := one _ _ (hF.adm₀ j) (hF.pos₀ j) (hF.bal₀ j)
    obtain ⟨Q₁, q1, hQ₁, c1, b1⟩ := one _ _ (hF.adm₁ j) (hF.pos₁ j) (hF.bal₁ j)
    set H₀ := lastM (Fs G E (P₀ j) (a₀ j) l) x y
    set H₁ := lastM (Fs G E (P₁ j) (a₁ j) l) x y
    have hd : ∀ i i', |H₁ i i' - H₀ i i'| ≤ 2 * δ j := by
      intro i i'
      have e : ∀ F : (V → Fin k) → ℝ, lastM F x y i i' = Real.exp (Real.log (lastM F x y i i')) :=
        fun F => (Real.exp_log (lastM_pos _ _ _ _ _)).symm
      have h1 := abs_exp_sub_le ((e (Fs G E (P₁ j) (a₁ j) l)).symm.le.trans (b1 i i'))
        ((e (Fs G E (P₀ j) (a₀ j) l)).symm.le.trans (b0 i i'))
      rw [← e, ← e] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      have hlog : ∀ F : (V → Fin k) → ℝ, Real.log (lastM F x y i i') = Real.log (den (una F) x i)
          + Real.log (den (una F) y i') + inter x F fun v => if v = x then i else i' := fun F => by
        rw [lastM, Real.log_mul (mul_pos (den_pos _ _ _) (den_pos _ _ _)).ne' (Real.exp_pos _).ne',
          Real.log_mul (den_pos _ _ _).ne' (den_pos _ _ _).ne', Real.log_exp]
      have dx := log_den_sub_le (b := una (Fs G E (P₀ j) (a₀ j) l))
        (b' := una (Fs G E (P₁ j) (a₁ j) l)) (v := x)
        (fun c => by rw [← una_Df]; exact abs_una_le_vs j l x c) i
      have dy := log_den_sub_le (b := una (Fs G E (P₀ j) (a₀ j) l))
        (b' := una (Fs G E (P₁ j) (a₁ j) l)) (v := y)
        (fun c => by rw [← una_Df]; exact abs_una_le_vs j l y c) i'
      have di := hz j fun v => if v = x then i else i'
      have ei : inter x (Df G E P₀ P₁ a₀ a₁ j l) (fun v => if v = x then i else i')
          = inter x (Fs G E (P₁ j) (a₁ j) l) (fun v => if v = x then i else i')
            - inter x (Fs G E (P₀ j) (a₀ j) l) (fun v => if v = x then i else i') :=
        inter_sub x _ _ _
      rw [ei] at di
      rw [hlog, hlog]
      simp only [δ]
      rw [abs_le] at dx dy di ⊢
      constructor <;> linarith [dx.1, dx.2, dy.1, dy.2, di.1, di.2]
    have hδ0 : 0 ≤ δ j := by
      have := (abs_nonneg _).trans (hd (i j) (i' j)); linarith
    have hQ : |Q₁ - Q₀| ≤ 2 * δ j := by
      rw [hQ₁, hQ₀, ← hsame j, ← avg₂_sub]
      have h1 : ∀ i i', |H₁ i i' * P₀ j (x, y) i i' - H₀ i i' * P₀ j (x, y) i i'|
          ≤ 2 * δ j * P₀ j (x, y) i i' := fun i i' => by
        rw [← sub_mul, abs_mul, abs_of_nonneg ((hF.adm₀ j _ he).nonneg i i')]
        exact mul_le_mul_of_nonneg_right (hd i i') ((hF.adm₀ j _ he).nonneg i i')
      have h2 : avg₂ (fun i i' => 2 * δ j * P₀ j (x, y) i i') = 2 * δ j := by
        rw [avg₂_const_mul, (hF.adm₀ j _ he).avg₂, mul_one]
      rw [abs_le]
      constructor
      · rw [← h2, ← neg_one_mul, ← avg₂_const_mul]
        exact avg₂_mono fun i i' => by linarith [(abs_le.mp (h1 i i')).1]
      · rw [← h2]
        exact avg₂_mono fun i i' => (abs_le.mp (h1 i i')).2
    rw [c0, c1]
    have p0 : 0 < Q₀ := by linarith
    have p1 : 0 < Q₁ := by linarith
    have e : H₁ (i j) (i' j) / Q₁ - H₀ (i j) (i' j) / Q₀
        = (H₁ (i j) (i' j) - H₀ (i j) (i' j)) / Q₁
          + H₀ (i j) (i' j) * (Q₀ - Q₁) / (Q₀ * Q₁) := by field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h1 : |(H₁ (i j) (i' j) - H₀ (i j) (i' j)) / Q₁| ≤ 4 * δ j := by
      rw [abs_div, abs_of_pos p1, div_le_iff₀ p1]
      have := hd (i j) (i' j)
      nlinarith
    have h2 : |H₀ (i j) (i' j) * (Q₀ - Q₁) / (Q₀ * Q₁)| ≤ 16 * δ j := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos p0 p1), div_le_iff₀ (mul_pos p0 p1),
        abs_of_pos (lastM_pos _ _ _ _ _), abs_sub_comm]
      have h3 := mul_le_mul (b0 (i j) (i' j)) hQ (abs_nonneg _) (by norm_num)
      have h4 : 1 / 4 ≤ Q₀ * Q₁ := by nlinarith
      have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 16 * δ j by linarith)
      linarith
    linarith
  refine (sum_le_sum fun j _ => key j).trans ?_
  rw [← mul_sum]
  linarith

end Main

end Outerplanar.Wecc.Dichotomy
