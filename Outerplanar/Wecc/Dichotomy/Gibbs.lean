/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Local

/-!
# Balanced Gibbs laws, the edge estimate as a hypothesis, and the change of one edge

A system is a finite set `E` of ordered pairs of vertices (one orientation of every edge) with a
matrix `P e` on each. For unary fields `a`, `gibbs E P a x = exp (∑ v, a v (x v)) ∏ P e` is the
unnormalised Gibbs density and `Zf E P a` its average.

* `Balanced E P a`: the fields are centred and the one-vertex marginals are uniform. Marginals are
  expressed by test functions.
* `CavityBound E P a e κ`: the marginal at the ends of `e` of the law with the factor `P e` omitted
  is `1 + O(κ)` relative to `Zf`, at **every** pair of colours, including the zeros of `P e`.
* `EdgeEstimate E k C`: **the edge estimate (7) of the note, as a hypothesis**. Nothing in this
  file proves it, except for a single edge (`edgeEstimate_single`), which shows that the hypothesis
  can be satisfied.

Proved here:

* `Balanced.Zf_le`: balanced fields minimise `Zf`;
* `Balanced.gibbs_unique`: the balanced density is unique, so in `EdgeEstimate` the fields may be
  chosen separately for every edge (a decomposition may be rooted at a bag containing the edge);
* `EdgeEstimate.Zf_le_exp`: (7) implies (10), §3.5;
* `Balanced.jensen`: the Gibbs inequality on the support of the matrices.

## Provenance

`Outerplanar/Wecc/MinorDichotomy.md`, §3 and §5, refereed in
`ai_research_notes/REFEREE_MINOR_DICHOTOMY.md`. The weaker per-edge form of the hypothesis is an
adaptation made for the formalization. Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k]

/-! ### Averages of matrices -/

/-- The average of a matrix. -/
noncomputable def avg₂ (U : Fin k → Fin k → ℝ) : ℝ := 𝔼 i, 𝔼 j, U i j

theorem avg₂_add (U W : Fin k → Fin k → ℝ) :
    avg₂ (fun i j => U i j + W i j) = avg₂ U + avg₂ W := by
  simp only [avg₂, Finset.expect_add_distrib]

theorem avg₂_sub (U W : Fin k → Fin k → ℝ) :
    avg₂ (fun i j => U i j - W i j) = avg₂ U - avg₂ W := by
  simp only [avg₂, Finset.expect_sub_distrib]

theorem avg₂_const_mul (c : ℝ) (U : Fin k → Fin k → ℝ) :
    avg₂ (fun i j => c * U i j) = c * avg₂ U := by
  simp only [avg₂, Finset.mul_expect]

theorem avg₂_mono {U W : Fin k → Fin k → ℝ} (h : ∀ i j, U i j ≤ W i j) : avg₂ U ≤ avg₂ W :=
  Finset.expect_le_expect fun i _ => Finset.expect_le_expect fun j _ => h i j

theorem avg₂_nonneg {U : Fin k → Fin k → ℝ} (h : ∀ i j, 0 ≤ U i j) : 0 ≤ avg₂ U :=
  Finset.expect_nonneg fun i _ => Finset.expect_nonneg fun j _ => h i j

theorem avg₂_eq_sum (U : Fin k → Fin k → ℝ) : avg₂ U = (∑ i, ∑ j, U i j) / (k : ℝ) ^ 2 := by
  simp only [avg₂, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  rw [← Finset.sum_div, div_div, sq]

theorem expect_eq_zero_of_sum {φ : Fin k → ℝ} (h : ∑ i, φ i = 0) : 𝔼 i, φ i = 0 := by
  rw [Fintype.expect_eq_sum_div_card, h, zero_div]

theorem Adm.expect_row {M : Fin k → Fin k → ℝ} (h : Adm k M) (i : Fin k) : 𝔼 j, M i j = 1 := by
  rw [Fintype.expect_eq_sum_div_card, h.row, Fintype.card_fin, div_self (k_pos (k := k)).ne']

theorem Adm.expect_col {M : Fin k → Fin k → ℝ} (h : Adm k M) (j : Fin k) : 𝔼 i, M i j = 1 := by
  rw [Fintype.expect_eq_sum_div_card, h.col, Fintype.card_fin, div_self (k_pos (k := k)).ne']

theorem Adm.avg₂ {M : Fin k → Fin k → ℝ} (h : Adm k M) : avg₂ M = 1 := by
  simp [Dichotomy.avg₂, h.expect_row]

/-! ### Definitions -/

/-- The sum of the unary fields. -/
noncomputable def field (a : V → Fin k → ℝ) (x : V → Fin k) : ℝ := ∑ v, a v (x v)

/-- The unnormalised Gibbs density. -/
noncomputable def gibbs (E : Finset (V × V)) (P : V × V → Fin k → Fin k → ℝ) (a : V → Fin k → ℝ)
    (x : V → Fin k) : ℝ :=
  Real.exp (field a x) * edgeProd E P x

/-- The partition average `Z(P, a)`. -/
noncomputable def Zf (E : Finset (V × V)) (P : V × V → Fin k → Fin k → ℝ)
    (a : V → Fin k → ℝ) : ℝ :=
  𝔼 x, gibbs E P a x

/-- Centred fields whose Gibbs law has uniform one-vertex marginals. -/
structure Balanced (E : Finset (V × V)) (P : V × V → Fin k → Fin k → ℝ)
    (a : V → Fin k → ℝ) : Prop where
  centred : ∀ v, ∑ i, a v i = 0
  pos : 0 < Zf E P a
  unif : ∀ v (u : Fin k → ℝ), 𝔼 x, gibbs E P a x * u (x v) = Zf E P a * 𝔼 i, u i

/-- The reduced pair marginal (cavity) `Ce` at `e`, with the factor `P e` omitted, differs from
one by at most `κ` everywhere. `Ce` is specified by testing against all matrices `U`; taking `U`
to be the indicator of a cell gives its value there. -/
def CavityBound (E : Finset (V × V)) (P : V × V → Fin k → Fin k → ℝ) (a : V → Fin k → ℝ)
    (e : V × V) (κ : ℝ) : Prop :=
  ∃ Ce : Fin k → Fin k → ℝ, (∀ i j, |Ce i j - 1| ≤ κ) ∧
    ∀ U : Fin k → Fin k → ℝ,
      𝔼 x : V → Fin k, Real.exp (field a x) * U (x e.1) (x e.2) * edgeProd (E.erase e) P x
        = Zf E P a * avg₂ fun i j => U i j * Ce i j

/-- **The edge estimate (7), used as a hypothesis.** For every admissible choice of matrices and
every edge there are balanced fields whose cavity at that edge is `1 + O(C / k)`. The fields may
depend on the edge; `Balanced.gibbs_unique` shows that the law does not. -/
def EdgeEstimate (E : Finset (V × V)) (k : ℕ) [NeZero k] (C : ℝ) : Prop :=
  ∀ P : V × V → Fin k → Fin k → ℝ, (∀ e ∈ E, Adm k (P e)) →
    ∀ e ∈ E, ∃ a : V → Fin k → ℝ, Balanced E P a ∧ CavityBound E P a e (C / k)

/-! ### Balanced fields -/

variable {E : Finset (V × V)} {P P' : V × V → Fin k → Fin k → ℝ} {a b : V → Fin k → ℝ}

theorem edgeProd_congr (h : ∀ e ∈ E, P e = P' e) (x : V → Fin k) :
    edgeProd E P x = edgeProd E P' x :=
  Finset.prod_congr rfl fun e he => by rw [h e he]

theorem gibbs_congr (h : ∀ e ∈ E, P e = P' e) : gibbs E P a = gibbs E P' a := by
  funext x; rw [gibbs, gibbs, edgeProd_congr h]

theorem Balanced.congr (ha : Balanced E P a) (h : ∀ e ∈ E, P e = P' e) : Balanced E P' a := by
  have hg := gibbs_congr (a := a) h
  have hZ : Zf E P a = Zf E P' a := by rw [Zf, Zf, hg]
  exact ⟨ha.centred, hZ ▸ ha.pos, fun v u => by rw [← hZ, ← hg]; exact ha.unif v u⟩

theorem gibbs_nonneg (hP : ∀ e ∈ E, Adm k (P e)) (a : V → Fin k → ℝ) (x : V → Fin k) :
    0 ≤ gibbs E P a x :=
  mul_nonneg (Real.exp_pos _).le (edgeProd_nonneg hP x)

/-- Centred fields have mean zero under a balanced law. -/
theorem Balanced.expect_field (ha : Balanced E P a) (hb : ∀ v, ∑ i, b v i = 0) :
    𝔼 x, gibbs E P a x * field b x = 0 := by
  simp only [field, Finset.mul_sum]
  rw [Finset.expect_sum_comm]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [ha.unif v (b v), expect_eq_zero_of_sum (hb v), mul_zero]

theorem gibbs_change (E : Finset (V × V)) (P : V × V → Fin k → Fin k → ℝ)
    (a b : V → Fin k → ℝ) (x : V → Fin k) :
    gibbs E P b x = gibbs E P a x * Real.exp (field b x - field a x) := by
  rw [gibbs, gibbs, mul_right_comm, ← Real.exp_add]
  congr 2; ring

theorem Balanced.expect_affine (ha : Balanced E P a) (hb : ∀ v, ∑ i, b v i = 0) :
    𝔼 x, gibbs E P a x * (field b x - field a x + 1) = Zf E P a := by
  have : ∀ x, gibbs E P a x * (field b x - field a x + 1)
      = gibbs E P a x * field b x - gibbs E P a x * field a x + gibbs E P a x := by
    intro x; ring
  simp only [this]
  rw [Finset.expect_add_distrib, Finset.expect_sub_distrib, ha.expect_field hb,
    ha.expect_field ha.centred, Zf]
  ring

/-- **Balanced fields minimise the partition average** among centred fields. -/
theorem Balanced.Zf_le (hP : ∀ e ∈ E, Adm k (P e)) (ha : Balanced E P a)
    (hb : ∀ v, ∑ i, b v i = 0) : Zf E P a ≤ Zf E P b := by
  rw [← ha.expect_affine hb, Zf]
  refine Finset.expect_le_expect fun x _ => ?_
  rw [gibbs_change E P a b x]
  exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (gibbs_nonneg hP a x)

theorem Balanced.Zf_eq (hP : ∀ e ∈ E, Adm k (P e)) (ha : Balanced E P a) (hb : Balanced E P b) :
    Zf E P a = Zf E P b :=
  le_antisymm (ha.Zf_le hP hb.centred) (hb.Zf_le hP ha.centred)

/-- **The balanced density is unique.** -/
theorem Balanced.gibbs_unique (hP : ∀ e ∈ E, Adm k (P e)) (ha : Balanced E P a)
    (hb : Balanced E P b) : gibbs E P a = gibbs E P b := by
  have h0 : 𝔼 x, gibbs E P a x *
      (Real.exp (field b x - field a x) - (field b x - field a x + 1)) = 0 := by
    simp only [mul_sub]
    rw [Finset.expect_sub_distrib, ha.expect_affine hb.centred, ha.Zf_eq hP hb, Zf]
    simp only [← gibbs_change, sub_self]
  rw [Finset.expect_eq_zero_iff_of_nonneg fun x _ => mul_nonneg (gibbs_nonneg hP a x)
    (sub_nonneg.mpr (Real.add_one_le_exp _))] at h0
  funext x
  rw [gibbs_change E P a b x]
  rcases mul_eq_zero.mp (h0 x (Finset.mem_univ x)) with h | h
  · rw [h, zero_mul]
  · by_cases hd : field b x - field a x = 0
    · rw [hd, Real.exp_zero, mul_one]
    · exact absurd h (sub_pos.mpr (Real.add_one_lt_exp hd)).ne'

/-- A system without edges is balanced by zero fields. -/
theorem balanced_empty (P : V × V → Fin k → Fin k → ℝ) : Balanced ∅ P (0 : V → Fin k → ℝ) := by
  have hg : ∀ x : V → Fin k, gibbs ∅ P (0 : V → Fin k → ℝ) x = 1 := by
    intro x; simp [gibbs, field, edgeProd]
  have hZ : Zf ∅ P (0 : V → Fin k → ℝ) = 1 := by simp [Zf, hg]
  refine ⟨by simp, by rw [hZ]; norm_num, fun v u => ?_⟩
  simp only [hg, hZ, one_mul]
  exact expect_coord v u

theorem EdgeEstimate.exists_balanced {C : ℝ} (h : EdgeEstimate E k C)
    (hP : ∀ e ∈ E, Adm k (P e)) : ∃ a, Balanced E P a := by
  rcases E.eq_empty_or_nonempty with rfl | ⟨e, he⟩
  · exact ⟨0, balanced_empty P⟩
  · obtain ⟨a, ha, -⟩ := h P hP e he
    exact ⟨a, ha⟩

/-! ### The change of one edge, §3.5 -/

theorem edgeProd_erase {e : V × V} (he : e ∈ E) (P : V × V → Fin k → Fin k → ℝ) (x : V → Fin k) :
    edgeProd E P x = P e (x e.1) (x e.2) * edgeProd (E.erase e) P x :=
  (Finset.mul_prod_erase E (fun e => P e (x e.1) (x e.2)) he).symm

/-- The value of the partition average after replacing the matrix of `e`. -/
theorem cavity_replace {e : V × V} (he : e ∈ E) (h : ∀ f ∈ E, f ≠ e → P' f = P f)
    {Ce : Fin k → Fin k → ℝ}
    (hC : ∀ U : Fin k → Fin k → ℝ,
      𝔼 x : V → Fin k, Real.exp (field a x) * U (x e.1) (x e.2) * edgeProd (E.erase e) P x
        = Zf E P a * avg₂ fun i j => U i j * Ce i j) :
    Zf E P' a = Zf E P a * avg₂ fun i j => P' e i j * Ce i j := by
  rw [← hC (P' e), Zf]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [gibbs, edgeProd_erase he, mul_assoc]
  congr 2
  exact edgeProd_congr (fun f hf => h f (Finset.mem_of_mem_erase hf) (Finset.ne_of_mem_erase hf)) x

/-- The normalisation of the cavity against its own matrix. -/
theorem avg₂_cavity {e : V × V} (he : e ∈ E) (ha : Balanced E P a) {Ce : Fin k → Fin k → ℝ}
    (hC : ∀ U : Fin k → Fin k → ℝ,
      𝔼 x : V → Fin k, Real.exp (field a x) * U (x e.1) (x e.2) * edgeProd (E.erase e) P x
        = Zf E P a * avg₂ fun i j => U i j * Ce i j) :
    (avg₂ fun i j => P e i j * Ce i j) = 1 := by
  have := cavity_replace (P' := P) he (fun _ _ _ => rfl) hC
  exact (mul_left_cancel₀ ha.pos.ne' (by rw [mul_one]; exact this)).symm

theorem Zf_le_step {e : V × V} (he : e ∈ E) (hP : ∀ e ∈ E, Adm k (P e))
    (hP' : ∀ e ∈ E, Adm k (P' e)) (h : ∀ f ∈ E, f ≠ e → P' f = P f) {κ : ℝ}
    (ha : Balanced E P a) (hc : CavityBound E P a e κ) (hb : Balanced E P' b) :
    Zf E P' b ≤ Zf E P a * Real.exp (κ * avg₂ fun i j => |P' e i j - P e i j|) := by
  obtain ⟨Ce, hCe, hC⟩ := hc
  refine (hb.Zf_le hP' ha.centred).trans ?_
  rw [cavity_replace he h hC]
  refine mul_le_mul_of_nonneg_left ?_ ha.pos.le
  have h1 := avg₂_cavity he ha hC
  have h2 : avg₂ (fun i j => P' e i j - P e i j) = 0 := by
    rw [avg₂_sub, (hP e he).avg₂, (hP' e he).avg₂, sub_self]
  have h3 : (avg₂ fun i j => P' e i j * Ce i j)
      = 1 + avg₂ fun i j => (P' e i j - P e i j) * (Ce i j - 1) := by
    have : ∀ i j, P' e i j * Ce i j
        = (P e i j * Ce i j + (P' e i j - P e i j)) + (P' e i j - P e i j) * (Ce i j - 1) := by
      intro i j; ring
    simp only [this]
    rw [avg₂_add (fun i j => P e i j * Ce i j + (P' e i j - P e i j)),
      avg₂_add (fun i j => P e i j * Ce i j), h1, h2, add_zero]
  have h4 : (avg₂ fun i j => (P' e i j - P e i j) * (Ce i j - 1))
      ≤ κ * avg₂ fun i j => |P' e i j - P e i j| := by
    rw [← avg₂_const_mul]
    refine avg₂_mono fun i j => (le_abs_self _).trans ?_
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hCe i j) (abs_nonneg _)
  rw [h3]
  have := Real.add_one_le_exp (κ * avg₂ fun i j => |P' e i j - P e i j|)
  linarith

/-- **(7) implies (10)**: the logarithm of the minimal partition average is Lipschitz in the
matrices, with constant `C / k` for the average absolute changes. -/
theorem EdgeEstimate.Zf_le_exp {C : ℝ} (hE : EdgeEstimate E k C) (hP : ∀ e ∈ E, Adm k (P e))
    (hP' : ∀ e ∈ E, Adm k (P' e)) (ha : Balanced E P a) (hb : Balanced E P' b) :
    Zf E P' b ≤ Zf E P a
      * Real.exp (C / k * ∑ e ∈ E, avg₂ fun i j => |P' e i j - P e i j|) := by
  suffices H : ∀ T : Finset (V × V), T ⊆ E → ∀ (Q : V × V → Fin k → Fin k → ℝ)
      (c : V → Fin k → ℝ), (∀ e ∈ E, e ∈ T → Q e = P' e) → (∀ e ∈ E, e ∉ T → Q e = P e) →
      Balanced E Q c → Zf E Q c ≤ Zf E P a
        * Real.exp (C / k * ∑ e ∈ T, avg₂ fun i j => |P' e i j - P e i j|) from
    H E subset_rfl P' b (fun _ _ _ => rfl) (fun e he h => absurd he h) hb
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ Q c _ h2 hc
    have := (hc.congr (P' := P) fun e he => h2 e he (Finset.notMem_empty e)).Zf_eq hP ha
    rw [Finset.sum_empty, mul_zero, Real.exp_zero, mul_one, ← this]
    exact le_of_eq (by rw [Zf, Zf, gibbs_congr fun e he => h2 e he (Finset.notMem_empty e)])
  | insert e T heT ih =>
    intro hT Q c h1 h2 hc
    have he : e ∈ E := hT (Finset.mem_insert_self _ _)
    have hadm : ∀ f ∈ E, Adm k (Q f) := by
      intro f hf
      by_cases hfT : f ∈ insert e T
      · rw [h1 f hf hfT]; exact hP' f hf
      · rw [h2 f hf hfT]; exact hP f hf
    set Q₀ : V × V → Fin k → Fin k → ℝ := Function.update Q e (P e) with hQ₀
    have hne : ∀ f, f ≠ e → Q₀ f = Q f := fun f hf => Function.update_of_ne hf _ _
    have hee : Q₀ e = P e := Function.update_self _ _ _
    have hadm₀ : ∀ f ∈ E, Adm k (Q₀ f) := by
      intro f hf
      by_cases hfe : f = e
      · subst hfe; rw [hee]; exact hP f hf
      · rw [hne f hfe]; exact hadm f hf
    obtain ⟨d, hd, hcav⟩ := hE Q₀ hadm₀ e he
    have hIH := ih ((Finset.subset_insert e T).trans hT) Q₀ d
      (fun f hf hfT => by
        have hfe : f ≠ e := fun h => heT (h ▸ hfT)
        rw [hne f hfe]; exact h1 f hf (Finset.mem_insert_of_mem hfT))
      (fun f hf hfT => by
        by_cases hfe : f = e
        · rw [hfe, hee]
        · rw [hne f hfe]
          exact h2 f hf (fun h => (Finset.mem_insert.mp h).elim hfe hfT)) hd
    have hst := Zf_le_step he hadm₀ hadm (fun f _ hfe => (hne f hfe).symm) hd hcav hc
    rw [hee, h1 e he (Finset.mem_insert_self _ _)] at hst
    refine hst.trans ((mul_le_mul_of_nonneg_right hIH (Real.exp_pos _).le).trans (le_of_eq ?_))
    rw [mul_assoc, ← Real.exp_add, Finset.sum_insert heT]
    congr 2; ring

/-! ### The Gibbs inequality on the support -/

/-- **The Jensen step.** For balanced `a` and any centred `b`, the average of `exp (field b)` over
the configurations at which no matrix vanishes is at least `Zf E P a * exp (-∑ G e)`, where `G e`
is the average of `log P e` under the balanced law. -/
theorem Balanced.jensen (hP : ∀ e ∈ E, Adm k (P e)) (ha : Balanced E P a)
    (hb : ∀ v, ∑ i, b v i = 0) {G : V × V → ℝ}
    (hG : ∀ e ∈ E, 𝔼 x, gibbs E P a x * Real.log (P e (x e.1) (x e.2)) = Zf E P a * G e)
    {T : (V → Fin k) → Prop} [DecidablePred T]
    (hT : ∀ x, (∀ e ∈ E, P e (x e.1) (x e.2) ≠ 0) → T x) :
    Zf E P a * Real.exp (-∑ e ∈ E, G e)
      ≤ 𝔼 x, if T x then Real.exp (field b x) else 0 := by
  set s := -∑ e ∈ E, G e with hs
  have hmean : 𝔼 x, gibbs E P a x * (field b x - field a x + 1
      - ∑ e ∈ E, Real.log (P e (x e.1) (x e.2)) - s) = Zf E P a := by
    have : ∀ x, gibbs E P a x * (field b x - field a x + 1
        - ∑ e ∈ E, Real.log (P e (x e.1) (x e.2)) - s)
        = gibbs E P a x * (field b x - field a x + 1)
          - ∑ e ∈ E, gibbs E P a x * Real.log (P e (x e.1) (x e.2)) - s * gibbs E P a x := by
      intro x; rw [← Finset.mul_sum]; ring
    simp only [this]
    rw [Finset.expect_sub_distrib, Finset.expect_sub_distrib, ha.expect_affine hb,
      Finset.expect_sum_comm, Finset.sum_congr rfl hG, ← Finset.mul_sum, ← Finset.mul_expect,
      ← Zf, hs]
    ring
  have hpt : ∀ x, Real.exp s * (gibbs E P a x * (field b x - field a x + 1
      - ∑ e ∈ E, Real.log (P e (x e.1) (x e.2)) - s))
      ≤ if T x then Real.exp (field b x) else 0 := by
    intro x
    by_cases h0 : ∀ e ∈ E, P e (x e.1) (x e.2) ≠ 0
    · rw [ite_eq_left (hT x h0)]
      have hpos : 0 < edgeProd E P x :=
        Finset.prod_pos fun e he => lt_of_le_of_ne ((hP e he).nonneg _ _) (h0 e he).symm
      have hlog : ∑ e ∈ E, Real.log (P e (x e.1) (x e.2)) = Real.log (edgeProd E P x) :=
        (Real.log_prod h0).symm
      rw [hlog]
      have e1 : Real.exp (field b x) = Real.exp s * (gibbs E P a x
          * Real.exp (field b x - field a x - Real.log (edgeProd E P x) - s)) := by
        have : Real.exp (field b x) = Real.exp s * (Real.exp (field a x)
            * Real.exp (Real.log (edgeProd E P x))
            * Real.exp (field b x - field a x - Real.log (edgeProd E P x) - s)) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [this, Real.exp_log hpos, gibbs]
      rw [e1]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (gibbs_nonneg hP a x))
        (Real.exp_pos _).le
      have := Real.add_one_le_exp (field b x - field a x - Real.log (edgeProd E P x) - s)
      linarith
    · push Not at h0
      obtain ⟨e, he, h0⟩ := h0
      have : gibbs E P a x = 0 := by
        rw [gibbs, edgeProd, Finset.prod_eq_zero he h0, mul_zero]
      rw [this, zero_mul, mul_zero]
      split_ifs <;> positivity
  calc Zf E P a * Real.exp s = 𝔼 x, Real.exp s * (gibbs E P a x * (field b x - field a x + 1
      - ∑ e ∈ E, Real.log (P e (x e.1) (x e.2)) - s)) := by
        rw [← Finset.mul_expect, hmean, mul_comm]
    _ ≤ _ := Finset.expect_le_expect fun x _ => hpt x

/-- The average of a pair function under a balanced law, through the cavity. -/
theorem CavityBound.expect_pair {e : V × V} (he : e ∈ E) {Ce : Fin k → Fin k → ℝ}
    (hC : ∀ U : Fin k → Fin k → ℝ,
      𝔼 x : V → Fin k, Real.exp (field a x) * U (x e.1) (x e.2) * edgeProd (E.erase e) P x
        = Zf E P a * avg₂ fun i j => U i j * Ce i j) (W : Fin k → Fin k → ℝ) :
    𝔼 x, gibbs E P a x * W (x e.1) (x e.2)
      = Zf E P a * avg₂ fun i j => P e i j * W i j * Ce i j := by
  rw [← hC fun i j => P e i j * W i j]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [gibbs, edgeProd_erase he]; ring

/-! ### The hypothesis can be satisfied: one edge -/

/-- **Sanity check**: for a single edge the edge estimate holds with every `C ≥ 0`, by zero
fields. -/
theorem edgeEstimate_single {e : V × V} (hne : e.1 ≠ e.2) {C : ℝ} (hC : 0 ≤ C) :
    EdgeEstimate {e} k C := by
  intro P hP f hf
  obtain rfl := Finset.mem_singleton.mp hf
  have hA := hP f hf
  have hg : ∀ x : V → Fin k, gibbs {f} P (0 : V → Fin k → ℝ) x = P f (x f.1) (x f.2) := by
    intro x; simp [gibbs, field, edgeProd]
  have hZ : Zf {f} P (0 : V → Fin k → ℝ) = 1 := by
    simp only [Zf, hg]
    rw [expect_coord₂ hne (P f)]; exact hA.avg₂
  refine ⟨0, ⟨by simp, by rw [hZ]; norm_num, fun v u => ?_⟩, fun _ _ => 1,
    fun _ _ => by simpa using div_nonneg hC (Nat.cast_nonneg k), fun U => ?_⟩
  · simp only [hg, hZ, one_mul]
    by_cases h1 : v = f.1
    · subst h1
      rw [expect_coord₂ hne (fun i j => P f i j * u i)]
      simp only [← Finset.expect_mul, hA.expect_row, one_mul]
    · by_cases h2 : v = f.2
      · subst h2
        rw [expect_coord₂ hne (fun i j => P f i j * u j), Finset.expect_comm]
        simp only [← Finset.expect_mul, hA.expect_col, one_mul]
      · rw [← expect_mix {v}]
        have : ∀ y z : V → Fin k, P f ((({v} : Finset V).piecewise y z) f.1)
            ((({v} : Finset V).piecewise y z) f.2) * u ((({v} : Finset V).piecewise y z) v)
            = P f (z f.1) (z f.2) * u (y v) := by
          intro y z
          simp [Finset.piecewise, Ne.symm h1, Ne.symm h2]
        simp only [this, ← Finset.expect_mul]
        rw [expect_coord₂ hne (P f), ← avg₂, hA.avg₂]
        simp only [one_mul]
        exact expect_coord v u
  · rw [hZ]
    simp only [field, edgeProd, Finset.erase_singleton, Finset.prod_empty, Pi.zero_apply,
      Finset.sum_const_zero, Real.exp_zero, one_mul, mul_one]
    exact expect_coord₂ hne U

end Outerplanar.Wecc.Dichotomy
