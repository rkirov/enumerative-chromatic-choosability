/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Top.Edge

/-!
# The minimal partition average and its second differences

`FF E P` is the logarithm of the least partition average over centred fields, that is, its value at balanced
fields.

* `FF_relabel`: it does not change when the labels at the vertices are permuted.
* `second_difference`: let `e` be an edge, and let `A j`, `B j` be pairs of systems which agree at `e`, such that
  every other edge distinguishes `A j` from `B j` for at most one `j`. If the matrix of `e` is replaced by `M' j`
  in both systems, the change of `FF (A j)` minus the change of `FF (B j)` has a sum over `j` of order `t / k`
  times the change of the matrix. The proof moves along the segment between the two matrices in `n` steps. The
  influence bound applies at each step to the whole family, and the error of order `1 / n` telescopes.

## Provenance

Part of the proof in `Outerplanar/Wecc/LinearThreshold.md`. By Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset Filter Topology
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k] {G : SimpleGraph V} {t : ℕ}
  {E : Finset (V × V)} {P P' : V × V → Fin k → Fin k → ℝ} {a b : V → Fin k → ℝ} {e : V × V}

open Classical in
/-- The logarithm of the least partition average. -/
noncomputable def FF (E : Finset (V × V)) (P : V × V → Fin k → Fin k → ℝ) : ℝ :=
  if h : ∃ a, Balanced E P a then Real.log (Zf E P h.choose) else 0

theorem FF_eq (hP : ∀ e ∈ E, Adm k (P e)) (ha : Balanced E P a) : FF E P = Real.log (Zf E P a) := by
  have h : ∃ a, Balanced E P a := ⟨a, ha⟩
  rw [FF, dite_eq_left h, h.choose_spec.Zf_eq hP ha]

theorem FF_congr (hP : ∀ e ∈ E, Adm k (P e)) (hP0 : ∀ e ∈ E, ∀ i j, 0 < P e i j)
    (h : ∀ e ∈ E, P e = P' e) : FF E P = FF E P' := by
  obtain ⟨a, ha⟩ := exists_balanced_of_pos hP0
  rw [FF_eq hP ha, FF_eq (fun e he => h e he ▸ hP e he) (ha.congr h), Zf, Zf, gibbs_congr h]

/-- Permuting the labels at every vertex. -/
theorem FF_relabel (hP : ∀ e ∈ E, Adm k (P e)) (hP' : ∀ e ∈ E, Adm k (P' e))
    (hP0 : ∀ e ∈ E, ∀ i j, 0 < P e i j) (τ : V → Equiv.Perm (Fin k))
    (h : ∀ e ∈ E, ∀ i j, P' e i j = P e (τ e.1 i) (τ e.2 j)) : FF E P' = FF E P := by
  obtain ⟨a, ha⟩ := exists_balanced_of_pos hP0
  set b : V → Fin k → ℝ := fun v i => a v (τ v i)
  have hg : ∀ x : V → Fin k, gibbs E P' b x = gibbs E P a fun v => τ v (x v) := fun x => by
    rw [gibbs, gibbs]
    congr 1
    exact prod_congr rfl fun e he => h e he _ _
  have hs : ∀ φ : (V → Fin k) → ℝ, 𝔼 x : V → Fin k, φ (fun v => τ v (x v)) = 𝔼 x, φ x := fun φ =>
    Fintype.expect_equiv (Equiv.piCongrRight τ) _ _ fun _ => rfl
  have hZ : Zf E P' b = Zf E P a := by
    simp only [Zf, hg]
    exact hs _
  have hb : Balanced E P' b := by
    refine ⟨fun v => ?_, hZ ▸ ha.pos, fun v u => ?_⟩
    · exact (Equiv.sum_comp (τ v) (a v)).trans (ha.centred v)
    · have h1 := ha.unif v fun i => u ((τ v).symm i)
      have h2 : 𝔼 i, u ((τ v).symm i) = 𝔼 i, u i := Fintype.expect_equiv (τ v).symm _ _ fun _ => rfl
      rw [h2, ← hs] at h1
      simp only [Equiv.symm_apply_apply] at h1
      simp only [hg, hZ]
      exact h1
  rw [FF_eq hP' hb, FF_eq hP ha, hZ]

/-- Trial fields. -/
theorem FF_le (hP : ∀ e ∈ E, Adm k (P e)) (hP0 : ∀ e ∈ E, ∀ i j, 0 < P e i j)
    (hb : ∀ v, ∑ i, b v i = 0) : FF E P ≤ Real.log (Zf E P b) := by
  obtain ⟨a, ha⟩ := exists_balanced_of_pos hP0
  rw [FF_eq hP ha]
  exact Real.log_le_log ha.pos (ha.Zf_le hP hb)

/-- **Replacing the matrix of one edge.** -/
theorem FF_step (he : e ∈ E) (hP : ∀ e ∈ E, Adm k (P e)) (hP' : ∀ e ∈ E, Adm k (P' e))
    (hP0' : ∀ e ∈ E, ∀ i j, 0 < P' e i j) (h : ∀ f ∈ E, f ≠ e → P' f = P f) (ha : Balanced E P a)
    (hC : CavId E P a e (cav E P a e)) :
    FF E P' ≤ FF E P + avg₂ fun i j => (P' e i j - P e i j) * cav E P a e i j := by
  have h1 := FF_le (b := a) hP' hP0' ha.centred
  have h2 := cavity_replace he h hC
  have h3 := avg₂_cavity he ha hC
  have h4 : 0 < Zf E P' a := expect_pos (fun x _ => mul_pos (Real.exp_pos _)
    (prod_pos fun e he => hP0' e he _ _)) univ_nonempty
  have h5 : 0 < avg₂ fun i j => P' e i j * cav E P a e i j := by
    rw [h2] at h4
    exact pos_of_mul_pos_of_pos_left' h4 ha.pos
  rw [h2, Real.log_mul ha.pos.ne' h5.ne', ← FF_eq hP ha] at h1
  have h6 := Real.log_le_sub_one_of_pos h5
  have h7 : (avg₂ fun i j => (P' e i j - P e i j) * cav E P a e i j)
      = (avg₂ fun i j => P' e i j * cav E P a e i j) - 1 := by
    rw [← h3, ← avg₂_sub]
    exact congrArg avg₂ (funext fun i => funext fun j => sub_mul _ _ _)
  rw [h7]; linarith
where
  pos_of_mul_pos_of_pos_left' {x y : ℝ} (h : 0 < x * y) (hx : 0 < x) : 0 < y :=
    (mul_pos_iff_of_pos_left hx).mp h

/-- An average of products against the largest value of one factor. -/
theorem avg₂_mul_le {U W : Fin k → Fin k → ℝ} {c κ : ℝ} (hU : avg₂ (fun i j => |U i j|) ≤ κ)
    (hc : 0 ≤ c) (hW : ∀ i j, |W i j| ≤ c) : avg₂ (fun i j => U i j * W i j) ≤ κ * c := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hU hc)
  rw [mul_comm, ← avg₂_const_mul]
  refine avg₂_mono fun i j => (le_abs_self _).trans ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hW i j) (abs_nonneg _)

/-- A finite set can be exhausted one element at a time. -/
theorem exists_exhaustion {ι : Type} [DecidableEq ι] (s : Finset ι) :
    ∃ T : ι → Finset ι, (∀ i ∈ s, i ∉ T i) ∧
      ∀ Ψ : Finset ι → ℝ, Ψ s - Ψ ∅ = ∑ i ∈ s, (Ψ (insert i (T i)) - Ψ (T i)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨T, h1, h2⟩ := ih
    refine ⟨fun i => if i = a then s else T i, fun i hi => ?_, fun Ψ => ?_⟩
    · by_cases h : i = a
      · subst h; simpa using ha
      · simp only [h, ite_false]; exact h1 i ((mem_insert.mp hi).resolve_left h)
    · rw [sum_insert ha]
      have : ∑ i ∈ s, (Ψ (insert i (if i = a then s else T i)) - Ψ (if i = a then s else T i))
          = ∑ i ∈ s, (Ψ (insert i (T i)) - Ψ (T i)) := sum_congr rfl fun i hi => by
        rw [ite_eq_right fun e : i = a => ha (e ▸ hi)]
      rw [this, ← h2]
      simp

section Main

variable (hG : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G) (ht : 1 ≤ t)
  (hN : Num k t (3 * t + 3)) (hO : Orients G E) {J : Type} [Fintype J]
include hG ht hN hO

/-- **Second differences, summed over a family.** -/
theorem second_difference {A B : J → V × V → Fin k → Fin k → ℝ} {M' : J → Fin k → Fin k → ℝ} {κ : ℝ}
    (he : e ∈ E) (hA : ∀ j, ∀ e ∈ E, Adm k (A j e)) (hB : ∀ j, ∀ e ∈ E, Adm k (B j e))
    (hA0 : ∀ j, ∀ e ∈ E, ∀ i c, 0 < A j e i c) (hB0 : ∀ j, ∀ e ∈ E, ∀ i c, 0 < B j e i c)
    (hM : ∀ j, Adm k (M' j)) (hM0 : ∀ j i c, 0 < M' j i c) (hsame : ∀ j, A j e = B j e)
    (hdisj : ∀ f ∈ E, ∀ j j', A j f ≠ B j f → A j' f ≠ B j' f → j = j') (hκ : 0 ≤ κ)
    (hch : ∀ j, avg₂ (fun i c => |M' j i c - A j e i c|) ≤ κ) :
    ∑ j, ((FF E (Function.update (A j) e (M' j)) - FF E (A j))
      - (FF E (Function.update (B j) e (M' j)) - FF E (B j)))
      ≤ κ * (14 * 10 ^ 7 * (Quadratic.rate k * (3 * t + 3 : ℕ))) := by
  classical
  set ξ := 14 * 10 ^ 7 * (Quadratic.rate k * ((3 * t + 3 : ℕ) : ℝ)) with hξ
  -- the segment
  let mx : J → ℝ → Fin k → Fin k → ℝ := fun j τ i c => (1 - τ) * A j e i c + τ * M' j i c
  let Aτ : J → ℝ → V × V → Fin k → Fin k → ℝ := fun j τ => Function.update (A j) e (mx j τ)
  let Bτ : J → ℝ → V × V → Fin k → Fin k → ℝ := fun j τ => Function.update (B j) e (mx j τ)
  have hmxA : ∀ j τ, 0 ≤ τ → τ ≤ 1 → Adm k (mx j τ) := fun j τ h0 h1 => (hA j e he).segment (hM j) h0 h1
  have hmx0 : ∀ j τ, 0 ≤ τ → τ ≤ 1 → ∀ i c, 0 < mx j τ i c := by
    intro j τ h0 h1 i c
    have p1 := hA0 j e he i c
    have p2 := hM0 j i c
    rcases h0.eq_or_lt with h | h
    · simp only [mx, ← h]; linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) p1.le) (mul_pos h p2)
  have hAA : ∀ j τ, 0 ≤ τ → τ ≤ 1 → ∀ f ∈ E, Adm k (Aτ j τ f) := fun j τ h0 h1 f hf => by
    by_cases h : f = e
    · subst h; simp only [Aτ, Function.update_self]; exact hmxA j τ h0 h1
    · simp only [Aτ, Function.update_of_ne h]; exact hA j f hf
  have hBB : ∀ j τ, 0 ≤ τ → τ ≤ 1 → ∀ f ∈ E, Adm k (Bτ j τ f) := fun j τ h0 h1 f hf => by
    by_cases h : f = e
    · subst h; simp only [Bτ, Function.update_self]; exact hmxA j τ h0 h1
    · simp only [Bτ, Function.update_of_ne h]; exact hB j f hf
  have hAA0 : ∀ j τ, 0 ≤ τ → τ ≤ 1 → ∀ f ∈ E, ∀ i c, 0 < Aτ j τ f i c := fun j τ h0 h1 f hf => by
    by_cases h : f = e
    · subst h; simp only [Aτ, Function.update_self]; exact hmx0 j τ h0 h1
    · simp only [Aτ, Function.update_of_ne h]; exact hA0 j f hf
  have hBB0 : ∀ j τ, 0 ≤ τ → τ ≤ 1 → ∀ f ∈ E, ∀ i c, 0 < Bτ j τ f i c := fun j τ h0 h1 f hf => by
    by_cases h : f = e
    · subst h; simp only [Bτ, Function.update_self]; exact hmx0 j τ h0 h1
    · simp only [Bτ, Function.update_of_ne h]; exact hB0 j f hf
  -- balanced fields
  have hexA : ∀ j τ, ∃ a, 0 ≤ τ → τ ≤ 1 → Balanced E (Aτ j τ) a := fun j τ => by
    by_cases h : 0 ≤ τ ∧ τ ≤ 1
    · obtain ⟨a, ha⟩ := exists_balanced_of_pos (hAA0 j τ h.1 h.2); exact ⟨a, fun _ _ => ha⟩
    · exact ⟨0, fun h0 h1 => absurd ⟨h0, h1⟩ h⟩
  have hexB : ∀ j τ, ∃ a, 0 ≤ τ → τ ≤ 1 → Balanced E (Bτ j τ) a := fun j τ => by
    by_cases h : 0 ≤ τ ∧ τ ≤ 1
    · obtain ⟨a, ha⟩ := exists_balanced_of_pos (hBB0 j τ h.1 h.2); exact ⟨a, fun _ _ => ha⟩
    · exact ⟨0, fun h0 h1 => absurd ⟨h0, h1⟩ h⟩
  choose aA haA using hexA
  choose aB haB using hexB
  let N : J → Fin k → Fin k → ℝ := fun j i c => M' j i c - A j e i c
  let nA : J → ℝ → ℝ := fun j τ => avg₂ fun i c => N j i c * cav E (Aτ j τ) (aA j τ) e i c
  let nB : J → ℝ → ℝ := fun j τ => avg₂ fun i c => N j i c * cav E (Bτ j τ) (aB j τ) e i c
  -- one step of the segment, in both directions
  have stepA : ∀ j τ τ', 0 ≤ τ → τ ≤ 1 → 0 ≤ τ' → τ' ≤ 1 →
      FF E (Aτ j τ') ≤ FF E (Aτ j τ) + (τ' - τ) * nA j τ := by
    intro j τ τ' h0 h1 h0' h1'
    refine (FF_step he (hAA j τ h0 h1) (hAA j τ' h0' h1') (hAA0 j τ' h0' h1') (fun f _ hf => ?_)
      (haA j τ h0 h1) (cavId_of_pos hG ht hN hO (hAA j τ h0 h1) (hAA0 j τ h0 h1) (haA j τ h0 h1) he)).trans
      (le_of_eq ?_)
    · simp only [Aτ, Function.update_of_ne hf]
    · simp only [nA]
      rw [← avg₂_const_mul]
      congr 2
      funext i c
      simp only [Aτ, Function.update_self, mx, N]; ring
  have stepB : ∀ j τ τ', 0 ≤ τ → τ ≤ 1 → 0 ≤ τ' → τ' ≤ 1 →
      FF E (Bτ j τ') ≤ FF E (Bτ j τ) + (τ' - τ) * nB j τ := by
    intro j τ τ' h0 h1 h0' h1'
    refine (FF_step he (hBB j τ h0 h1) (hBB j τ' h0' h1') (hBB0 j τ' h0' h1') (fun f _ hf => ?_)
      (haB j τ h0 h1) (cavId_of_pos hG ht hN hO (hBB j τ h0 h1) (hBB0 j τ h0 h1) (haB j τ h0 h1) he)).trans
      (le_of_eq ?_)
    · simp only [Bτ, Function.update_of_ne hf]
    · simp only [nB]
      rw [← avg₂_const_mul]
      congr 2
      funext i c
      simp only [Bτ, Function.update_self, mx, N]; ring
  -- the influence bound at one time
  have hinf : ∀ τ, 0 ≤ τ → τ ≤ 1 → ∑ j, (nA j τ - nB j τ) ≤ κ * ξ := by
    intro τ h0 h1
    let W : J → Fin k → Fin k → ℝ := fun j i c =>
      cav E (Bτ j τ) (aB j τ) e i c - cav E (Aτ j τ) (aA j τ) e i c
    have hmax : ∀ j, ∃ p : Fin k × Fin k, ∀ i c, |W j i c| ≤ |W j p.1 p.2| := fun j => by
      obtain ⟨p, hp⟩ := Finite.exists_max fun p : Fin k × Fin k => |W j p.1 p.2|
      exact ⟨p, fun i c => hp (i, c)⟩
    choose p hp using hmax
    have hfam : Fam E (fun j => Aτ j τ) (fun j => Bτ j τ) (fun j => aA j τ) fun j => aB j τ :=
      ⟨fun j => hAA j τ h0 h1, fun j => hBB j τ h0 h1, fun j => hAA0 j τ h0 h1,
        fun j => hBB0 j τ h0 h1, fun j => haA j τ h0 h1, fun j => haB j τ h0 h1,
        fun f hf j j' h h' => by
          by_cases hfe : f = e
          · subst hfe; exact absurd (by simp only [Aτ, Bτ, Function.update_self]) h
          · simp only [Aτ, Bτ, Function.update_of_ne hfe] at h h'
            exact hdisj f hf j j' h h'⟩
    have h2 := edge_influence hG ht hN hO hfam he
      (fun j => by simp only [Aτ, Bτ, Function.update_self]) (fun j => (p j).1) fun j => (p j).2
    have h3 : ∀ j, nA j τ - nB j τ ≤ κ * |W j (p j).1 (p j).2| := fun j => by
      have e1 : nA j τ - nB j τ = avg₂ fun i c => N j i c * (-W j i c) := by
        simp only [nA, nB]
        rw [← avg₂_sub]
        congr 1
        funext i c
        simp only [W]; ring
      rw [e1]
      exact avg₂_mul_le (hch j) (abs_nonneg _) fun i c => by rw [abs_neg]; exact hp j i c
    refine (sum_le_sum fun j _ => h3 j).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left h2 hκ
  -- the sum over the steps
  have hends : ∀ j, Aτ j 0 = A j ∧ Aτ j 1 = Function.update (A j) e (M' j) ∧ Bτ j 0 = B j ∧
      Bτ j 1 = Function.update (B j) e (M' j) := by
    intro j
    have m0 : mx j 0 = A j e := by funext i c; simp [mx]
    have m1 : mx j 1 = M' j := by funext i c; simp [mx]
    refine ⟨?_, by simp only [Aτ, m1], ?_, by simp only [Bτ, m1]⟩
    · simp only [Aτ, m0, Function.update_eq_self]
    · simp only [Bτ, m0, hsame j, Function.update_eq_self]
  set S := ∑ j, ((FF E (Function.update (A j) e (M' j)) - FF E (A j))
    - (FF E (Function.update (B j) e (M' j)) - FF E (B j))) with hS
  set c₀ := ∑ j, (nB j 0 - nB j 1)
  have main : ∀ n : ℕ, S ≤ κ * ξ + c₀ / ((n : ℝ) + 1) := by
    intro n
    set h : ℝ := 1 / ((n : ℝ) + 1) with hh
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hh0 : 0 < h := by positivity
    have hnh : ((n : ℝ) + 1) * h = 1 := by rw [hh]; field_simp
    have hτ : ∀ s : ℕ, s ≤ n + 1 → 0 ≤ s * h ∧ s * h ≤ 1 := fun s hs => by
      refine ⟨by positivity, ?_⟩
      rw [← hnh]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hh0.le
    let D : J → ℕ → ℝ := fun j s => FF E (Aτ j (s * h)) - FF E (Bτ j (s * h))
    have hD : ∀ j, ∀ s < n + 1, D j (s + 1) - D j s
        ≤ h * (nA j (s * h) - nB j (s * h)) + h * (nB j (s * h) - nB j ((s + 1 : ℕ) * h)) := by
      intro j s hs
      obtain ⟨t0, t1⟩ := hτ s hs.le
      obtain ⟨t0', t1'⟩ := hτ (s + 1) hs
      have a1 := stepA j _ _ t0 t1 t0' t1'
      have b1 := stepB j _ _ t0' t1' t0 t1
      have e1 : ((s + 1 : ℕ) : ℝ) * h - s * h = h := by push_cast; ring
      have e2 : (s : ℝ) * h - (s + 1 : ℕ) * h = -h := by push_cast; ring
      rw [e1] at a1
      rw [e2] at b1
      simp only [D]
      linarith
    have hDsum : ∀ j, (FF E (Function.update (A j) e (M' j)) - FF E (A j))
        - (FF E (Function.update (B j) e (M' j)) - FF E (B j)) = ∑ s ∈ range (n + 1), (D j (s + 1) - D j s) := by
      intro j
      rw [sum_range_sub]
      obtain ⟨e1, e2, e3, e4⟩ := hends j
      have h1 : ((n + 1 : ℕ) : ℝ) * h = 1 := by push_cast; exact hnh
      simp only [D, h1, Nat.cast_zero, zero_mul, e1, e2, e3, e4]
      ring
    have hle : S ≤ ∑ s ∈ range (n + 1), h * ∑ j, (nA j (s * h) - nB j (s * h))
        + ∑ j, h * ∑ s ∈ range (n + 1), (nB j (s * h) - nB j ((s + 1 : ℕ) * h)) := by
      rw [hS]
      simp only [hDsum, mul_sum]
      rw [sum_comm (s := range (n + 1)), ← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      rw [← sum_add_distrib]
      exact sum_le_sum fun s hs => hD j s (mem_range.mp hs)
    refine hle.trans (add_le_add ?_ (le_of_eq ?_))
    · refine (sum_le_sum fun s hs => mul_le_mul_of_nonneg_left
        (hinf _ (hτ s (mem_range.mp hs).le).1 (hτ s (mem_range.mp hs).le).2) hh0.le).trans (le_of_eq ?_)
      rw [sum_const, card_range, nsmul_eq_mul]
      push_cast
      rw [← mul_assoc, hnh, one_mul]
    · have : ∀ j, ∑ s ∈ range (n + 1), (nB j (s * h) - nB j ((s + 1 : ℕ) * h)) = nB j 0 - nB j 1 := by
        intro j
        rw [sum_range_sub' (fun s : ℕ => nB j (s * h))]
        have h1 : ((n + 1 : ℕ) : ℝ) * h = 1 := by push_cast; exact hnh
        simp only [h1, Nat.cast_zero, zero_mul]
      simp only [this]
      rw [← mul_sum, hh]
      change 1 / ((n : ℝ) + 1) * c₀ = _
      ring
  have hlim : Tendsto (fun n : ℕ => κ * ξ + c₀ / ((n : ℝ) + 1)) atTop (𝓝 (κ * ξ + 0)) := by
    refine tendsto_const_nhds.add ?_
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c₀
    simpa [div_eq_mul_inv] using this
  rw [add_zero] at hlim
  exact ge_of_tendsto' hlim main

end Main

end Outerplanar.Wecc.Dichotomy
