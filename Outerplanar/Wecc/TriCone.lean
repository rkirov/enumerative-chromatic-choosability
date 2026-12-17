/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.ConedPath
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Paths coned over a triangle: Theorem A

`tcG m e` (for `m : ι → ℕ`, `e : ι → Equiv.Perm (Fin 3)`) is a triangle `inl 0, inl 1, inl 2`
together with, for every `i : ι`, a path `inr ⟨i, 0⟩ – … – inr ⟨i, m i⟩` (`m i + 1` vertices) whose
vertices are all adjacent to the triangle vertex `e i 0` (the *hub*), whose first vertex is adjacent
to `e i 1` and whose last vertex is adjacent to `e i 2`. These are exactly the graphs of Theorem A
of the note: every component of `G − T` is a path coned over the triangle `T`.

* `wZ_tcG` — the weighted count is a sum over the injective colourings `t` of the triangle of
  `∏ ω(t) · ∏_i pathW (lists minus t (e i 0)) (t (e i 1)) (t (e i 2))`;
* `colConst_tcG` — `P(tcG m e, k) = k (k - 1) (k - 2) ∏_i A′_{m i}` with `A′_m = pA (k - 1) m`;
* `wecc_tcG` — **Theorem A**: `tcG m e` is weighted `k`-ECC for every `k ≥ 4`.

The proof restricts the sum to a triangle law `T` (`exists_triLaw`), applies AM–GM over `T`, and
bounds each path by the inequality (∗) (`cone_sum`).

## Provenance

`ai_research_notes/k24free/FABLE_CASE3.md`, §3 (Theorem A and its proof), refereed in
`ai_research_notes/k24free/REFEREE_CASE3.md`, §2.1 (2026-11 AI research collaboration on this
repository).

Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The vertices of `tcG m e`. -/
abbrev TcV (ι : Type) (m : ι → ℕ) : Type := Fin 3 ⊕ (Σ i : ι, Fin (m i + 1))

/-- A triangle vertex `a` is adjacent to the path vertex `v`. -/
def coneAdj (m : ι → ℕ) (e : ι → Equiv.Perm (Fin 3)) (a : Fin 3) (v : Σ i : ι, Fin (m i + 1)) :
    Prop :=
  a = e v.1 0 ∨ (a = e v.1 1 ∧ v.2 = 0) ∨ (a = e v.1 2 ∧ v.2 = Fin.last _)

instance (m : ι → ℕ) (e : ι → Equiv.Perm (Fin 3)) (a : Fin 3) (v : Σ i : ι, Fin (m i + 1)) :
    Decidable (coneAdj m e a v) := by
  unfold coneAdj; infer_instance

/-- The adjacency of `tcG m e`. -/
def tcAdj (m : ι → ℕ) (e : ι → Equiv.Perm (Fin 3)) : TcV ι m → TcV ι m → Prop
  | .inl a, .inl b => a ≠ b
  | .inl a, .inr v => coneAdj m e a v
  | .inr v, .inl a => coneAdj m e a v
  | .inr v, .inr w => v.1 = w.1 ∧ (v.2.val + 1 = w.2.val ∨ w.2.val + 1 = v.2.val)

/-- **Paths coned over a triangle.** -/
def tcG (m : ι → ℕ) (e : ι → Equiv.Perm (Fin 3)) : SimpleGraph (TcV ι m) where
  Adj := tcAdj m e
  symm := ⟨by
    intro v w h
    rcases v with a | v <;> rcases w with b | w <;> simp only [tcAdj] at h ⊢
    · exact Ne.symm h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    intro v h
    rcases v with a | v <;> simp only [tcAdj] at h
    · exact h rfl
    · omega⟩

instance (m : ι → ℕ) (e : ι → Equiv.Perm (Fin 3)) : DecidableRel (tcG m e).Adj := fun v w =>
  match v, w with
  | .inl a, .inl b => inferInstanceAs (Decidable (a ≠ b))
  | .inl a, .inr v => inferInstanceAs (Decidable (coneAdj m e a v))
  | .inr v, .inl a => inferInstanceAs (Decidable (coneAdj m e a v))
  | .inr v, .inr w => inferInstanceAs
      (Decidable (v.1 = w.1 ∧ (v.2.val + 1 = w.2.val ∨ w.2.val + 1 = v.2.val)))

/-- The condition on path `i`, for the colour `b` of its hub and `c`, `d` of its ends. -/
def ConeOK (m : ι → ℕ) (b c d : ℕ) (g : (Σ i : ι, Fin (m i + 1)) → ℕ) (i : ι) : Prop :=
  (∀ j, g ⟨i, j⟩ ≠ b) ∧ g ⟨i, 0⟩ ≠ c ∧ g ⟨i, Fin.last _⟩ ≠ d ∧
    ∀ j : Fin (m i), g ⟨i, j.castSucc⟩ ≠ g ⟨i, j.succ⟩

instance (m : ι → ℕ) (b c d : ℕ) (g : (Σ i : ι, Fin (m i + 1)) → ℕ) (i : ι) :
    Decidable (ConeOK m b c d g i) := by
  unfold ConeOK; infer_instance

theorem tcG_proper_iff (m : ι → ℕ) (e : ι → Equiv.Perm (Fin 3)) (t : Fin 3 → ℕ)
    (g : (Σ i : ι, Fin (m i + 1)) → ℕ) :
    (tcG m e).IsProperColoring (Sum.elim t g) ↔
      Function.Injective t ∧ ∀ i, ConeOK m (t (e i 0)) (t (e i 1)) (t (e i 2)) g i := by
  constructor
  · intro hf
    refine ⟨fun a b hab => ?_, fun i => ⟨fun j h => ?_, fun h => ?_, fun h => ?_, fun j h => ?_⟩⟩
    · by_contra hne
      exact hf (v := .inl a) (w := .inl b) hne (by simpa using hab)
    · exact hf (v := .inl (e i 0)) (w := .inr ⟨i, j⟩) (Or.inl rfl) (by simpa using h.symm)
    · exact hf (v := .inl (e i 1)) (w := .inr ⟨i, 0⟩) (Or.inr (Or.inl ⟨rfl, rfl⟩))
        (by simpa using h.symm)
    · exact hf (v := .inl (e i 2)) (w := .inr ⟨i, Fin.last _⟩) (Or.inr (Or.inr ⟨rfl, rfl⟩))
        (by simpa using h.symm)
    · exact hf (v := .inr ⟨i, j.castSucc⟩) (w := .inr ⟨i, j.succ⟩) ⟨rfl, Or.inl (by simp)⟩
        (by simpa using h)
  · rintro ⟨ht, h⟩ v w hvw
    rcases v with a | ⟨i, j⟩ <;> rcases w with b | ⟨i', j'⟩
    · exact fun e => hvw (ht (by simpa using e))
    · rcases hvw with hv | ⟨hv, hj⟩ | ⟨hv, hj⟩
      · simp only at hv; subst hv
        exact fun e => (h i').1 j' (by simpa using e.symm)
      · simp only at hv hj; subst hv; rw [hj]
        exact fun e => (h i').2.1 (by simpa using e.symm)
      · simp only at hv hj; subst hv; rw [hj]
        exact fun e => (h i').2.2.1 (by simpa using e.symm)
    · rcases hvw with hv | ⟨hv, hj⟩ | ⟨hv, hj⟩
      · simp only at hv; subst hv
        exact fun e => (h i).1 j (by simpa using e)
      · simp only at hv hj; subst hv; rw [hj]
        exact fun e => (h i).2.1 (by simpa using e)
      · simp only at hv hj; subst hv; rw [hj]
        exact fun e => (h i).2.2.1 (by simpa using e)
    · obtain ⟨hii, hjj⟩ := hvw
      simp only at hii hjj
      subst hii
      rcases hjj with hj | hj
      · have hlt : j.val < m i := by
          have h2 : j'.val < m i + 1 := j'.isLt
          omega
        have e1 : j = (⟨j.val, hlt⟩ : Fin (m i)).castSucc := Fin.ext rfl
        have e2 : j' = (⟨j.val, hlt⟩ : Fin (m i)).succ := Fin.ext (by simp [hj])
        rw [e1, e2]
        exact (h i).2.2.2 _
      · have hlt : j'.val < m i := by
          have h2 : j.val < m i + 1 := j.isLt
          omega
        have e1 : j' = (⟨j'.val, hlt⟩ : Fin (m i)).castSucc := Fin.ext rfl
        have e2 : j = (⟨j'.val, hlt⟩ : Fin (m i)).succ := Fin.ext (by simp [hj])
        rw [e1, e2]
        exact fun e => (h i).2.2.2 _ e.symm

/-- Sums over assignments of a sum type. -/
theorem sum_piFinset_sum {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (L : α ⊕ β → Finset ℕ) (g : (α ⊕ β → ℕ) → ℝ) :
    ∑ f ∈ Fintype.piFinset L, g f = ∑ t ∈ Fintype.piFinset (fun a => L (.inl a)),
      ∑ s ∈ Fintype.piFinset (fun b => L (.inr b)), g (Sum.elim t s) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p => Sum.elim p.1 p.2) (fun f => (fun a => f (.inl a),
    fun b => f (.inr b))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨t, s⟩ hp
    simp only [mem_product, Fintype.mem_piFinset] at hp
    rw [Fintype.mem_piFinset]
    rintro (a | b)
    · simpa using hp.1 a
    · simpa using hp.2 b
  · intro f hf
    rw [Fintype.mem_piFinset] at hf
    simp only [mem_product, Fintype.mem_piFinset]
    exact ⟨fun a => hf _, fun b => hf _⟩
  · rintro ⟨t, s⟩ _
    rfl
  · intro f _
    funext v
    rcases v with a | b <;> rfl
  · intro p _
    rfl

/-- The lists and weights of path `i`, with the colour `b` of its hub removed. -/
abbrev cL (m : ι → ℕ) (L : TcV ι m → Finset ℕ) (i : ι) (b : ℕ) : Fin (m i + 1) → Finset ℕ :=
  fun j => (L (.inr ⟨i, j⟩)).erase b

abbrev cω (m : ι → ℕ) (ω : TcV ι m → ℕ → ℝ) (i : ι) : Fin (m i + 1) → ℕ → ℝ :=
  fun j => ω (.inr ⟨i, j⟩)

/-- The profile of path `i` for the colouring `t` of the triangle. -/
noncomputable def coneW (m : ι → ℕ) (e : ι → Equiv.Perm (Fin 3)) (L : TcV ι m → Finset ℕ)
    (ω : TcV ι m → ℕ → ℝ) (i : ι) (t : Fin 3 → ℕ) : ℝ :=
  pathW (m i) (cL m L i (t (e i 0))) (cω m ω i) (t (e i 1)) (t (e i 2))

/-- **The weighted count of `tcG m e`.** -/
theorem wZ_tcG (m : ι → ℕ) (e : ι → Equiv.Perm (Fin 3)) (L : TcV ι m → Finset ℕ)
    (ω : TcV ι m → ℕ → ℝ) :
    wZ (tcG m e) L ω = ∑ t ∈ Fintype.piFinset (fun a => L (.inl a)),
      if Function.Injective t then (∏ a, ω (.inl a) (t a)) * ∏ i, coneW m e L ω i t else 0 := by
  rw [wZ, SimpleGraph.colorings, Finset.sum_filter, sum_piFinset_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : Function.Injective t
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]
    unfold coneW
    simp_rw [← sum_pathCols, Finset.prod_univ_sum, Finset.mul_sum]
    have hc : ∀ s, (tcG m e).IsProperColoring (Sum.elim t s) ↔
        ∀ i, ConeOK m (t (e i 0)) (t (e i 1)) (t (e i 2)) s i := fun s => by
      rw [tcG_proper_iff]; exact and_iff_right ht
    rw [Finset.sum_congr rfl fun s _ => ite_congr (propext (hc s)) (fun _ => rfl) (fun _ => rfl),
      ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun g i j => g ⟨i, j⟩) (fun p v => p v.1 v.2) ?_ ?_ ?_ ?_ ?_
    · intro g hg
      rw [mem_filter, Fintype.mem_piFinset] at hg
      rw [Fintype.mem_piFinset]
      intro i
      simp only [pathCols, mem_filter, Fintype.mem_piFinset, mem_erase]
      exact ⟨fun j => ⟨(hg.2 i).1 j, hg.1 _⟩, (hg.2 i).2.1, (hg.2 i).2.2.1, (hg.2 i).2.2.2⟩
    · intro p hp
      rw [Fintype.mem_piFinset] at hp
      rw [mem_filter, Fintype.mem_piFinset]
      refine ⟨fun v => ?_, fun i => ?_⟩
      · have := hp v.1
        simp only [pathCols, mem_filter, Fintype.mem_piFinset, mem_erase] at this
        exact (this.1 v.2).2
      · have := hp i
        simp only [pathCols, mem_filter, Fintype.mem_piFinset, mem_erase] at this
        exact ⟨fun j => (this.1 j).1, this.2.1, this.2.2.1, this.2.2.2⟩
    · intro g _; rfl
    · intro p _; rfl
    · intro g _
      rw [Fintype.prod_sum_type, Fintype.prod_sigma]
      rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false ht)]
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => ht ((tcG_proper_iff m e t g).mp h).1)]

/-! ### The constant count -/

/-- The number of injective triples from `range k`. -/
theorem card_inj_three (k : ℕ) :
    ((Fintype.piFinset fun _ : Fin 3 => range k).filter Function.Injective).card
      = k.descFactorial 3 := by
  have hE := Fintype.card_embedding_eq (α := Fin 3) (β := Fin k)
  simp only [Fintype.card_fin] at hE
  rw [← hE, ← card_univ]
  refine Finset.card_bij (fun t ht => ⟨fun a => ⟨t a, by
      have := (mem_filter.mp ht).1
      rw [Fintype.mem_piFinset] at this
      exact mem_range.mp (this a)⟩, fun a b h => (mem_filter.mp ht).2 (by
        simpa using congrArg Fin.val h)⟩) (fun _ _ => mem_univ _) ?_ ?_
  · intro t ht t' ht' h
    funext a
    exact congrArg (fun φ : Fin 3 ↪ Fin k => (φ a).val) h
  · intro φ _
    refine ⟨fun a => (φ a).val, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun a => by simp,
      fun a b h => φ.injective (Fin.ext h)⟩, ?_⟩
    ext a
    rfl

theorem colConst_tcG (m : ι → ℕ) (e : ι → Equiv.Perm (Fin 3)) {k : ℕ} (hk : 3 ≤ k) :
    ((tcG m e).colConst k : ℝ) =
      (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ∏ i, pA (k - 1) (m i) := by
  rw [SimpleGraph.colConst, ← wZ_one, wZ_tcG]
  simp only [SimpleGraph.constList, Finset.prod_const_one, one_mul]
  have h : ∀ t ∈ Fintype.piFinset (fun _ : Fin 3 => range k),
      (if Function.Injective t then
        ∏ i, coneW m e (SimpleGraph.constList (TcV ι m) k) (fun _ _ => 1) i t else 0)
        = if Function.Injective t then ∏ i, pA (k - 1) (m i) else 0 := by
    intro t ht
    by_cases hinj : Function.Injective t
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hinj), ite_eq_left_of_eq_true _ _ (eq_true hinj)]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fintype.mem_piFinset] at ht
      have hne : ∀ a b : Fin 3, a ≠ b → t (e i a) ≠ t (e i b) := fun a b hab h =>
        hab ((e i).injective (hinj h))
      have e1 : cL m (SimpleGraph.constList (TcV ι m) k) i (t (e i 0))
          = fun _ => (range k).erase (t (e i 0)) := rfl
      unfold coneW
      rw [e1, pathW_const_of (K := (range k).erase (t (e i 0))) (n := k - 1)
        (by rw [card_erase_of_mem (ht _), card_range]) (by omega) (m i)
        (mem_erase.mpr ⟨hne 1 0 (by decide), ht _⟩) (mem_erase.mpr ⟨hne 2 0 (by decide), ht _⟩),
        ite_eq_right_of_eq_false _ _ (eq_false (hne 1 2 (by decide)))]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hinj),
        ite_eq_right_of_eq_false _ _ (eq_false hinj)]
  rw [Finset.sum_congr rfl h, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    card_inj_three]
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  ring

/-! ### Theorem A -/

/-- AM–GM over a finite set. -/
theorem card_mul_exp_le_sum {α : Type} (T : Finset α) (Φ : α → ℝ) (hΦ : ∀ t ∈ T, 0 < Φ t)
    (M : ℝ) (h : (T.card : ℝ) * M ≤ ∑ t ∈ T, Real.log (Φ t)) :
    (T.card : ℝ) * Real.exp M ≤ ∑ t ∈ T, Φ t := by
  have hpt : ∀ t ∈ T, Real.exp M * (1 + Real.log (Φ t) - M) ≤ Φ t := by
    intro t ht
    have hq : 0 < Φ t / Real.exp M := div_pos (hΦ t ht) (Real.exp_pos M)
    have h1 := Real.log_le_sub_one_of_pos hq
    rw [Real.log_div (hΦ t ht).ne' (Real.exp_pos M).ne', Real.log_exp] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos M).le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ (Real.exp_pos M).ne'] at h2
    linarith
  refine le_trans ?_ (Finset.sum_le_sum hpt)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
  have := mul_le_mul_of_nonneg_left (sub_nonneg.mpr h) (Real.exp_pos M).le
  nlinarith [this]

/-- The profile with the hub colour removed is positive. -/
theorem pathW_erase_pos {k : ℕ} (hk : 4 ≤ k) (n : ℕ) (L : Fin (n + 1) → Finset ℕ)
    (hL : ∀ j, (L j).card = k) (ω : Fin (n + 1) → ℕ → ℝ) (hω : ∀ j, ∀ e ∈ L j, 0 < ω j e)
    (b c d : ℕ) : 0 < pathW n (fun j => (L j).erase b) ω c d := by
  have hM : ∀ j, ∃ M ⊆ (L j).erase b, M.card = k - 1 := fun j =>
    Finset.exists_subset_card_eq (by
      have := Finset.pred_card_le_card_erase (s := L j) (a := b); rw [hL] at this; omega)
  choose M hMs hMc using hM
  refine lt_of_lt_of_le (pathW_pos (by omega) n M ω hMc
    (fun j e he => hω j e (mem_of_mem_erase (hMs j he))) c d) ?_
  exact pathW_mono n hMs (fun j e he => (hω j e (mem_of_mem_erase he)).le) c d

/-- **Theorem A.** A triangle with any family of paths coned over it is weighted `k`-ECC for every
`k ≥ 4`. -/
theorem wecc_tcG (m : ι → ℕ) (e : ι → Equiv.Perm (Fin 3)) {k : ℕ} (hk : 4 ≤ k) :
    WECC (tcG m e) k := by
  intro L hL ω hω
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨T, hT⟩ := exists_triLaw (fun a => L (.inl a)) (fun a => hL _)
  set Φ : (Fin 3 → ℕ) → ℝ := fun t => (∏ a, ω (.inl a) (t a)) * ∏ i, coneW m e L ω i t with hΦ
  have hdist : ∀ i, e i 0 ≠ e i 1 ∧ e i 0 ≠ e i 2 ∧ e i 1 ≠ e i 2 := fun i =>
    ⟨fun h => absurd ((e i).injective h) (by decide), fun h => absurd ((e i).injective h)
      (by decide), fun h => absurd ((e i).injective h) (by decide)⟩
  have hWpos : ∀ i t, 0 < coneW m e L ω i t := fun i t =>
    pathW_erase_pos hk (m i) (fun j => L (.inr ⟨i, j⟩)) (fun j => hL _) (cω m ω i)
      (fun j => hω _) _ _ _
  have hΦpos : ∀ t ∈ T, 0 < Φ t := fun t ht =>
    mul_pos (Finset.prod_pos fun a _ => hω _ _ (hT.mem t ht a))
      (Finset.prod_pos fun i _ => hWpos i t)
  -- the restriction to `T`
  have hZ : ∑ t ∈ T, Φ t ≤ wZ (tcG m e) L ω := by
    rw [wZ_tcG, ← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr (hT.mem t ht), hT.inj t ht⟩) fun t ht _ => ?_
    have := (mem_filter.mp ht).1
    rw [Fintype.mem_piFinset] at this
    exact mul_nonneg (Finset.prod_nonneg fun a _ => (hω _ _ (this a)).le)
      (Finset.prod_nonneg fun i _ => (hWpos i t).le)
  -- the logarithmic bound
  set N : ℝ := (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) with hN
  set M : ℝ := ∑ a, Real.log (gmean (L (.inl a)) (ω (.inl a))) + ∑ i, (Real.log (pA (k - 1) (m i))
    + ∑ j, Real.log (gmean (L (.inr ⟨i, j⟩)) (ω (.inr ⟨i, j⟩)))) with hM
  have hcard : (T.card : ℝ) = N := hT.card (by omega) fun a => hL _
  have hlog : (T.card : ℝ) * M ≤ ∑ t ∈ T, Real.log (Φ t) := by
    have hsplit : ∀ t ∈ T, Real.log (Φ t) = ∑ a, Real.log (ω (.inl a) (t a))
        + ∑ i, Real.log (coneW m e L ω i t) := by
      intro t ht
      rw [hΦ, Real.log_mul (Finset.prod_pos fun a _ => hω _ _ (hT.mem t ht a)).ne'
        (Finset.prod_pos fun i _ => hWpos i t).ne',
        Real.log_prod (fun a _ => (hω _ _ (hT.mem t ht a)).ne'),
        Real.log_prod (fun i _ => (hWpos i t).ne')]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_comm,
      Finset.sum_comm (s := T), hcard, hM, mul_add, Finset.mul_sum, Finset.mul_sum]
    refine add_le_add (le_of_eq (Finset.sum_congr rfl fun a _ => ?_))
      (Finset.sum_le_sum fun i _ => ?_)
    · rw [hT.sum_coord (by omega) a (fun c => Real.log (ω (.inl a) c)),
        log_gmean_sum (hL _) (by omega), hN]
      ring
    · obtain ⟨h1, h2, h3⟩ := hdist i
      exact cone_sum hk (fun a => hL _) hT h1 h2 h3 (m i) (fun j => L (.inr ⟨i, j⟩))
        (fun j => hL _) (cω m ω i) (fun j => hω _)
  have key := card_mul_exp_le_sum T Φ hΦpos M hlog
  -- the constant side
  rw [colConst_tcG m e (by omega), Fintype.prod_sum_type, Fintype.prod_sigma]
  refine le_trans (le_of_eq ?_) (key.trans hZ)
  rw [hcard, hM, Real.exp_add, Real.exp_sum, Real.exp_sum]
  simp only [Real.exp_add, Real.exp_sum, Real.exp_log (gmean_pos _ _),
    Real.exp_log (pA_pos (show 3 ≤ k - 1 by omega) _), Finset.prod_mul_distrib]
  ring

end Outerplanar.Wecc
