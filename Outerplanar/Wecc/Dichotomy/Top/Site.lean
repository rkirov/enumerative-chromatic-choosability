/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Top.Norm

/-!
# Averaging out one vertex

`Site.elim`: let `u` be averaged with a density `s ≤ 2` against a product of factors `1 + φ f`, each
with a scope containing `u`. The result is `exp (∑ T, Δ T)` with new functions `Δ T` on scopes
without `u`. They satisfy the same mixed bounds with one additional factor `θ`, up to a constant
depending on the number of factors which are not small, and the weight of the new scopes containing
a pair `i`, `j` is at most a constant times

  `(weight of the factors containing i and j) + (weight containing i) * (weight containing j)`.

The factors listed in `Re` are the edges at `u`; they have weight one, and each comes with its own
second vertex in `N`. The others are small.

## Provenance

The estimate is (7) of `Outerplanar/Wecc/TopologicalDichotomy.md` (Codex) for a batch of one vertex,
with a proof by the submultiplicative weights of `Expn` in place of a cluster expansion. Argument
and formalization by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k] {ι : Type} [Fintype ι]
  [DecidableEq ι] {N Q : Finset V} {θ Λ : ℝ} {u : V} {φ : ι → (V → Fin k) → ℝ}
  {sc : ι → Finset V} {w v : ι → ℝ} {Re : Finset ι} {nb : ι → V} {s : Fin k → ℝ}

/-- The data of one averaging step. The weights `w` bound the factors, the weights `v` are used for
counting. -/
structure Site (θ Λ : ℝ) (N Q : Finset V) (u : V) (φ : ι → (V → Fin k) → ℝ) (sc : ι → Finset V)
    (w v : ι → ℝ) (Re : Finset ι) (nb : ι → V) (s : Fin k → ℝ) : Prop where
  par : Par θ Λ N
  mem : ∀ f, u ∈ sc f
  sub : ∀ f, (sc f).erase u ⊆ Q
  triv : ∀ f, sc f = {u} → ∀ x, φ f x = 0
  dep : ∀ f, Dep (sc f) (φ f)
  bd : ∀ f, Bd θ (sc f) (φ f) (w f)
  w_nonneg : ∀ f, 0 ≤ w f
  v_nonneg : ∀ f, 0 ≤ v f
  w_le : ∀ f, w f ≤ v f * if f ∈ Re then Λ else 1
  nb_inj : ∀ f ∈ Re, ∀ g ∈ Re, nb f = nb g → f = g
  nb_mem : ∀ f ∈ Re, nb f ∈ sc f ∧ nb f ∈ N ∧ nb f ≠ u
  total : ∑ f, v f ≤ 1 / 16
  s_nonneg : ∀ i, 0 ≤ s i
  s_le : ∀ i, s i ≤ 2
  s_avg : 𝔼 i, s i = 1

/-- The remaining vertices of a set of factors. -/
def pins (sc : ι → Finset V) (u : V) (F : Finset ι) : Finset V := (F.biUnion sc).erase u

/-- The average of a product of factors. -/
noncomputable def amp (φ : ι → (V → Fin k) → ℝ) (u : V) (s : Fin k → ℝ) (F : Finset ι)
    (x : V → Fin k) : ℝ := 𝔼 i, s i * ∏ f ∈ F, φ f (Function.update x u i)

/-- The first-order expansion of the average. -/
noncomputable def fam (φ : ι → (V → Fin k) → ℝ) (sc : ι → Finset V) (u : V) (s : Fin k → ℝ)
    (T : Finset V) (x : V → Fin k) : ℝ :=
  ∑ F : Finset ι with F.Nonempty ∧ pins sc u F = T, amp φ u s F x

/-- Its weights. -/
noncomputable def famW (v : ι → ℝ) (sc : ι → Finset V) (u : V) (T : Finset V) : ℝ :=
  ∑ F : Finset ι with F.Nonempty ∧ pins sc u F = T, 2 * ∏ f ∈ F, v f

namespace Site

variable (H : Site θ Λ N Q u φ sc w v Re nb s)
include H

theorem prod_bd {F : Finset ι} (hF : F.Nonempty) : Dep (F.biUnion sc) (fun x => ∏ f ∈ F, φ f x) ∧
    Bd θ (F.biUnion sc) (fun x => ∏ f ∈ F, φ f x) (∏ f ∈ F, w f) := by
  induction hF using Finset.Nonempty.cons_induction with
  | singleton a => simpa using ⟨H.dep a, H.bd a⟩
  | cons a F ha hF ih =>
    obtain ⟨b, hb⟩ := hF
    rw [cons_eq_insert, biUnion_insert]
    simp only [prod_insert ha]
    exact ⟨((H.dep a).mono subset_union_left).mul (ih.1.mono subset_union_right),
      Bd.mul_meet H.par.pos.le (H.dep a) ih.1 (H.bd a) ih.2
        ⟨u, mem_inter.mpr ⟨H.mem a, mem_biUnion.mpr ⟨b, hb, H.mem b⟩⟩⟩⟩

theorem prod_w_le (F : Finset ι) :
    ∏ f ∈ F, w f ≤ (∏ f ∈ F, v f) * Λ ^ (pins sc u F ∩ N).card := by
  have h1 : ∏ f ∈ F, w f ≤ ∏ f ∈ F, (v f * if f ∈ Re then Λ else 1) :=
    prod_le_prod₀ (fun f _ => H.w_nonneg f) fun f _ => H.w_le f
  refine h1.trans ?_
  rw [prod_mul_distrib, prod_ite, prod_const, prod_const_one, mul_one]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ H.par.one_le ?_)
    (prod_nonneg fun f _ => H.v_nonneg f)
  refine card_le_card_of_injOn nb (fun f hf => ?_) fun f hf g hg => ?_
  · obtain ⟨hfF, hfR⟩ := mem_filter.mp hf
    obtain ⟨h1, h2, h3⟩ := H.nb_mem f hfR
    exact mem_inter.mpr ⟨mem_erase.mpr ⟨h3, mem_biUnion.mpr ⟨f, hfF, h1⟩⟩, h2⟩
  · exact H.nb_inj f (mem_filter.mp hf).2 g (mem_filter.mp hg).2

omit H in
theorem amp_eq (F : Finset ι) (x : V → Fin k) :
    amp φ u s F x = condE (univ.erase u) (fun y => s (y u) * ∏ f ∈ F, φ f y) x := by
  rw [condE_erase]; simp only [Function.update_self]; rfl

theorem amp_dep (F : Finset ι) (hF : F.Nonempty) : Dep (pins sc u F) (amp φ u s F) := by
  intro x y hxy
  refine expect_congr rfl fun i _ => congrArg (s i * ·) ((H.prod_bd hF).1 _ _ fun z hz => ?_)
  by_cases h : z = u
  · subst h; simp
  · simp only [Function.update_of_ne h]
    exact hxy z (mem_erase.mpr ⟨h, hz⟩)

theorem amp_bd (F : Finset ι) (hF : F.Nonempty) :
    Bd θ (pins sc u F) (amp φ u s F) (2 * (∏ f ∈ F, v f) * cst θ Λ N (pins sc u F)) := by
  intro B hB x
  have hθ := H.par.pos.le
  obtain ⟨p, hp, hpB⟩ := exists_of_ssubset hB
  have huB : u ∉ B := fun h => (mem_erase.mp (hB.1 h)).1 rfl
  obtain ⟨b, hb⟩ := id hF
  have hs : insert u B ⊂ F.biUnion sc := by
    refine ⟨insert_subset (mem_biUnion.mpr ⟨b, hb, H.mem b⟩) fun z hz => mem_of_mem_erase (hB.1 hz),
      fun h => ?_⟩
    rcases mem_insert.mp (h (mem_of_mem_erase hp)) with h | h
    · exact (mem_erase.mp hp).1 h
    · exact hpB h
  have h1 : ∀ y, |amp φ u s F y|
      ≤ condE (univ.erase u) (fun y => 2 * |∏ f ∈ F, φ f y|) y := by
    intro y
    rw [amp_eq]
    refine (abs_condE_le _ _ _).trans (condE_mono (fun z => ?_) y)
    rw [abs_mul, abs_of_nonneg (H.s_nonneg _)]
    exact mul_le_mul_of_nonneg_right (H.s_le _) (abs_nonneg _)
  refine (condE_mono h1 x).trans ?_
  have e : Bᶜ ∩ univ.erase u = (insert u B)ᶜ := by
    ext z; simp only [mem_inter, mem_compl, mem_erase, mem_univ, and_true, mem_insert, not_or]; tauto
  rw [condE_condE, e, condE_const_mul]
  have h2 := (H.prod_bd hF).2 _ hs x
  rw [card_insert_of_notMem huB] at h2
  have h3 := mul_le_mul_of_nonneg_right (H.prod_w_le F) (pow_nonneg hθ (B.card + 1))
  calc 2 * condE (insert u B)ᶜ (fun y => |∏ f ∈ F, φ f y|) x
      ≤ 2 * ((∏ f ∈ F, v f) * Λ ^ (pins sc u F ∩ N).card * θ ^ (B.card + 1)) := by linarith
    _ = _ := by rw [cst, pow_succ]; ring

theorem expn : Expn θ Λ N Q (fam φ sc u s) (famW v sc u) where
  nonneg T := sum_nonneg fun F _ => mul_nonneg zero_le_two (prod_nonneg fun f _ => H.v_nonneg f)
  dep T := Dep.sum fun F hF => by
    obtain ⟨h1, h2⟩ := (mem_filter.mp hF).2
    exact h2 ▸ H.amp_dep F h1
  empty x := sum_eq_zero fun F hF => by
    obtain ⟨⟨f, hf⟩, h2⟩ := (mem_filter.mp hF).2
    have h3 : sc f = {u} := by
      refine Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.mpr (H.mem f))
      by_contra hzu
      have : z ∈ pins sc u F := mem_erase.mpr ⟨fun e => hzu (mem_singleton.mpr e),
        mem_biUnion.mpr ⟨f, hf, hz⟩⟩
      rw [h2] at this
      exact notMem_empty _ this
    refine (expect_congr rfl fun i _ => ?_).trans (expect_const_zero _)
    rw [prod_eq_zero hf (H.triv f h3 _), mul_zero]
  supp T hT x := sum_eq_zero fun F hF => by
    refine absurd (fun z hz => ?_) hT
    rw [← (mem_filter.mp hF).2.2] at hz
    obtain ⟨h1, h2⟩ := mem_erase.mp hz
    obtain ⟨f, -, h3⟩ := mem_biUnion.mp h2
    exact H.sub f (mem_erase.mpr ⟨h1, h3⟩)
  bd T := by
    unfold fam famW
    rw [sum_mul]
    refine Bd.sum fun F hF => ?_
    obtain ⟨h1, h2⟩ := (mem_filter.mp hF).2
    exact h2 ▸ H.amp_bd F h1

omit H in
theorem sum_fiber (g : Finset ι → ℝ) (g' : Finset V → ℝ) :
    ∑ T, (∑ F : Finset ι with F.Nonempty ∧ pins sc u F = T, g F) * g' T
      = ∑ F : Finset ι with F.Nonempty, g F * g' (pins sc u F) := by
  rw [← sum_fiberwise (univ.filter fun F : Finset ι => F.Nonempty) (pins sc u)]
  refine sum_congr rfl fun T _ => ?_
  rw [sum_mul, filter_filter]
  exact sum_congr rfl fun F hF => by rw [(mem_filter.mp hF).2.2]

theorem value (x : V → Fin k) :
    𝔼 i, s i * ∏ f, (1 + φ f (Function.update x u i)) = 1 + ∑ T, fam φ sc u s T x := by
  have h1 : ∑ T, fam φ sc u s T x = ∑ F : Finset ι with F.Nonempty, amp φ u s F x := by
    simpa only [mul_one, fam] using sum_fiber (sc := sc) (u := u) (fun F => amp φ u s F x) fun _ => 1
  have h2 : amp φ u s ∅ x = 1 := by simp [amp, H.s_avg]
  have h3 : ∑ F : Finset ι, amp φ u s F x
      = 1 + ∑ F : Finset ι with F.Nonempty, amp φ u s F x := by
    rw [← sum_filter_add_sum_filter_not univ (fun F : Finset ι => F.Nonempty), add_comm]
    congr 1
    rw [← h2]
    simp only [not_nonempty_iff_eq_empty, filter_eq', mem_univ, ite_true, sum_singleton]
  rw [h1, ← h3]
  simp only [amp, prod_one_add, mul_sum, powerset_univ]
  exact expect_sum_comm _ _ _

theorem prod_one_add_le : ∑ F : Finset ι, ∏ f ∈ F, v f ≤ 1 + 2 * ∑ f, v f := by
  have h0 : 0 ≤ ∑ f, v f := sum_nonneg fun f _ => H.v_nonneg f
  have h1 : ∑ F : Finset ι, ∏ f ∈ F, v f = ∏ f, (1 + v f) := by rw [prod_one_add, powerset_univ]
  have h2 : ∏ f, (1 + v f) ≤ Real.exp (∑ f, v f) := by
    rw [Real.exp_sum]
    exact prod_le_prod₀ (fun f _ => by linarith [H.v_nonneg f]) fun f _ => by
      rw [add_comm]; exact Real.add_one_le_exp _
  have h3 := Real.abs_exp_sub_one_le (x := ∑ f, v f) (by
    rw [abs_of_nonneg h0]; linarith [H.total])
  rw [abs_of_nonneg h0] at h3
  linarith [(abs_le.mp h3).2]

theorem wt₀_famW : wt₀ (famW v sc u) ≤ 1 / 4 := by
  have h1 : wt₀ (famW v sc u) = ∑ F : Finset ι with F.Nonempty, 2 * ∏ f ∈ F, v f := by
    simpa only [mul_one, wt₀, famW] using
      sum_fiber (sc := sc) (u := u) (fun F => 2 * ∏ f ∈ F, v f) fun _ => 1
  have h3 : ∑ F : Finset ι, ∏ f ∈ F, v f
      = 1 + ∑ F : Finset ι with F.Nonempty, ∏ f ∈ F, v f := by
    rw [← sum_filter_add_sum_filter_not univ (fun F : Finset ι => F.Nonempty), add_comm]
    congr 1
    simp only [not_nonempty_iff_eq_empty, filter_eq', mem_univ, ite_true, sum_singleton,
      prod_empty]
  rw [h1, ← mul_sum]
  linarith [H.prod_one_add_le, H.total]

/-- The weight of the products containing two given factors. -/
theorem sum_two_le (f g : ι) :
    ∑ F : Finset ι, (∏ e ∈ F, v e) * ((if f ∈ F then 1 else 0) * if g ∈ F then 1 else 0)
      ≤ 2 * ((if f = g then v f else 0) + v f * v g) := by
  have hv := H.v_nonneg
  have h1 : ∀ F : Finset ι, ((if f ∈ F then (1 : ℝ) else 0) * if g ∈ F then 1 else 0)
      ≤ ∏ e ∈ univ \ F, if e = f ∨ e = g then (0 : ℝ) else 1 := by
    intro F
    by_cases h : f ∈ F ∧ g ∈ F
    · rw [ite_eq_left h.1, ite_eq_left h.2, mul_one, prod_eq_one]
      intro e he
      rw [ite_eq_right]
      rintro (rfl | rfl)
      · exact (mem_sdiff.mp he).2 h.1
      · exact (mem_sdiff.mp he).2 h.2
    · have : ((if f ∈ F then (1 : ℝ) else 0) * if g ∈ F then 1 else 0) = 0 := by
        by_cases hf : f ∈ F <;> by_cases hg : g ∈ F <;> simp_all
      rw [this]
      exact prod_nonneg fun e _ => by split_ifs <;> norm_num
  have h2 : ∑ F : Finset ι, (∏ e ∈ F, v e) * (∏ e ∈ univ \ F, if e = f ∨ e = g then (0 : ℝ) else 1)
      = ∏ e, (v e + if e = f ∨ e = g then (0 : ℝ) else 1) := by
    rw [prod_add, powerset_univ]
  have h3 : ∏ e, (v e + if e = f ∨ e = g then (0 : ℝ) else 1)
      ≤ (∏ e ∈ ({f, g} : Finset ι), v e) * Real.exp (∑ e, v e) := by
    have : ({f, g} : Finset ι) = univ.filter fun e => e = f ∨ e = g := by ext e; simp
    rw [this, Real.exp_sum]
    calc ∏ e, (v e + if e = f ∨ e = g then (0 : ℝ) else 1)
        ≤ ∏ e, (if e = f ∨ e = g then v e else Real.exp (v e)) := by
          refine prod_le_prod₀ (fun e _ => add_nonneg (hv e) (by split_ifs <;> norm_num))
            fun e _ => ?_
          split_ifs
          · rw [add_zero]
          · exact Real.add_one_le_exp _
      _ = (∏ e with e = f ∨ e = g, v e) * ∏ e with ¬ (e = f ∨ e = g), Real.exp (v e) :=
          prod_ite _ _
      _ ≤ (∏ e with e = f ∨ e = g, v e) * ∏ e, Real.exp (v e) := by
          refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun e _ => hv e)
          exact prod_le_prod_of_subset_of_one_le₀ (filter_subset _ _)
            (fun e _ => (Real.exp_pos _).le) fun e _ _ => Real.one_le_exp (hv e)
  have h4 : Real.exp (∑ e, v e) ≤ 2 := by
    have h0 : 0 ≤ ∑ f, v f := sum_nonneg fun f _ => hv f
    have h3 := Real.abs_exp_sub_one_le (x := ∑ f, v f) (by
      rw [abs_of_nonneg h0]; linarith [H.total])
    rw [abs_of_nonneg h0] at h3
    linarith [(abs_le.mp h3).2, H.total]
  have h5 : ∏ e ∈ ({f, g} : Finset ι), v e ≤ (if f = g then v f else 0) + v f * v g := by
    by_cases h : f = g
    · subst h
      simp only [pair_eq_singleton, prod_singleton, ite_true]
      nlinarith [hv f]
    · rw [prod_pair h, ite_eq_right h, zero_add]
  calc _ ≤ ∑ F : Finset ι, (∏ e ∈ F, v e)
        * (∏ e ∈ univ \ F, if e = f ∨ e = g then (0 : ℝ) else 1) :=
        sum_le_sum fun F _ => mul_le_mul_of_nonneg_left (h1 F) (prod_nonneg fun e _ => hv e)
    _ ≤ (∏ e ∈ ({f, g} : Finset ι), v e) * Real.exp (∑ e, v e) := h2 ▸ h3
    _ ≤ (∏ e ∈ ({f, g} : Finset ι), v e) * 2 :=
        mul_le_mul_of_nonneg_left h4 (prod_nonneg fun e _ => hv e)
    _ ≤ _ := by linarith

omit H in
theorem memb_pins_le (F : Finset ι) (i : V) :
    memb i (pins sc u F) ≤ ∑ f, (if f ∈ F then 1 else 0) * memb i (sc f) := by
  have h0 : ∀ f ∈ univ, 0 ≤ (if f ∈ F then (1 : ℝ) else 0) * memb i (sc f) := fun f _ =>
    mul_nonneg (by split_ifs <;> norm_num) (memb_nonneg _ _)
  by_cases h : i ∈ pins sc u F
  · obtain ⟨f, hf, hi⟩ := mem_biUnion.mp (mem_of_mem_erase h)
    refine le_trans ?_ (single_le_sum h0 (mem_univ f))
    simp [memb, h, hf, hi]
  · rw [memb, ite_eq_right h]
    exact sum_nonneg h0

theorem wt₂_famW (i j : V) : wt₂ (famW v sc u) i j
    ≤ 4 * (∑ f, v f * (memb i (sc f) * memb j (sc f))
      + (∑ f, v f * memb i (sc f)) * ∑ f, v f * memb j (sc f)) := by
  have hP : ∀ F : Finset ι, 0 ≤ ∏ f ∈ F, v f := fun F => prod_nonneg fun f _ => H.v_nonneg f
  have h1 : wt₂ (famW v sc u) i j = ∑ F : Finset ι with F.Nonempty,
      2 * (∏ f ∈ F, v f) * (memb i (pins sc u F) * memb j (pins sc u F)) :=
    sum_fiber (sc := sc) (u := u) (fun F => 2 * ∏ f ∈ F, v f) fun T => memb i T * memb j T
  rw [h1]
  calc ∑ F : Finset ι with F.Nonempty,
        2 * (∏ f ∈ F, v f) * (memb i (pins sc u F) * memb j (pins sc u F))
      ≤ ∑ F : Finset ι, 2 * (∏ f ∈ F, v f) * (memb i (pins sc u F) * memb j (pins sc u F)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun F _ _ =>
          mul_nonneg (mul_nonneg zero_le_two (hP F)) (mul_nonneg (memb_nonneg _ _) (memb_nonneg _ _))
    _ ≤ ∑ F : Finset ι, 2 * (∏ f ∈ F, v f) *
          ((∑ f, (if f ∈ F then 1 else 0) * memb i (sc f))
            * ∑ g, (if g ∈ F then 1 else 0) * memb j (sc g)) := by
        refine sum_le_sum fun F _ => mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two (hP F))
        exact mul_le_mul (memb_pins_le F i) (memb_pins_le F j) (memb_nonneg _ _)
          ((memb_nonneg _ _).trans (memb_pins_le (u := u) F i))
    _ = ∑ f, ∑ g, 2 * (memb i (sc f) * memb j (sc g)) * ∑ F : Finset ι, (∏ e ∈ F, v e)
          * ((if f ∈ F then 1 else 0) * if g ∈ F then 1 else 0) := by
        have e : ∀ F : Finset ι, 2 * (∏ f ∈ F, v f) *
            ((∑ f, (if f ∈ F then 1 else 0) * memb i (sc f))
              * ∑ g, (if g ∈ F then 1 else 0) * memb j (sc g))
            = ∑ f, ∑ g, 2 * (memb i (sc f) * memb j (sc g)) * ((∏ e ∈ F, v e)
              * ((if f ∈ F then 1 else 0) * if g ∈ F then 1 else 0)) := fun F => by
          rw [sum_mul_sum, mul_sum]
          refine sum_congr rfl fun f _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun g _ => by ring
        simp only [e]
        rw [sum_comm]
        refine sum_congr rfl fun f _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun g _ => (mul_sum _ _ _).symm
    _ ≤ ∑ f, ∑ g, 2 * (memb i (sc f) * memb j (sc g))
          * (2 * ((if f = g then v f else 0) + v f * v g)) :=
        sum_le_sum fun f _ => sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (H.sum_two_le f g)
          (mul_nonneg zero_le_two (mul_nonneg (memb_nonneg _ _) (memb_nonneg _ _)))
    _ = _ := by
        rw [sum_mul_sum, ← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun f _ => ?_
        have : v f * (memb i (sc f) * memb j (sc f))
            = ∑ g, if f = g then v f * (memb i (sc f) * memb j (sc g)) else 0 := by simp
        rw [this, ← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun g _ => ?_
        split_ifs <;> ring

omit H in
theorem memb_mul_self (i : V) (T : Finset V) : memb i T * memb i T = memb i T := by
  unfold memb; split_ifs <;> norm_num

theorem wt₁_famW (i : V) : wt₁ (famW v sc u) i ≤ 8 * ∑ f, v f * memb i (sc f) := by
  have h := H.wt₂_famW i i
  simp only [wt₂, memb_mul_self] at h
  have h0 : 0 ≤ ∑ f, v f * memb i (sc f) :=
    sum_nonneg fun f _ => mul_nonneg (H.v_nonneg f) (memb_nonneg _ _)
  have h1 : ∑ f, v f * memb i (sc f) ≤ 1 := by
    refine (sum_le_sum fun f _ => mul_le_of_le_one_right (H.v_nonneg f) ?_).trans
      (H.total.trans (by norm_num))
    unfold memb; split_ifs <;> norm_num
  rw [wt₁]
  nlinarith

/-- **Averaging out one vertex.** -/
theorem elim : ∃ (Δ : Finset V → (V → Fin k) → ℝ) (Ω : Finset V → ℝ), Expn θ Λ N Q Δ Ω ∧
    (∀ x, 𝔼 i, s i * ∏ f, (1 + φ f (Function.update x u i)) = Real.exp (∑ T, Δ T x)) ∧
    (∀ T x, |Δ T x| ≤ 2) ∧ ∀ i j, wt₂ Ω i j ≤ 1032 * (∑ f, v f * (memb i (sc f) * memb j (sc f))
      + (∑ f, v f * memb i (sc f)) * ∑ f, v f * memb j (sc f)) := by
  obtain ⟨Δ, Ω, h1, h2, h2', h3⟩ := H.expn.log H.par H.wt₀_famW
  refine ⟨Δ, Ω, h1, fun x => ?_, fun T x => (h1.abs_le H.par T x).trans (h2' T), fun i j => (h3 i j).trans ?_⟩
  · rw [H.value, (h2 x).2, Real.exp_log (h2 x).1]
  · have a0 : ∀ i, 0 ≤ ∑ f, v f * memb i (sc f) := fun i =>
      sum_nonneg fun f _ => mul_nonneg (H.v_nonneg f) (memb_nonneg _ _)
    have s0 : 0 ≤ ∑ f, v f * (memb i (sc f) * memb j (sc f)) :=
      sum_nonneg fun f _ => mul_nonneg (H.v_nonneg f) (mul_nonneg (memb_nonneg _ _) (memb_nonneg _ _))
    have h4 := mul_le_mul (H.wt₁_famW i) (H.wt₁_famW j) (wt₁_nonneg H.expn.nonneg j)
      (mul_nonneg (by norm_num) (a0 i))
    linarith [H.wt₂_famW i j]

end Site

end Outerplanar.Wecc.Dichotomy
