/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Defs
import Outerplanar.Wecc.Dichotomy.Gibbs
import Outerplanar.Wecc.Dichotomy.Label
import Outerplanar.Wecc.Dichotomy.Switch

/-!
# Weighted `k`-ECC from the edge estimate (conditional)

`wecc_of_edgeEstimate`: if `E` is an orientation of the edges of `G`, `C ≥ 1`, `(336 C)² ≤ k`, and
**if the edge estimate `EdgeEstimate E k C` holds**, then `G` is weighted `k`-ECC. The edge
estimate is a hypothesis. It is not proved here for any class of graphs; `wecc_of_single_edge`
only checks, on a graph with one edge, that the hypotheses are consistent. In particular the
sufficiency half of the minor-closed dichotomy is **not** established by this file.

The harmonic form `wecc_of_edgeEstimate_harm` uses the weaker numerical hypothesis
`C * (69 + 128 * harm k) ≤ k`. In particular `wecc_of_edgeEstimate_log` suffices when
`197 * C * (1 + log k) ≤ k`. See `Outerplanar/Wecc/ConnectedBoundary.md`.

`wecc_of_loss` is the part of the argument common to this bound and the linear one (`Top/Linear.lean`): the
comparison of the partition averages is its hypothesis.

Outline. Label the colours by `exists_labels_harm`. For every edge take the matrix `edgeM` of the
matching of equal colours, with a switch at every index whose colours differ. The Lipschitz bound
`EdgeEstimate.Zf_le_exp` compares the balanced law with the ordinary system, in which zero fields
are balanced by colour symmetry. The loss is smaller than the entropy gain `gain_edgeM`, and
`Balanced.jensen` gives the weighted inequality.

## Provenance

`Outerplanar/Wecc/MinorDichotomy.md`, §5, refereed in
`ai_research_notes/REFEREE_MINOR_DICHOTOMY.md`. The explicit entropy surplus is dropped and the
constant `336` belongs to the formalization. Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `E` contains exactly one ordered pair for every edge of `G`. -/
structure Orients (G : SimpleGraph V) (E : Finset (V × V)) : Prop where
  adj : ∀ a b, G.Adj a b ↔ (a, b) ∈ E ∨ (b, a) ∈ E
  asymm : ∀ a b, (a, b) ∈ E → (b, a) ∉ E

theorem Orients.ne {G : SimpleGraph V} {E : Finset (V × V)} (h : Orients G E) {e : V × V}
    (he : e ∈ E) : e.1 ≠ e.2 :=
  ((h.adj e.1 e.2).mpr (Or.inl he)).ne

theorem exists_orients (G : SimpleGraph V) : ∃ E, Orients G E := by
  classical
  let φ := Fintype.equivFin V
  refine ⟨univ.filter fun e => G.Adj e.1 e.2 ∧ φ e.1 < φ e.2, fun a b => ?_, fun a b h h' => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      rcases lt_or_gt_of_ne (fun h' => h.ne (φ.injective h')) with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h.symm, h'⟩
    · rintro (h | h)
      exacts [h.1, h.1.symm]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h h'
    exact absurd h.2 (not_lt.mpr h'.2.le)

variable {G : SimpleGraph V} [DecidableRel G.Adj] {E : Finset (V × V)} {k : ℕ} [NeZero k]

/-! ### Colourings as configurations of labels -/

/-- The weighted number of colourings as a sum over label configurations. -/
theorem wZ_eq_sum_labels {L : V → Finset ℕ} {lab : V → Fin k → ℕ}
    (hinj : ∀ v, Function.Injective (lab v)) (himg : ∀ v, univ.image (lab v) = L v)
    (ω : V → ℕ → ℝ) {T : (V → Fin k) → Prop} [DecidablePred T]
    (hT : ∀ x, T x ↔ ∀ a b, G.Adj a b → lab a (x a) ≠ lab b (x b)) :
    wZ G L ω = ∑ x : V → Fin k, if T x then ∏ v, ω v (lab v (x v)) else 0 := by
  rw [← Finset.sum_filter, wZ]
  symm
  refine Finset.sum_nbij (fun x v => lab v (x v)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    rw [Finset.mem_filter, hT] at hx
    rw [SimpleGraph.mem_colorings_iff]
    exact ⟨fun v => himg v ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _), hx.2⟩
  · intro x _ y _ h
    funext v
    exact hinj v (congrFun h v)
  · intro f hf
    rw [Finset.mem_coe, SimpleGraph.mem_colorings_iff] at hf
    have : ∀ v, ∃ i, lab v i = f v := fun v => by
      have := hf.1 v
      rw [← himg v, Finset.mem_image] at this
      obtain ⟨i, -, hi⟩ := this
      exact ⟨i, hi⟩
    choose x hx using this
    refine ⟨x, ?_, funext hx⟩
    rw [Finset.mem_coe, Finset.mem_filter, hT]
    refine ⟨Finset.mem_univ _, fun a b hab => ?_⟩
    rw [hx, hx]
    exact hf.2 a b hab

/-! ### The ordinary system -/

/-- The matrix of an ordinary edge. -/
theorem swM_empty (i l : Fin k) :
    swM (∅ : Finset (Fin k)) i l = if i = l then 0 else (k : ℝ) / (k - 1) := by
  rw [swM, swOff]; simp [ind]

/-- The ordinary partition average counts the proper colourings with `k` colours. -/
theorem Zf_ordinary (hO : Orients G E) :
    Zf E (fun _ => swM (∅ : Finset (Fin k))) (0 : V → Fin k → ℝ)
      = ((k : ℝ) / (k - 1)) ^ E.card * ((G.colConst k : ℝ) / Fintype.card (V → Fin k)) := by
  classical
  have hcol : (G.colConst k : ℝ)
      = ∑ x : V → Fin k, if (∀ a b, G.Adj a b → x a ≠ x b) then (1 : ℝ) else 0 := by
    rw [SimpleGraph.colConst, ← wZ_one, wZ_eq_sum_labels (k := k) (lab := fun _ i => (i : ℕ))
      (T := fun x => ∀ a b, G.Adj a b → x a ≠ x b) (fun _ => Fin.val_injective) ?_ _ ?_]
    · simp
    · intro v
      ext c
      simp only [Finset.mem_image, Finset.mem_univ, true_and, SimpleGraph.constList_apply,
        Finset.mem_range]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ i.2, fun h => ⟨⟨c, h⟩, rfl⟩⟩
    · intro x
      simp [Fin.val_inj]
  rw [hcol, Zf, Fintype.expect_eq_sum_div_card, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [gibbs, field, Pi.zero_apply, Finset.sum_const_zero, Real.exp_zero, one_mul, edgeProd,
    swM_empty]
  by_cases h : ∀ a b, G.Adj a b → x a ≠ x b
  · rw [ite_eq_left h, mul_one, Finset.prod_congr rfl fun e he =>
      ite_eq_right (h e.1 e.2 ((hO.adj _ _).mpr (Or.inl he))), Finset.prod_const]
  · rw [ite_eq_right h, mul_zero]
    push Not at h
    obtain ⟨a, b, hab, hx⟩ := h
    rcases (hO.adj a b).mp hab with he | he
    · exact Finset.prod_eq_zero he (ite_eq_left hx)
    · exact Finset.prod_eq_zero he (ite_eq_left hx.symm)

/-- Zero fields are balanced if every matrix is invariant under a simultaneous shift of both colours. -/
theorem balanced_of_shift {E : Finset (V × V)} {P : V × V → Fin k → Fin k → ℝ}
    (hs : ∀ e ∈ E, ∀ c i j, P e (i + c) (j + c) = P e i j) (hpos : 0 < Zf E P (0 : V → Fin k → ℝ)) :
    Balanced E P (0 : V → Fin k → ℝ) := by
  refine ⟨by simp, hpos, fun v u => ?_⟩
  set W := gibbs E P (0 : V → Fin k → ℝ) with hW
  have hshift : ∀ (c : Fin k) (x : V → Fin k), W (fun w => x w + c) = W x := by
    intro c x
    simp only [hW, gibbs, field, Pi.zero_apply, edgeProd]
    congr 1
    exact Finset.prod_congr rfl fun e he => hs e he _ _ _
  have h1 : ∀ c : Fin k, 𝔼 x, W x * u (x v) = 𝔼 x : V → Fin k, W x * u (x v + c) := by
    intro c
    refine (Fintype.expect_equiv (Equiv.piCongrRight fun _ : V => Equiv.addRight c) _ _
      fun x => ?_).symm
    simp only [Equiv.piCongrRight_apply, Pi.map_apply, Equiv.coe_addRight]
    rw [← hshift c x]
    rfl
  calc 𝔼 x, W x * u (x v) = 𝔼 _c : Fin k, 𝔼 x, W x * u (x v) := (Fintype.expect_const _).symm
    _ = 𝔼 c : Fin k, 𝔼 x : V → Fin k, W x * u (x v + c) :=
        Finset.expect_congr rfl fun c _ => h1 c
    _ = 𝔼 x : V → Fin k, 𝔼 c : Fin k, W x * u (x v + c) := Finset.expect_comm _ _ _
    _ = 𝔼 x : V → Fin k, W x * 𝔼 i, u i := by
        refine Finset.expect_congr rfl fun x _ => ?_
        rw [← Finset.mul_expect]
        congr 1
        exact Fintype.expect_equiv (Equiv.addLeft (x v)) _ _ fun _ => rfl
    _ = _ := by rw [← Finset.expect_mul]; rfl

/-- The ordinary system. -/
theorem balanced_ordinary (E : Finset (V × V))
    (hpos : 0 < Zf E (fun _ => swM (∅ : Finset (Fin k))) (0 : V → Fin k → ℝ)) :
    Balanced E (fun _ => swM (∅ : Finset (Fin k))) (0 : V → Fin k → ℝ) :=
  balanced_of_shift (fun _ _ c i j => by simp only [swM_empty, add_left_inj]) hpos

/-! ### The matching of one edge -/

/-- Two labellings of `k`-sets can be matched so that equal colours are matched. -/
theorem exists_matching {l₁ l₂ : Fin k → ℕ} (h₁ : Function.Injective l₁)
    (h₂ : Function.Injective l₂) :
    ∃ ψ : Equiv.Perm (Fin k), ∀ i, l₁ i ∈ univ.image l₂ → l₂ (ψ i) = l₁ i := by
  classical
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (α := Fin k) (t := univ.image l₂)
    (by rw [Finset.card_image_of_injective _ h₂]; simp)
    (s := univ.filter fun i => l₁ i ∈ univ.image l₂) (f := l₁)
    (fun c hc => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
      exact (Finset.mem_filter.mp hi).2)
    (h₁.injOn)
  have hex : ∀ i, ∃ j, l₂ j = g i := fun i => by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (g i).2
    exact ⟨j, hj⟩
  choose ψ hψ using hex
  have hinj : Function.Injective ψ := fun i j h =>
    g.injective (Subtype.ext (by rw [← hψ, h, hψ]))
  refine ⟨Equiv.ofBijective ψ (Finite.injective_iff_bijective.mp hinj), fun i hi => ?_⟩
  rw [Equiv.ofBijective_apply, hψ]
  exact hg i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)

/-- What §5 uses about the matrix of one edge. -/
structure EdgeData (l₁ l₂ : Fin k → ℕ) (δ : ℕ) (M : Fin k → Fin k → ℝ) : Prop where
  adm : Adm k M
  support : ∀ i j, M i j ≠ 0 → l₁ i ≠ l₂ j
  shape : ∃ ψ : Equiv.Perm (Fin k), (∀ i, l₁ i ∈ univ.image l₂ → l₂ (ψ i) = l₁ i) ∧
    M = edgeM ψ (univ.filter fun i => l₁ i ∉ univ.image l₂)
  change : ∑ i, ∑ j, |swM ∅ i j - M i j|
    ≤ 5 / 16 * δ + 4 * (univ.filter fun i => l₁ i ≠ l₂ i).card
  gain : ∀ Ce : Fin k → Fin k → ℝ, (∀ i j, |Ce i j - 1| ≤ 1 / 10) →
    (δ : ℝ) / 16 ≤ ∑ i, ∑ j,
      M i j * (Real.log ((k : ℝ) / (k - 1)) - Real.log (M i j)) * Ce i j

theorem exists_edgeData (hk : 64 ≤ k) {l₁ l₂ : Fin k → ℕ} (h₁ : Function.Injective l₁)
    (h₂ : Function.Injective l₂) :
    ∃ M, EdgeData l₁ l₂ (univ.image l₁ \ univ.image l₂).card M := by
  classical
  obtain ⟨ψ, hψ⟩ := exists_matching h₁ h₂
  set S : Finset (Fin k) := univ.filter fun i => l₁ i ∉ univ.image l₂ with hS
  have hcard : (univ.image l₁ \ univ.image l₂).card = S.card := by
    rw [← Finset.card_image_of_injective S h₁]
    congr 1
    ext c
    simp only [hS, Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨⟨i, rfl⟩, h⟩; exact ⟨i, h, rfl⟩
    · rintro ⟨i, h, rfl⟩; exact ⟨⟨i, rfl⟩, h⟩
  rw [hcard]
  refine ⟨edgeM ψ S, edgeM_adm hk ψ S, fun i j hM heq => hM ?_, ⟨ψ, hψ, rfl⟩, ?_, fun Ce hC =>
    gain_edgeM hk ψ S hC⟩
  · have hmem : l₁ i ∈ univ.image l₂ := heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hj : j = ψ i := h₂ ((hψ i hmem).trans heq).symm
    have hiS : i ∉ S := fun h => (Finset.mem_filter.mp h).2 hmem
    rw [hj, edgeM, Equiv.symm_apply_apply, swM, ite_eq_left rfl]
    simp [ind, hiS]
  · refine (sum_abs_edgeM_sub_le hk ψ S).trans ?_
    have : (univ.filter fun i => ψ i ≠ i).card ≤ (univ.filter fun i => l₁ i ≠ l₂ i).card := by
      refine Finset.card_le_card fun i hi => ?_
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨hi.1, fun h => hi.2 (h₂ ?_)⟩
      rw [hψ i (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)), h]
    have : ((univ.filter fun i => ψ i ≠ i).card : ℝ)
        ≤ (univ.filter fun i => l₁ i ≠ l₂ i).card := by exact_mod_cast this
    linarith

/-! ### The conditional theorem -/

omit [NeZero k] in
/-- The threshold inequality: the loss is at most the gain. -/
theorem threshold {C : ℝ} (hC : 1 ≤ C) (hk : (336 * C) ^ 2 ≤ k) {D d : ℝ} (hD : 0 ≤ D)
    (hd : d ≤ (1 + 4 * √k) * D) :
    C / k * ((5 / 16 * D + 4 * d) / (k : ℝ) ^ 2) ≤ D / 16 / (k : ℝ) ^ 2 := by
  have hk0 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
  have hs : 336 * C ≤ √k := Real.le_sqrt_of_sq_le hk
  have hs2 : √(k : ℝ) * √k = k := Real.mul_self_sqrt hk0.le
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_mul_eq_mul_div, div_le_iff₀ hk0]
  have h1 : 5 / 16 * D + 4 * d ≤ (5 + 16 * √k) * D := by nlinarith
  have h2 : C * (5 + 16 * √k) ≤ k / 16 := by nlinarith
  calc C * (5 / 16 * D + 4 * d) ≤ C * ((5 + 16 * √k) * D) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = (C * (5 + 16 * √k)) * D := by ring
    _ ≤ k / 16 * D := mul_le_mul_of_nonneg_right h2 hD
    _ = _ := by ring

omit [NeZero k] in
theorem harm_le_log (m : ℕ) : harm m ≤ 1 + Real.log m := by
  induction m with
  | zero => simp [harm]
  | succ m ih =>
    rw [harm_succ]
    by_cases hm : m = 0
    · simp [hm, harm]
    have hp : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < ((m : ℝ) + 1) / m by positivity)
    rw [Real.log_div (by positivity) hp.ne', inv_div] at h
    have he : 1 - (m : ℝ) / (m + 1) = 1 / ((m : ℝ) + 1) := by field_simp; ring
    push_cast
    linarith

omit [NeZero k] in
theorem threshold_harm {C : ℝ} (hC : 1 ≤ C) (hk : C * (69 + 128 * harm k) ≤ k)
    {D d : ℝ} (hD : 0 ≤ D) (hd : d ≤ (1 + 2 * harm k) * D) :
    C / k * ((5 / 16 * D + 4 * d) / (k : ℝ) ^ 2) ≤ D / 16 / (k : ℝ) ^ 2 := by
  have h0 : 0 ≤ C := by linarith
  have hk0 : (0 : ℝ) < k := by nlinarith [harm_nonneg k]
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_mul_eq_mul_div, div_le_iff₀ hk0]
  linarith [mul_le_mul_of_nonneg_left hd h0, mul_le_mul_of_nonneg_right hk hD]

/-- **Weighted `k`-ECC from a comparison with the ordinary system.** The labels may be chosen freely, and the
least partition average may be smaller than the ordinary one by the factor given in `hloss`. -/
theorem wecc_of_loss (hO : Orients G E) {C : ℝ} (hk64 : 64 ≤ k) (hCk : C / k ≤ 1 / 10)
    (hE : EdgeEstimate E k C)
    (hloss : ∀ L : V → Finset ℕ, (∀ v, (L v).card = k) → ∃ lab : V → Fin k → ℕ,
      (∀ v, Function.Injective (lab v)) ∧ (∀ v, univ.image (lab v) = L v) ∧
      ∀ P : V × V → Fin k → Fin k → ℝ,
        (∀ e, EdgeData (lab e.1) (lab e.2) (L e.1 \ L e.2).card (P e)) → ∀ a, Balanced E P a →
        Balanced E (fun _ => swM (∅ : Finset (Fin k))) (0 : V → Fin k → ℝ) →
        Zf E (fun _ => swM (∅ : Finset (Fin k))) (0 : V → Fin k → ℝ)
          ≤ Zf E P a * Real.exp ((∑ e ∈ E, ((L e.1 \ L e.2).card : ℝ)) / 16 / (k : ℝ) ^ 2)) :
    WECC G k := by
  classical
  intro L hL ω hω
  have hk0 : (0 : ℝ) < k := k_pos
  set α : ℝ := (k : ℝ) / (k - 1) with hα
  have hα1 : 1 ≤ α := one_le_ratio hk64
  have hα0 : 0 < α := by linarith
  -- labels and matrices
  obtain ⟨lab, hinj, himg, hlab⟩ := hloss L hL
  have hdata : ∀ e : V × V, ∃ M, EdgeData (lab e.1) (lab e.2) (L e.1 \ L e.2).card M := by
    intro e
    have := exists_edgeData hk64 (hinj e.1) (hinj e.2)
    rwa [himg, himg] at this
  choose P hP using hdata
  have hadm : ∀ e ∈ E, Adm k (P e) := fun e _ => (hP e).adm
  -- weights
  set T : (V → Fin k) → Prop := fun x => ∀ a b, G.Adj a b → lab a (x a) ≠ lab b (x b) with hT
  have hg0 : 0 < ∏ v, gmean (L v) (ω v) := Finset.prod_pos fun v _ => gmean_pos _ _
  have hN : (0 : ℝ) < Fintype.card (V → Fin k) := by exact_mod_cast Fintype.card_pos
  have hmemL : ∀ v i, lab v i ∈ L v := fun v i =>
    himg v ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hωpos : ∀ v i, 0 < ω v (lab v i) := fun v i => hω v _ (hmemL v i)
  have hwZ := wZ_eq_sum_labels (G := G) hinj himg ω (T := T) (fun _ => Iff.rfl)
  have hwZ0 : 0 ≤ wZ G L ω := by
    rw [hwZ]
    refine Finset.sum_nonneg fun x _ => ?_
    split_ifs
    · exact Finset.prod_nonneg fun v _ => (hωpos v _).le
    · exact le_rfl
  -- the ordinary system
  have hord := Zf_ordinary (k := k) hO
  rcases Nat.eq_zero_or_pos (G.colConst k) with hz | hcol
  · rw [hz, Nat.cast_zero, zero_mul]; exact hwZ0
  have hcol' : (0 : ℝ) < G.colConst k := by exact_mod_cast hcol
  have hbal₀ := balanced_ordinary (k := k) E (by rw [hord]; positivity)
  obtain ⟨a, ha⟩ := hE.exists_balanced hadm
  set D : ℝ := ∑ e ∈ E, ((L e.1 \ L e.2).card : ℝ) with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  -- the loss
  have hloss := hlab P hP a ha hbal₀
  -- the gain
  have hgain : ∀ e ∈ E, ∃ g : ℝ, 𝔼 x, gibbs E P a x * Real.log (P e (x e.1) (x e.2))
      = Zf E P a * g ∧ g ≤ Real.log α - ((L e.1 \ L e.2).card : ℝ) / 16 / (k : ℝ) ^ 2 := by
    intro e he
    obtain ⟨a', ha', Ce, hCe, hcav⟩ := hE P hadm e he
    refine ⟨avg₂ fun i j => P e i j * Real.log (P e i j) * Ce i j, ?_, ?_⟩
    · rw [ha.gibbs_unique hadm ha', ha.Zf_eq hadm ha']
      exact CavityBound.expect_pair he hcav fun i j => Real.log (P e i j)
    · have h1 := (hP e).gain Ce fun i j => (hCe i j).trans hCk
      have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2)
      rw [← avg₂_eq_sum] at h2
      have h3 : (avg₂ fun i j => P e i j * (Real.log α - Real.log (P e i j)) * Ce i j)
          = Real.log α - avg₂ fun i j => P e i j * Real.log (P e i j) * Ce i j := by
        have : ∀ i j, P e i j * (Real.log α - Real.log (P e i j)) * Ce i j
            = Real.log α * (P e i j * Ce i j) - P e i j * Real.log (P e i j) * Ce i j := by
          intro i j; ring
        simp only [this]
        rw [avg₂_sub, avg₂_const_mul, avg₂_cavity he ha' hcav, mul_one]
      rw [h3] at h2
      linarith
  choose! g hg1 hg2 using hgain
  have hgsum : (D / 16 / (k : ℝ) ^ 2) - E.card * Real.log α ≤ -∑ e ∈ E, g e := by
    have := Finset.sum_le_sum hg2
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div,
      ← Finset.sum_div, ← hD] at this
    linarith
  -- the centred log weights
  set b : V → Fin k → ℝ := fun v i => Real.log (ω v (lab v i)) - Real.log (gmean (L v) (ω v))
    with hb
  have hbc : ∀ v, ∑ i, b v i = 0 := by
    intro v
    simp only [hb]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, log_gmean, hL, ← himg v, Finset.sum_image (fun i _ j _ h => hinj v h),
      mul_inv_cancel_left₀ hk0.ne', sub_self]
  have hexp : ∀ x : V → Fin k, Real.exp (field b x)
      = (∏ v, ω v (lab v (x v))) / ∏ v, gmean (L v) (ω v) := by
    intro x
    simp only [field, hb]
    rw [Finset.sum_sub_distrib, Real.exp_sub, Real.exp_sum, Real.exp_sum,
      Finset.prod_congr rfl fun v _ => Real.exp_log (hωpos v (x v)),
      Finset.prod_congr rfl fun v _ => Real.exp_log (gmean_pos (L v) (ω v))]
  have hJ := ha.jensen hadm hbc hg1 (T := T) (fun x hx u v huv => by
    rcases (hO.adj u v).mp huv with h | h
    · exact (hP (u, v)).support _ _ (hx _ h)
    · exact ((hP (v, u)).support _ _ (hx _ h)).symm)
  have hright : (𝔼 x, if T x then Real.exp (field b x) else 0)
      = wZ G L ω / (∏ v, gmean (L v) (ω v)) / Fintype.card (V → Fin k) := by
    rw [Fintype.expect_eq_sum_div_card, hwZ, Finset.sum_div _ _ (∏ v, gmean (L v) (ω v))]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs
    · exact hexp x
    · rw [zero_div]
  rw [hright] at hJ
  -- combination
  have hαe : α ^ E.card = Real.exp (E.card * Real.log α) := by
    rw [Real.exp_nat_mul, Real.exp_log hα0]
  have hfin : (G.colConst k : ℝ) / Fintype.card (V → Fin k)
      ≤ Zf E P a * Real.exp (-∑ e ∈ E, g e) := by
    have h1 : (G.colConst k : ℝ) / Fintype.card (V → Fin k)
        = Real.exp (-(E.card * Real.log α))
          * Zf E (fun _ => swM (∅ : Finset (Fin k))) (0 : V → Fin k → ℝ) := by
      rw [hord, hαe, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [h1]
    calc _ ≤ Real.exp (-(E.card * Real.log α)) * (Zf E P a * Real.exp (D / 16 / (k : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hloss (Real.exp_pos _).le
      _ = Zf E P a * Real.exp (D / 16 / (k : ℝ) ^ 2 - E.card * Real.log α) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hgsum) ha.pos.le
  have := hfin.trans hJ
  rw [div_le_div_iff_of_pos_right hN, le_div_iff₀ hg0] at this
  exact this

/-- Retain the harmonic number in the switch comparison. -/
theorem wecc_of_edgeEstimate_harm (hO : Orients G E) {C : ℝ} (hC : 1 ≤ C)
    (hk : C * (69 + 128 * harm k) ≤ k) (hE : EdgeEstimate E k C) : WECC G k := by
  have h1 : 69 * C ≤ k := by nlinarith [harm_nonneg k]
  have hk64 : 64 ≤ k := by exact_mod_cast (show (64 : ℝ) ≤ k by linarith)
  have hk0 : (0 : ℝ) < k := k_pos
  refine wecc_of_loss hO hk64 (by rw [div_le_iff₀ hk0]; linarith) hE fun L hL => ?_
  obtain ⟨lab, hinj, himg, hlab⟩ := exists_labels_harm E L hL
  refine ⟨lab, hinj, himg, fun P hP a ha hbal₀ => ?_⟩
  refine (hE.Zf_le_exp (fun e _ => (hP e).adm) (fun _ _ => swM_adm hk64 ∅) ha hbal₀).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ha.pos.le)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (threshold_harm hC hk (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hlab)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [avg₂_eq_sum]
  exact div_le_div_of_nonneg_right (hP e).change (by positivity)

/-- A logarithmic loss in passing from the edge estimate to weighted ECC. -/
theorem wecc_of_edgeEstimate_log (hO : Orients G E) {C : ℝ} (hC : 1 ≤ C)
    (hk : 197 * C * (1 + Real.log k) ≤ k) (hE : EdgeEstimate E k C) : WECC G k := by
  have h0 : 0 ≤ C := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  apply wecc_of_edgeEstimate_harm hO hC _ hE
  linarith [mul_le_mul_of_nonneg_left (harm_le_log k) h0,
    mul_nonneg h0 (Real.log_nonneg hk1)]

/-- **Weighted `k`-ECC from the edge estimate.** This is conditional on `EdgeEstimate E k C`, the
estimate (7) of the note, which must be proved separately for the graphs in question. -/
theorem wecc_of_edgeEstimate (hO : Orients G E) {C : ℝ} (hC : 1 ≤ C) (hk : (336 * C) ^ 2 ≤ k)
    (hE : EdgeEstimate E k C) : WECC G k := by
  have h0 : 0 ≤ C := by linarith
  have hs : 336 * C ≤ √k := Real.le_sqrt_of_sq_le hk
  have hs2 : √(k : ℝ) * √k = k := Real.mul_self_sqrt (by positivity)
  apply wecc_of_edgeEstimate_harm hO hC _ hE
  nlinarith [mul_le_mul_of_nonneg_left (harm_le k) h0,
    mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (k : ℝ))]

/-- The same statement, for a graph all of whose orientations satisfy the edge estimate. -/
theorem wecc_of_forall_edgeEstimate {C : ℝ} (hC : 1 ≤ C) (hk : (336 * C) ^ 2 ≤ k)
    (hE : ∀ E, Orients G E → EdgeEstimate E k C) : WECC G k := by
  obtain ⟨E, hO⟩ := exists_orients G
  exact wecc_of_edgeEstimate hO hC hk (hE E hO)

/-- **Sanity check**: the hypotheses of `wecc_of_edgeEstimate` hold for a graph with one edge. -/
theorem wecc_of_single_edge {e : V × V} (hO : Orients G {e}) (hk : 336 ^ 2 ≤ k) : WECC G k :=
  wecc_of_edgeEstimate hO le_rfl (by rw [mul_one]; exact_mod_cast hk)
    (edgeEstimate_single (hO.ne (Finset.mem_singleton_self e)) zero_le_one)

/-- A concrete instance: the complete graph on two vertices. -/
example (hk : 336 ^ 2 ≤ k) : WECC (⊤ : SimpleGraph (Fin 2)) k :=
  wecc_of_single_edge (e := (0, 1)) ⟨by decide, by decide⟩ hk

end Outerplanar.Wecc.Dichotomy

#print axioms Outerplanar.Wecc.Dichotomy.wecc_of_edgeEstimate
#print axioms Outerplanar.Wecc.Dichotomy.wecc_of_edgeEstimate_log
#print axioms Outerplanar.Wecc.Dichotomy.SmallBag.abs_log_condE_le
#print axioms Outerplanar.Wecc.Dichotomy.SmallBag.abs_log_condE_sub_le
