/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import ListColoring.Iso
import Outerplanar.Pot

/-!
# Weighted enumerative chromatic-choosability

`WECC k H`: for every `k`-list assignment `L` and all positive vertex weights `ω`, the weighted
number of proper `L`-colourings is at least `P(H, k)` times the product of the geometric means
of the weights,

  `Σ_{f proper} ∏_v ω v (f v) ≥ P(H, k) ∏_v gmean (L v) (ω v)`.

Unit weights give `k`-ECC (`WECC.eccAt`).

* `WECC.iso` — the property is invariant under graph isomorphism;
* `WECC.profile` — the edge-profile form: an edge may carry any nonnegative pair profile that
  dominates a rank-one matrix off the diagonal (`HasPot`); the potentials are absorbed into the
  vertex weights;
* `rooted` — the rooted form (Proposition 0 (a) of the note): if `Σ_c a c F c ≥ K gmean a` for
  all positive `a`, then `F` is positive and `gmean F ≥ K / k`.

## Provenance

`ai_research_notes/k24free/FABLE_TWO_ROOT_IDEAS.md`, §1 (definition, Proposition 0), refereed in
`ai_research_notes/k24free/REFEREE_TWO_ROOT.md` (2026-11 AI research collaboration on this
repository).

Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc

open Finset

section Defs

variable {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]

/-- The weighted number of proper `L`-colourings. -/
noncomputable def wZ (L : W → Finset ℕ) (ω : W → ℕ → ℝ) : ℝ :=
  ∑ f ∈ H.colorings L, ∏ v, ω v (f v)

/-- **Weighted `k`-ECC.** -/
def WECC (k : ℕ) : Prop :=
  ∀ L : W → Finset ℕ, (∀ v, (L v).card = k) → ∀ ω : W → ℕ → ℝ, (∀ v, ∀ c ∈ L v, 0 < ω v c) →
    (H.colConst k : ℝ) * ∏ v, gmean (L v) (ω v) ≤ wZ H L ω

variable {H}

theorem wZ_one (L : W → Finset ℕ) : wZ H L (fun _ _ => 1) = (H.col L : ℝ) := by
  simp [wZ, SimpleGraph.col]

/-- Weighted `k`-ECC implies `k`-ECC. -/
theorem WECC.eccAt {k : ℕ} (h : WECC H k) : H.ECCAt k := by
  intro L hL
  have key := h L hL (fun _ _ => 1) (fun _ _ _ => one_pos)
  have hg : ∀ v ∈ (univ : Finset W), gmean (L v) (fun _ => (1 : ℝ)) = 1 := fun v _ =>
    gmean_eq_one (fun _ _ => one_pos) (by simp)
  rw [Finset.prod_congr rfl hg, Finset.prod_const_one, mul_one, wZ_one] at key
  exact_mod_cast key

end Defs

/-! ### Isomorphism invariance -/

section Iso

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem wZ_comp_iso (e : G ≃g H) (L : W → Finset ℕ) (ω : W → ℕ → ℝ) :
    wZ G (L ∘ e) (fun v => ω (e v)) = wZ H L ω := by
  unfold wZ
  refine Finset.sum_nbij' (fun f => f ∘ e.symm) (fun g => g ∘ e) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    rw [SimpleGraph.mem_colorings] at hf
    rw [SimpleGraph.mem_colorings]
    refine ⟨fun w => ?_, ?_⟩
    · simpa using hf.1 (e.symm w)
    · intro w₁ w₂ hw
      exact hf.2 (e.symm.map_rel_iff.mpr hw)
  · intro g hg
    exact SimpleGraph.mem_colorings_comp_iso e hg
  · intro f _
    funext v
    simp
  · intro g _
    funext w
    simp
  · intro f _
    rw [← Equiv.prod_comp e.toEquiv (fun w => ω w ((f ∘ e.symm) w))]
    simp

/-- **Weighted ECC is an isomorphism invariant.** -/
theorem WECC.iso {k : ℕ} (e : G ≃g H) (h : WECC G k) : WECC H k := by
  intro L hL ω hω
  have key := h (L ∘ e) (fun v => hL (e v)) (fun v => ω (e v)) (fun v c hc => hω (e v) c hc)
  rw [wZ_comp_iso, SimpleGraph.colConst_iso e] at key
  rwa [← Equiv.prod_comp e.toEquiv (fun w => gmean (L w) (ω w))]

end Iso

/-! ### The edge-profile form -/

section Profile

variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]

/-- The ordered pairs of adjacent vertices. -/
def adjSet (H : SimpleGraph W) [DecidableRel H.Adj] : Finset (W × W) :=
  univ.filter fun p => H.Adj p.1 p.2

theorem prod_adjSet_fst (H : SimpleGraph W) [DecidableRel H.Adj] (φ : W → W → ℝ) :
    ∏ p ∈ adjSet H, φ p.1 p.2 = ∏ a, ∏ b, if H.Adj a b then φ a b else 1 := by
  rw [adjSet, Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]

theorem prod_adjSet_snd (H : SimpleGraph W) [DecidableRel H.Adj] (φ : W → W → ℝ) :
    ∏ p ∈ adjSet H, φ p.1 p.2 = ∏ b, ∏ a, if H.Adj a b then φ a b else 1 := by
  rw [adjSet, Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product_right]

/-- **The edge-profile form of weighted ECC.** Pair profiles `Ω` dominating `A` times a rank-one
matrix off the diagonal (`HasPot`) may be put on the edges. The sum runs over all assignments; the
improper ones only add nonnegative terms. -/
theorem WECC.profile {k : ℕ} (h : WECC H k) (L : W → Finset ℕ) (hL : ∀ v, (L v).card = k)
    (ω : W → ℕ → ℝ) (hω : ∀ v, ∀ c ∈ L v, 0 < ω v c) (Ω : W → W → ℕ → ℕ → ℝ)
    (hΩ : ∀ a b c d, 0 ≤ Ω a b c d) (A : W → W → ℝ) (hA : ∀ a b, 0 < A a b)
    (hpot : ∀ a b, H.Adj a b → HasPot (L a) (L b) (Ω a b) (A a b)) :
    (H.colConst k : ℝ) * (∏ v, gmean (L v) (ω v)) * ∏ p ∈ adjSet H, A p.1 p.2
      ≤ ∑ f ∈ Fintype.piFinset L,
          (∏ v, ω v (f v)) * ∏ p ∈ adjSet H, Ω p.1 p.2 (f p.1) (f p.2) := by
  classical
  -- choose the potentials of every edge (trivial ones on non-edges)
  have hpot' : ∀ a b, ∃ α β : ℕ → ℝ, (∀ c ∈ L a, 0 < α c) ∧ (∀ d ∈ L b, 0 < β d) ∧
      ∏ c ∈ L a, α c = 1 ∧ ∏ d ∈ L b, β d = 1 ∧
      (H.Adj a b → ∀ c ∈ L a, ∀ d ∈ L b, c ≠ d → A a b * (α c * β d) ≤ Ω a b c d) := by
    intro a b
    by_cases hab : H.Adj a b
    · obtain ⟨α, β, h1, h2, h3, h4, h5⟩ := hpot a b hab
      exact ⟨α, β, h1, h2, h3, h4, fun _ => h5⟩
    · exact ⟨fun _ => 1, fun _ => 1, fun _ _ => one_pos, fun _ _ => one_pos, by simp, by simp,
        fun h' => absurd h' hab⟩
  choose α β hα hβ hpα hpβ hdom using hpot'
  -- the vertex factor collecting the potentials of the edges at a vertex
  set π : W → ℕ → ℝ := fun v c => (∏ b, if H.Adj v b then α v b c else 1) *
    ∏ a, if H.Adj a v then β a v c else 1 with hπ
  have hπpos : ∀ v, ∀ c ∈ L v, 0 < π v c := fun v c hc =>
    mul_pos (Finset.prod_pos fun b _ => by split_ifs; exacts [hα v b c hc, one_pos])
      (Finset.prod_pos fun a _ => by split_ifs; exacts [hβ a v c hc, one_pos])
  have hπprod : ∀ v, ∏ c ∈ L v, π v c = 1 := by
    intro v
    have h1 : ∀ b, ∏ c ∈ L v, (if H.Adj v b then α v b c else 1) = 1 := fun b => by
      split_ifs <;> simp [hpα]
    have h2 : ∀ a, ∏ c ∈ L v, (if H.Adj a v then β a v c else 1) = 1 := fun a => by
      split_ifs <;> simp [hpβ]
    simp only [hπ, Finset.prod_mul_distrib]
    rw [Finset.prod_comm (s := L v), Finset.prod_comm (s := L v)]
    simp [h1, h2]
  have hgπ : ∀ v, gmean (L v) (fun c => ω v c * π v c) = gmean (L v) (ω v) := by
    intro v
    rw [gmean_mul (hω v) (hπpos v), gmean_eq_one (hπpos v) (hπprod v), mul_one]
  have key := h L hL (fun v c => ω v c * π v c) (fun v c hc => mul_pos (hω v c hc) (hπpos v c hc))
  simp only [hgπ] at key
  -- the product of potentials over the edges is the product of the vertex factors
  have hsplit : ∀ f : W → ℕ, ∏ p ∈ adjSet H, (α p.1 p.2 (f p.1) * β p.1 p.2 (f p.2))
      = ∏ v, π v (f v) := by
    intro f
    have e1 := prod_adjSet_fst H (fun a b => α a b (f a))
    have e2 := prod_adjSet_snd H (fun a b => β a b (f b))
    rw [Finset.prod_mul_distrib, e1, e2, ← Finset.prod_mul_distrib]
  have hAp : 0 ≤ ∏ p ∈ adjSet H, A p.1 p.2 := Finset.prod_nonneg fun p _ => (hA _ _).le
  calc (H.colConst k : ℝ) * (∏ v, gmean (L v) (ω v)) * ∏ p ∈ adjSet H, A p.1 p.2
      ≤ wZ H L (fun v c => ω v c * π v c) * ∏ p ∈ adjSet H, A p.1 p.2 :=
        mul_le_mul_of_nonneg_right key hAp
    _ = ∑ f ∈ H.colorings L, (∏ v, ω v (f v)) *
          ∏ p ∈ adjSet H, A p.1 p.2 * (α p.1 p.2 (f p.1) * β p.1 p.2 (f p.2)) := by
        rw [wZ, Finset.sum_mul]
        refine Finset.sum_congr rfl fun f _ => ?_
        have := hsplit f
        simp only [Finset.prod_mul_distrib] at this ⊢
        rw [this]
        ring
    _ ≤ ∑ f ∈ H.colorings L, (∏ v, ω v (f v)) * ∏ p ∈ adjSet H, Ω p.1 p.2 (f p.1) (f p.2) := by
        refine Finset.sum_le_sum fun f hf => ?_
        rw [SimpleGraph.mem_colorings_iff] at hf
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun p hp => ?_) fun p hp => ?_)
          (Finset.prod_nonneg fun v _ => (hω v _ (hf.1 v)).le)
        · have hp' : H.Adj p.1 p.2 := (Finset.mem_filter.mp hp).2
          exact mul_nonneg (hA _ _).le
            (mul_pos (hα _ _ _ (hf.1 p.1)) (hβ _ _ _ (hf.1 p.2))).le
        · have hp' : H.Adj p.1 p.2 := (Finset.mem_filter.mp hp).2
          exact hdom _ _ hp' _ (hf.1 p.1) _ (hf.1 p.2) (hf.2 _ _ hp')
    _ ≤ ∑ f ∈ Fintype.piFinset L,
          (∏ v, ω v (f v)) * ∏ p ∈ adjSet H, Ω p.1 p.2 (f p.1) (f p.2) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun f hf _ => ?_
        exact mul_nonneg (Finset.prod_nonneg fun v _ => (hω v _ (Fintype.mem_piFinset.mp hf v)).le)
          (Finset.prod_nonneg fun p _ => hΩ _ _ _ _)

end Profile

/-! ### The rooted form -/

/-- **Rooting.** If `K gmean a ≤ Σ_c a c F c` for every positive `a` on the `k`-set `T`, with
`K > 0` and `F ≥ 0`, then `F` is positive on `T` and `K / k ≤ gmean T F`. -/
theorem rooted {k : ℕ} {T : Finset ℕ} (hT : T.card = k) (hk : 1 ≤ k) {F : ℕ → ℝ}
    (hF : ∀ c ∈ T, 0 ≤ F c) {K : ℝ} (hK : 0 < K)
    (h : ∀ a : ℕ → ℝ, (∀ c ∈ T, 0 < a c) → K * gmean T a ≤ ∑ c ∈ T, a c * F c) :
    (∀ c ∈ T, 0 < F c) ∧ K / k ≤ gmean T F := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hpos : ∀ c ∈ T, 0 < F c := by
    intro c₀ hc₀
    refine lt_of_le_of_ne (hF c₀ hc₀) fun h0 => ?_
    set B := ∑ c ∈ T, F c with hB
    have hB0 : 0 ≤ B := Finset.sum_nonneg hF
    set t := Real.log ((B + 1) / K) with ht
    set a : ℕ → ℝ := fun c => if c = c₀ then Real.exp (k * t) else 1 with ha
    have hapos : ∀ c ∈ T, 0 < a c := fun c _ => by
      rw [ha]; dsimp only; split_ifs <;> positivity
    have hg : gmean T a = Real.exp t := by
      rw [gmean, hT]
      congr 1
      rw [Finset.sum_eq_single c₀ (fun c _ hc => by simp [ha, hc]) (fun h' => absurd hc₀ h')]
      simp only [ha, ite_true, Real.log_exp]
      field_simp
    have hsum : ∑ c ∈ T, a c * F c ≤ B := by
      rw [hB]
      refine Finset.sum_le_sum fun c hc => ?_
      by_cases hcc : c = c₀
      · subst hcc; rw [← h0]; simp
      · simp [ha, hcc]
    have h1 := h a hapos
    rw [hg, ht, Real.exp_log (by positivity), mul_div_cancel₀ _ hK.ne'] at h1
    linarith
  refine ⟨hpos, ?_⟩
  have h1 := h (fun c => (F c)⁻¹) (fun c hc => inv_pos.mpr (hpos c hc))
  have hsum : ∑ c ∈ T, (F c)⁻¹ * F c = k := by
    rw [Finset.sum_congr rfl fun c hc => inv_mul_cancel₀ (hpos c hc).ne', Finset.sum_const, hT]
    simp
  have hginv : gmean T (fun c => (F c)⁻¹) = (gmean T F)⁻¹ := by
    have := gmean_mul (F := T) (fun c hc => hpos c hc) (fun c hc => inv_pos.mpr (hpos c hc))
    rw [gmean_eq_one (fun c hc => mul_pos (hpos c hc) (inv_pos.mpr (hpos c hc)))
      (Finset.prod_eq_one fun c hc => mul_inv_cancel₀ (hpos c hc).ne')] at this
    exact (eq_inv_of_mul_eq_one_right this.symm).symm ▸ rfl
  rw [hsum, hginv] at h1
  have hgp := gmean_pos T F
  rw [div_le_iff₀ hkpos]
  rw [← div_eq_mul_inv, div_le_iff₀ hgp] at h1
  linarith

end Outerplanar.Wecc
