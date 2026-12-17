/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.StripPath

/-!
# The transport criterion (Theorem B / Theorem B^ch), core form

A *core* is a finite vertex type `V` with a graph `K` of *kept* edges and a family `ι` of
*replaced* edges `u i – v i`. Each replaced edge carries a strip, seen from the core through its
hub profile `W i c d` (the weighted number of colourings of the strip interior when `u i ↦ c`,
`v i ↦ d`) and, for constant lists, the constants `D i` (equal ends) and `A i` (unequal ends).
The core count is

  `Z = Σ_{φ ∈ K.colorings L} ∏_x ω x (φ x) · ∏_i W i (φ (u i)) (φ (v i))`,

and the constant count is `P = Σ_φ ∏_i cW (D i) (A i) (φ (u i)) (φ (v i))` over the proper
colourings of `K` from `range k`.

**Theorem** (`transport`). Let `ℓ x : L x → range k` be bijections (a *labelling*) that agree on
`L a ∩ L b` for every kept edge `ab`, and let `τ i : L (u i) → L (v i)` be the bijection
`ℓ_{v i}⁻¹ ℓ_{u i}`. If every strip satisfies the strip inequality `SI_{τ i}(R i)` with interior
factor `γ i`, where `R i = (k - 1) N_eq(i) / N_ne(i)` (`coreRatio`) is the ratio of the
constant-list masses of equal and unequal end colours of edge `i`, then

  `P · ∏_x gmean (L x) (ω x) · ∏_i γ i ≤ Z`.

No property of the bijections `τ i` is used (they may be twisted); whatever is needed of them is
in the strip inequalities.

*Proof.* The law `μ ∝ ∏_i cW` on the constant colourings is invariant under permutations of the
colours (`sum_perm`), so every vertex colour is uniform and the pair `(φ (u i), φ (v i))` is
`E` on the diagonal and `N` off it (`pairSum`), with `E / N = R i`. Transport `φ ↦ ℓ⁻¹ ∘ φ` is
an injection into the proper `L`-colourings; Gibbs' inequality with the law `μ` and the strip
inequalities give the bound.

## Provenance

`ai_research_notes/k24free/FABLE_CASE3.md`, §4 (Theorem B), and
`ai_research_notes/k24free/FABLE_CHAINS.md`, §5 (Theorem B^ch: the same with chain-type
bijections), refereed in `ai_research_notes/k24free/REFEREE_CASE3.md` and
`ai_research_notes/k24free/REFEREE_CHAINS.md`, §5 (2026-11/12 AI research collaboration on this
repository).

Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc

open Finset

/-- The constant strip profile: `D` on equal end colours, `A` on unequal ones. -/
def cW (D A : ℝ) (c d : ℕ) : ℝ := if c = d then D else A

section Core

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
  (K : SimpleGraph V) [DecidableRel K.Adj]

/-- The weight of a core colouring for the constant strip profiles. -/
noncomputable def coreW (u v : ι → V) (D A : ι → ℝ) (φ : V → ℕ) : ℝ :=
  ∏ i, cW (D i) (A i) (φ (u i)) (φ (v i))

/-- The proper colourings of the kept graph from `range k`. -/
abbrev cCols (k : ℕ) : Finset (V → ℕ) := K.colorings (SimpleGraph.constList V k)

/-- The constant count `P`. -/
noncomputable def coreP (k : ℕ) (u v : ι → V) (D A : ι → ℝ) : ℝ :=
  ∑ φ ∈ cCols K k, coreW u v D A φ

/-- The constant mass of equal end colours on edge `i`. -/
noncomputable def coreEq (k : ℕ) (u v : ι → V) (D A : ι → ℝ) (i : ι) : ℝ :=
  ∑ φ ∈ (cCols K k).filter (fun φ => φ (u i) = φ (v i)), coreW u v D A φ

/-- The constant mass of unequal end colours on edge `i`. -/
noncomputable def coreNe (k : ℕ) (u v : ι → V) (D A : ι → ℝ) (i : ι) : ℝ :=
  ∑ φ ∈ (cCols K k).filter (fun φ => φ (u i) ≠ φ (v i)), coreW u v D A φ

/-- The ratio `R i = (k - 1) N_eq / N_ne` of edge `i`. -/
noncomputable def coreRatio (k : ℕ) (u v : ι → V) (D A : ι → ℝ) (i : ι) : ℝ :=
  ((k : ℝ) - 1) * coreEq K k u v D A i / coreNe K k u v D A i

variable {K}

theorem cW_perm (D A : ℝ) (π : Equiv.Perm ℕ) (a b : ℕ) : cW D A (π a) (π b) = cW D A a b := by
  unfold cW
  simp only [EmbeddingLike.apply_eq_iff_eq]

theorem coreW_perm (u v : ι → V) (D A : ι → ℝ) (π : Equiv.Perm ℕ) (φ : V → ℕ) :
    coreW u v D A (π ∘ φ) = coreW u v D A φ := by
  unfold coreW
  simp only [Function.comp_apply, cW_perm]

theorem coreW_pos {u v : ι → V} {D A : ι → ℝ} (hD : ∀ i, 0 < D i) (hA : ∀ i, 0 < A i)
    (φ : V → ℕ) : 0 < coreW u v D A φ :=
  Finset.prod_pos fun i _ => by unfold cW; split_ifs; exacts [hD i, hA i]

theorem mem_cCols_perm {k : ℕ} {π : Equiv.Perm ℕ} (hπ : ∀ c, π c ∈ range k ↔ c ∈ range k)
    {φ : V → ℕ} (h : φ ∈ cCols K k) : π ∘ φ ∈ cCols K k := by
  rw [SimpleGraph.mem_colorings_iff] at h ⊢
  refine ⟨fun x => (hπ _).mpr (h.1 x), fun a b hab => ?_⟩
  simp only [Function.comp_apply, ne_eq, EmbeddingLike.apply_eq_iff_eq]
  exact h.2 a b hab

/-- **Colour symmetry of the constant law.** -/
theorem sum_perm {k : ℕ} (u v : ι → V) (D A : ι → ℝ) {π : Equiv.Perm ℕ}
    (hπ : ∀ c, π c ∈ range k ↔ c ∈ range k) (P : (V → ℕ) → Prop) [DecidablePred P] :
    ∑ φ ∈ (cCols K k).filter (fun φ => P (π ∘ φ)), coreW u v D A φ
      = ∑ φ ∈ (cCols K k).filter P, coreW u v D A φ := by
  have hπ' : ∀ c, π.symm c ∈ range k ↔ c ∈ range k := fun c => by
    rw [← hπ (π.symm c), Equiv.apply_symm_apply]
  refine Finset.sum_nbij' (fun φ => π ∘ φ) (fun φ => π.symm ∘ φ) ?_ ?_ ?_ ?_ ?_
  · intro φ hφ
    rw [mem_filter] at hφ ⊢
    exact ⟨mem_cCols_perm hπ hφ.1, hφ.2⟩
  · intro φ hφ
    rw [mem_filter] at hφ ⊢
    refine ⟨mem_cCols_perm hπ' hφ.1, ?_⟩
    have : π ∘ (π.symm ∘ φ) = φ := by funext x; simp
    rw [this]; exact hφ.2
  · intro φ _; funext x; simp
  · intro φ _; funext x; simp
  · intro φ _; exact (coreW_perm u v D A π φ).symm

theorem swap_pres {k a a' : ℕ} (ha : a ∈ range k) (ha' : a' ∈ range k) (c : ℕ) :
    Equiv.swap a a' c ∈ range k ↔ c ∈ range k := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1; exact ⟨fun _ => ha, fun _ => ha'⟩
  · subst h2; exact ⟨fun _ => ha', fun _ => ha⟩
  · exact Iff.rfl

/-- The pair mass of edge `i`. -/
noncomputable def pairM (k : ℕ) (u v : ι → V) (D A : ι → ℝ) (i : ι) (a b : ℕ) : ℝ :=
  ∑ φ ∈ (cCols K k).filter (fun φ => φ (u i) = a ∧ φ (v i) = b), coreW u v D A φ

theorem pairM_perm {k : ℕ} (u v : ι → V) (D A : ι → ℝ) (i : ι) {π : Equiv.Perm ℕ}
    (hπ : ∀ c, π c ∈ range k ↔ c ∈ range k) (a b : ℕ) :
    pairM (K := K) k u v D A i (π a) (π b) = pairM (K := K) k u v D A i a b := by
  unfold pairM
  rw [← sum_perm u v D A hπ]
  congr 1
  ext φ
  simp only [mem_filter, Function.comp_apply, EmbeddingLike.apply_eq_iff_eq]

theorem pairM_diag {k : ℕ} (u v : ι → V) (D A : ι → ℝ) (i : ι) {a a' : ℕ} (ha : a ∈ range k)
    (ha' : a' ∈ range k) :
    pairM (K := K) k u v D A i a a = pairM (K := K) k u v D A i a' a' := by
  have := pairM_perm (K := K) u v D A i (swap_pres ha ha') a a
  rw [Equiv.swap_apply_left] at this
  exact this.symm

theorem pairM_off {k : ℕ} (u v : ι → V) (D A : ι → ℝ) (i : ι) {a b a' b' : ℕ}
    (ha : a ∈ range k) (hb : b ∈ range k) (ha' : a' ∈ range k) (hb' : b' ∈ range k)
    (hab : a ≠ b) (hab' : a' ≠ b') :
    pairM (K := K) k u v D A i a b = pairM (K := K) k u v D A i a' b' := by
  set b'' := Equiv.swap a a' b with hb''
  have hb''r : b'' ∈ range k := (swap_pres ha ha' b).mpr hb
  have hne : a' ≠ b'' := by
    intro h
    rw [hb'', eq_comm, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h
    exact hab h.symm
  have h1 := pairM_perm (K := K) u v D A i (swap_pres ha ha') a b
  rw [Equiv.swap_apply_left, ← hb''] at h1
  have h2 := pairM_perm (K := K) u v D A i (swap_pres hb''r hb') a' b''
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne hab'] at h2
  rw [← h1, ← h2]

/-- Sums over the constant colourings, split by the colours of two vertices. -/
theorem sum_pair_fiber {k : ℕ} (x y : V) (g : (V → ℕ) → ℝ) :
    ∑ φ ∈ cCols K k, g φ = ∑ a ∈ range k, ∑ b ∈ range k,
      ∑ φ ∈ (cCols K k).filter (fun φ => φ x = a ∧ φ y = b), g φ := by
  have hmx : ∀ φ ∈ cCols K k, φ x ∈ range k := fun φ hφ =>
    (SimpleGraph.mem_colorings_iff.mp hφ).1 x
  rw [← Finset.sum_fiberwise_of_maps_to hmx]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hmy : ∀ φ ∈ (cCols K k).filter (fun φ => φ x = a), φ y ∈ range k := fun φ hφ =>
    (SimpleGraph.mem_colorings_iff.mp (mem_filter.mp hφ).1).1 y
  rw [← Finset.sum_fiberwise_of_maps_to hmy]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.filter_filter]

/-- **The pair law of a replaced edge**: `E` on the diagonal and `N` off it. -/
theorem pairSum0 {k : ℕ} (hk : 2 ≤ k) (u v : ι → V) (D A : ι → ℝ) (i : ι) (F : ℕ → ℕ → ℝ) :
    ∑ φ ∈ cCols K k, coreW u v D A φ * F (φ (u i)) (φ (v i))
      = ∑ a ∈ range k, ∑ b ∈ range k, (if b = a then pairM (K := K) k u v D A i 0 0
          else pairM (K := K) k u v D A i 0 1) * F a b := by
  have h0 : (0 : ℕ) ∈ range k := mem_range.mpr (by omega)
  have h1 : (1 : ℕ) ∈ range k := mem_range.mpr (by omega)
  rw [sum_pair_fiber (u i) (v i)]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have e : ∀ φ ∈ (cCols K k).filter (fun φ => φ (u i) = a ∧ φ (v i) = b),
      coreW u v D A φ * F (φ (u i)) (φ (v i)) = coreW u v D A φ * F a b := by
    intro φ hφ
    obtain ⟨-, h1, h2⟩ := mem_filter.mp hφ
    rw [h1, h2]
  rw [Finset.sum_congr rfl e, ← Finset.sum_mul]
  congr 1
  split_ifs with hba
  · subst hba; exact pairM_diag u v D A i hb h0
  · exact pairM_off u v D A i ha hb h0 h1 (Ne.symm hba) zero_ne_one

theorem pairSum {k : ℕ} (hk : 2 ≤ k) (u v : ι → V) (D A : ι → ℝ) (i : ι) (F : ℕ → ℕ → ℝ) :
    ∑ φ ∈ cCols K k, coreW u v D A φ * F (φ (u i)) (φ (v i))
      = pairM (K := K) k u v D A i 0 0 * ∑ a ∈ range k, F a a
        + pairM (K := K) k u v D A i 0 1 * ∑ a ∈ range k, ∑ b ∈ range k with b ≠ a, F a b := by
  rw [pairSum0 hk, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a ha => sum_ite_tau ha _ _ (F a)

theorem card_ne_range {k a : ℕ} (ha : a ∈ range k) :
    (((range k).filter (fun b => b ≠ a)).card : ℝ) = (k : ℝ) - 1 := by
  rw [Finset.filter_ne', card_erase_of_mem ha, card_range,
    Nat.cast_sub (by have := mem_range.mp ha; omega), Nat.cast_one]

/-- The masses `N_eq`, `N_ne` and `P` in terms of the pair masses `E`, `N`. -/
theorem pair_counts {k : ℕ} (hk : 2 ≤ k) (u v : ι → V) (D A : ι → ℝ) (i : ι) :
    coreEq K k u v D A i = (k : ℝ) * pairM (K := K) k u v D A i 0 0 ∧
    coreNe K k u v D A i = (k : ℝ) * ((k : ℝ) - 1) * pairM (K := K) k u v D A i 0 1 ∧
    coreP K k u v D A = (k : ℝ) * pairM (K := K) k u v D A i 0 0
      + (k : ℝ) * ((k : ℝ) - 1) * pairM (K := K) k u v D A i 0 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pairSum (K := K) hk u v D A i (fun a b => if a = b then (1 : ℝ) else 0)
    beta_reduce at h
    rw [coreEq, Finset.sum_filter, Finset.sum_congr rfl fun φ _ => (mul_boole _ _).symm, h]
    have e2 : ∀ a ∈ range k, ∑ b ∈ range k with b ≠ a, (if a = b then (1 : ℝ) else 0) = 0 :=
      fun a _ => Finset.sum_eq_zero fun b hb => ite_eq_right (Ne.symm (mem_filter.mp hb).2)
    rw [Finset.sum_congr rfl e2]
    simp
    ring
  · have h := pairSum (K := K) hk u v D A i (fun a b => if a ≠ b then (1 : ℝ) else 0)
    beta_reduce at h
    rw [coreNe, Finset.sum_filter, Finset.sum_congr rfl fun φ _ => (mul_boole _ _).symm, h]
    have e2 : ∀ a ∈ range k, ∑ b ∈ range k with b ≠ a, (if a ≠ b then (1 : ℝ) else 0)
        = (k : ℝ) - 1 := by
      intro a ha
      rw [Finset.sum_congr rfl fun b hb => ite_eq_left (Ne.symm (mem_filter.mp hb).2),
        Finset.sum_const, nsmul_eq_mul, mul_one, card_ne_range ha]
    rw [Finset.sum_congr rfl e2]
    simp
    ring
  · have := pairSum (K := K) hk u v D A i (fun _ _ => (1 : ℝ))
    simp only [mul_one] at this
    rw [coreP, this, Finset.sum_const, card_range, nsmul_eq_mul, mul_one,
      Finset.sum_congr rfl fun a ha => by rw [Finset.sum_const, nsmul_eq_mul, mul_one,
        card_ne_range ha], Finset.sum_const, card_range, nsmul_eq_mul]
    ring

/-- The vertex marginal of the constant law is uniform. -/
theorem vertexSum {k : ℕ} (hk : 1 ≤ k) (u v : ι → V) (D A : ι → ℝ) (x : V) (f : ℕ → ℝ) :
    ∑ φ ∈ cCols K k, coreW u v D A φ * f (φ x)
      = coreP K k u v D A / k * ∑ a ∈ range k, f a := by
  have h0 : (0 : ℕ) ∈ range k := mem_range.mpr (by omega)
  have hmx : ∀ φ ∈ cCols K k, φ x ∈ range k := fun φ hφ =>
    (SimpleGraph.mem_colorings_iff.mp hφ).1 x
  set M : ℕ → ℝ := fun a => ∑ φ ∈ (cCols K k).filter (fun φ => φ x = a), coreW u v D A φ
    with hM
  have hMc : ∀ a ∈ range k, M a = M 0 := by
    intro a ha
    simp only [hM]
    have := sum_perm (K := K) u v D A (swap_pres ha h0) (fun φ => φ x = 0)
    rw [← this]
    congr 1
    ext φ
    simp only [mem_filter, Function.comp_apply]
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
  have hsum : ∑ φ ∈ cCols K k, coreW u v D A φ * f (φ x) = ∑ a ∈ range k, M a * f a := by
    rw [← Finset.sum_fiberwise_of_maps_to hmx]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hM, Finset.sum_mul]
    refine Finset.sum_congr rfl fun φ hφ => ?_
    rw [(mem_filter.mp hφ).2]
  have hP : coreP K k u v D A = (k : ℝ) * M 0 := by
    unfold coreP
    rw [← Finset.sum_fiberwise_of_maps_to hmx]
    rw [Finset.sum_congr rfl hMc, Finset.sum_const, card_range, nsmul_eq_mul]
  have hk' : (k : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [hsum, Finset.sum_congr rfl fun a ha => by rw [hMc a ha], ← Finset.mul_sum, hP]
  field_simp

/-- **The transport criterion (Theorem B^ch, core form).** -/
theorem transport {k : ℕ} (hk : 2 ≤ k) (u v : ι → V) (D A : ι → ℝ) (hD : ∀ i, 0 < D i)
    (hA : ∀ i, 0 < A i) (hNe : ∀ i, 0 < coreNe K k u v D A i)
    (L : V → Finset ℕ) (hL : ∀ x, (L x).card = k) (ω : V → ℕ → ℝ)
    (hω : ∀ x, ∀ c ∈ L x, 0 < ω x c)
    (W : ι → ℕ → ℕ → ℝ) (hW : ∀ i, ∀ c ∈ L (u i), ∀ d ∈ L (v i), 0 < W i c d)
    (γ : ι → ℝ) (hγ : ∀ i, 0 < γ i)
    (ℓ : V → ℕ → ℕ) (hℓ : ∀ x, Set.BijOn (ℓ x) (L x : Set ℕ) (range k : Set ℕ))
    (hcons : ∀ a b, K.Adj a b → ∀ c ∈ L a, c ∈ L b → ℓ a c = ℓ b c)
    (τ : ι → ℕ → ℕ) (hτ : ∀ i, ∀ c ∈ L (u i), τ i c ∈ L (v i) ∧ ℓ (v i) (τ i c) = ℓ (u i) c)
    (hSI : ∀ i, SI k (coreRatio K k u v D A i) (L (u i)) (L (v i)) (τ i) (W i) (D i) (A i)
      (γ i)) :
    coreP K k u v D A * (∏ x, gmean (L x) (ω x)) * ∏ i, γ i
      ≤ ∑ f ∈ K.colorings L, (∏ x, ω x (f x)) * ∏ i, W i (f (u i)) (f (v i)) := by
  classical
  have hk0 : (0 : ℕ) ∈ range k := mem_range.mpr (by omega)
  have hkpos : (0 : ℝ) < k := by have : (2 : ℝ) ≤ k := by exact_mod_cast hk
                                 linarith
  -- the inverse labelling
  set g : V → ℕ → ℕ := fun x => Function.invFunOn (ℓ x) (L x : Set ℕ) with hg
  have hinv : ∀ x, Set.InvOn (g x) (ℓ x) (L x : Set ℕ) (range k : Set ℕ) :=
    fun x => (hℓ x).invOn_invFunOn
  have hgmem : ∀ x, ∀ a ∈ range k, g x a ∈ L x := fun x a ha =>
    mem_coe.mp (Function.invFunOn_mem ((hℓ x).surjOn (mem_coe.mpr ha)))
  have hℓg : ∀ x, ∀ a ∈ range k, ℓ x (g x a) = a := fun x a ha => (hinv x).2 (mem_coe.mpr ha)
  have hgℓ : ∀ x, ∀ c ∈ L x, g x (ℓ x c) = c := fun x c hc => (hinv x).1 (mem_coe.mpr hc)
  have hℓmem : ∀ x, ∀ c ∈ L x, ℓ x c ∈ range k := fun x c hc =>
    mem_coe.mp ((hℓ x).mapsTo (mem_coe.mpr hc))
  -- transport of colourings
  set ψ : (V → ℕ) → V → ℕ := fun φ x => g x (φ x) with hψ
  have hφr : ∀ φ ∈ cCols K k, ∀ x, φ x ∈ range k := fun φ hφ =>
    (SimpleGraph.mem_colorings_iff.mp hφ).1
  have hψmem : ∀ φ ∈ cCols K k, ψ φ ∈ K.colorings L := by
    intro φ hφ
    rw [SimpleGraph.mem_colorings_iff] at hφ ⊢
    refine ⟨fun x => hgmem x _ (hφ.1 x), fun a b hab heq => ?_⟩
    have ha := hgmem a _ (hφ.1 a)
    have hb := hgmem b _ (hφ.1 b)
    have heq' : g a (φ a) = g b (φ b) := heq
    have h1 := hcons a b hab _ ha (by rw [heq']; exact hb)
    rw [hℓg a _ (hφ.1 a)] at h1
    rw [heq', hℓg b _ (hφ.1 b)] at h1
    exact hφ.2 a b hab h1
  have hψinj : Set.InjOn ψ (cCols K k : Set (V → ℕ)) := by
    intro φ hφ φ' hφ' h
    funext x
    have := congrFun h x
    simp only [hψ] at this
    rw [← hℓg x _ (hφr φ hφ x), ← hℓg x _ (hφr φ' hφ' x), this]
  -- the term
  set trm : (V → ℕ) → ℝ := fun f => (∏ x, ω x (f x)) * ∏ i, W i (f (u i)) (f (v i)) with htrm
  have htrmpos : ∀ f ∈ K.colorings L, 0 < trm f := by
    intro f hf
    have hf' := (SimpleGraph.mem_colorings_iff.mp hf).1
    exact mul_pos (Finset.prod_pos fun x _ => hω x _ (hf' x))
      (Finset.prod_pos fun i _ => hW i _ (hf' _) _ (hf' _))
  have hZ : ∑ φ ∈ cCols K k, trm (ψ φ) ≤ ∑ f ∈ K.colorings L, trm f := by
    rw [← Finset.sum_image hψinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun f hf _ => (htrmpos f hf).le
    intro f hf
    obtain ⟨φ, hφ, rfl⟩ := mem_image.mp hf
    exact hψmem φ hφ
  -- the constant law
  set P := coreP K k u v D A with hP
  have hcW : ∀ φ, 0 < coreW u v D A φ := coreW_pos hD hA
  have hcnt := fun i => pair_counts (K := K) hk u v D A i
  set E : ι → ℝ := fun i => pairM (K := K) k u v D A i 0 0 with hE
  set N : ι → ℝ := fun i => pairM (K := K) k u v D A i 0 1 with hN
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by have : (2 : ℝ) ≤ k := by exact_mod_cast hk
                                         linarith
  have hNpos : ∀ i, 0 < N i := by
    intro i
    have h := hNe i
    rw [(hcnt i).2.1] at h
    exact pos_of_mul_pos_right h (by positivity)
  have hEnn : ∀ i, 0 ≤ E i := fun i => Finset.sum_nonneg fun φ _ => (hcW φ).le
  have hPE : ∀ i, P = (k : ℝ) * E i + (k : ℝ) * ((k : ℝ) - 1) * N i := fun i => (hcnt i).2.2
  have hPnn : 0 ≤ P := Finset.sum_nonneg fun φ _ => (hcW φ).le
  rcases hPnn.eq_or_lt with hP0 | hPpos
  · rw [← hP0, zero_mul, zero_mul]
    exact Finset.sum_nonneg fun f hf => (htrmpos f hf).le
  have hcWpos : ∀ i a b, 0 < cW (D i) (A i) a b := fun i a b => by
    unfold cW; split_ifs; exacts [hD i, hA i]
  have hR : ∀ i, coreRatio K k u v D A i = E i / N i := by
    intro i
    have := (hNpos i).ne'
    rw [coreRatio, (hcnt i).1, (hcnt i).2.1]
    simp only [hE, hN]
    field_simp
  have hlA : ∀ i, lamA k (coreRatio K k u v D A i) = N i / P := by
    intro i
    have := (hNpos i).ne'
    have hP' := hPpos.ne'
    have key : (k : ℝ) * (E i / N i + k - 1) = ((k : ℝ) * E i + k * (k - 1) * N i) / N i := by
      field_simp
      ring
    rw [lamA, hR i, hPE i, key, one_div_div]
  have hRlA : ∀ i, coreRatio K k u v D A i * lamA k (coreRatio K k u v D A i) = E i / P := by
    intro i
    have := (hNpos i).ne'
    rw [hlA i, hR i]
    field_simp
  -- Gibbs' inequality with the constant law
  set p : (V → ℕ) → ℝ := fun φ => coreW u v D A φ / P with hp
  have hp0 : ∀ φ ∈ cCols K k, 0 ≤ p φ := fun φ _ => div_nonneg (hcW φ).le hPpos.le
  have hpsum : ∑ φ ∈ cCols K k, p φ = 1 := by
    simp only [hp]
    rw [← Finset.sum_div]
    exact div_self hPpos.ne'
  have hgib := gibbs (cCols K k) p (fun φ => trm (ψ φ)) hp0 hpsum
    (fun φ hφ _ => htrmpos _ (hψmem φ hφ)) (fun φ hφ => (htrmpos _ (hψmem φ hφ)).le)
  have hexp : ∀ φ ∈ cCols K k, p φ * Real.log (trm (ψ φ) / p φ) =
      ∑ x, p φ * Real.log (ω x (g x (φ x)))
      + ∑ i, p φ * Real.log (W i (g (u i) (φ (u i))) (g (v i) (φ (v i))))
      - ∑ i, p φ * Real.log (cW (D i) (A i) (φ (u i)) (φ (v i))) + p φ * Real.log P := by
    intro φ hφ
    have hm' := (SimpleGraph.mem_colorings_iff.mp (hψmem φ hφ)).1
    have h1 : ∀ x, 0 < ω x (g x (φ x)) := fun x => hω x _ (hm' x)
    have h2 : ∀ i, 0 < W i (g (u i) (φ (u i))) (g (v i) (φ (v i))) :=
      fun i => hW i _ (hm' _) _ (hm' _)
    rw [Real.log_div (htrmpos _ (hψmem φ hφ)).ne' (div_pos (hcW φ) hPpos).ne',
      Real.log_div (hcW φ).ne' hPpos.ne', htrm]
    simp only [hψ]
    rw [Real.log_mul (Finset.prod_pos fun x _ => h1 x).ne' (Finset.prod_pos fun i _ => h2 i).ne',
      Real.log_prod (fun x _ => (h1 x).ne'), Real.log_prod (fun i _ => (h2 i).ne'), coreW,
      Real.log_prod (fun i _ => (hcWpos i _ _).ne'), ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
    ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, hpsum, one_mul] at hgib
  simp only [Finset.sum_comm (s := cCols K k)] at hgib
  -- (a) the vertices
  have hva : ∀ x, ∑ φ ∈ cCols K k, p φ * Real.log (ω x (g x (φ x)))
      = Real.log (gmean (L x) (ω x)) := by
    intro x
    have h := vertexSum (K := K) (by omega : 1 ≤ k) u v D A x (fun a => Real.log (ω x (g x a)))
    have h2 := sum_transport_row (hℓ x) (fun a => Real.log (ω x (g x a)))
    rw [Finset.sum_congr rfl fun c hc => by rw [hgℓ x c hc]] at h2
    simp only [hp, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [h, ← h2, log_gmean, hL x, ← hP]
    field_simp
  -- (b) the strips
  have hea : ∀ i, ∑ φ ∈ cCols K k, p φ * Real.log (W i (g (u i) (φ (u i))) (g (v i) (φ (v i))))
      = ∑ c ∈ L (u i), ∑ d ∈ L (v i),
          lawT k (coreRatio K k u v D A i) (τ i) c d * Real.log (W i c d) := by
    intro i
    have h := pairSum0 (K := K) hk u v D A i
      (fun a b => Real.log (W i (g (u i) a) (g (v i) b)))
    have h2 := sum_transport (hℓ (u i)) (hℓ (v i)) (fun a b => (if b = a then E i else N i)
      * Real.log (W i (g (u i) a) (g (v i) b)))
    simp only [hp, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [h, ← h2, Finset.sum_div]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hτc, hℓτ⟩ := hτ i c hc
    have hiff : ℓ (v i) d = ℓ (u i) c ↔ d = τ i c := by
      rw [← hℓτ]; exact bijOn_eq_iff (hℓ (v i)) hd hτc
    rw [hgℓ _ c hc, hgℓ _ d hd, lawT]
    by_cases hdc : d = τ i c
    · rw [ite_eq_left (hiff.mpr hdc), ite_eq_left hdc, hRlA i]
      ring
    · rw [ite_eq_right (fun h => hdc (hiff.mp h)), ite_eq_right hdc, hlA i]
      ring
  -- (c) the constant strips
  have hca : ∀ i, ∑ φ ∈ cCols K k, p φ * Real.log (cW (D i) (A i) (φ (u i)) (φ (v i)))
      = (k : ℝ) * (coreRatio K k u v D A i * lamA k (coreRatio K k u v D A i)) * Real.log (D i)
        + (k : ℝ) * ((k : ℝ) - 1) * lamA k (coreRatio K k u v D A i) * Real.log (A i) := by
    intro i
    have h := pairSum (K := K) hk u v D A i (fun a b => Real.log (cW (D i) (A i) a b))
    simp only [hp, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [h, hRlA i, hlA i]
    have e1 : ∀ a ∈ range k, Real.log (cW (D i) (A i) a a) = Real.log (D i) := fun a _ => by
      rw [cW, ite_eq_left rfl]
    have e2 : ∀ a ∈ range k, ∑ b ∈ range k with b ≠ a, Real.log (cW (D i) (A i) a b)
        = ((k : ℝ) - 1) * Real.log (A i) := by
      intro a ha
      rw [Finset.sum_congr rfl fun b hb => by
        rw [cW, ite_eq_right (Ne.symm (mem_filter.mp hb).2)], Finset.sum_const, nsmul_eq_mul,
        card_ne_range ha]
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_const, Finset.sum_const,
      card_range, nsmul_eq_mul, nsmul_eq_mul]
    field_simp
    ring
  rw [Finset.sum_congr rfl fun x _ => hva x, Finset.sum_congr rfl fun i _ => hea i,
    Finset.sum_congr rfl fun i _ => hca i] at hgib
  -- the strip inequalities
  have hSIsum : ∑ i, ((k : ℝ) * (coreRatio K k u v D A i * lamA k (coreRatio K k u v D A i))
        * Real.log (D i)
        + (k : ℝ) * ((k : ℝ) - 1) * lamA k (coreRatio K k u v D A i) * Real.log (A i))
      + ∑ i, Real.log (γ i)
      ≤ ∑ i, ∑ c ∈ L (u i), ∑ d ∈ L (v i),
          lawT k (coreRatio K k u v D A i) (τ i) c d * Real.log (W i c d) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := hSI i
    unfold SI at h
    rw [sum_lawT_mul (fun c hc => mem_coe.mpr (hτ i c (mem_coe.mp hc)).1)]
    linarith
  -- conclude
  have hTpos : 0 < ∑ φ ∈ cCols K k, trm (ψ φ) := by
    obtain ⟨φ, hφ⟩ : (cCols K k).Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hP, coreP, hne, Finset.sum_empty] at hPpos
      exact lt_irrefl 0 hPpos
    exact Finset.sum_pos (fun φ hφ => htrmpos _ (hψmem φ hφ)) ⟨φ, hφ⟩
  have hLpos : 0 < P * (∏ x, gmean (L x) (ω x)) * ∏ i, γ i :=
    mul_pos (mul_pos hPpos (Finset.prod_pos fun x _ => gmean_pos _ _))
      (Finset.prod_pos fun i _ => hγ i)
  refine le_trans ?_ hZ
  rw [← Real.log_le_log_iff hLpos hTpos, Real.log_mul (mul_pos hPpos
    (Finset.prod_pos fun x _ => gmean_pos _ _)).ne' (Finset.prod_pos fun i _ => hγ i).ne',
    Real.log_mul hPpos.ne' (Finset.prod_pos fun x _ => gmean_pos _ _).ne',
    Real.log_prod (fun x _ => (gmean_pos _ _).ne'), Real.log_prod (fun i _ => (hγ i).ne')]
  linarith

end Core

end Outerplanar.Wecc
