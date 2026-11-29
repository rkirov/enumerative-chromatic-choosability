/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Pot

/-!
# The clique lemma

For lists `T 0, …, T (r - 1)` and positive weights `θ i` on `T i`, `cliqueZ T θ` is the weighted
number of proper list colourings of the complete graph on `Fin r`: the sum, over the injective
choices `h i ∈ T i`, of `∏ θ i (h i)`.

* `cliqueZ_ge` (**clique lemma** `U_r(m)`): if every list has `m` colours,
  `cliqueZ T θ ≥ (m)_r ∏ gmean (T i) (θ i)`, with `(m)_r` the falling factorial;
* `gmean_cliqueZ_erase_ge` (**rooted clique lemma** `L_r(k)`): if a root list `R` and every
  `T i` have `k` colours, the geometric mean over `c ∈ R` of `cliqueZ (T · ∖ {c}) θ` is at least
  `(k - 1)_r ∏ gmean (T i) (θ i)`;
* `cliqueWeight_ge`: the form used by the graph induction. A clique of `r` new vertices, each
  joined to one root, puts on the root the weight `cliqueWeight`; if the pair profiles on its
  edges dominate rank-one matrices (`HasPot`), its geometric mean is at least `(k - 1)_r` times
  the constants of the profiles times the geometric means of the vertex weights;
* `cliqueWeight_const`: for constant lists and ordinary edges, the weight is `(k - 1)_r`.

The proof is by induction on `r`, conditioning on the colour of the first vertex and
relabelling the other lists by bijections that fix the common colours (`exists_relabel`), so
that the averaging identity `gmean_gmean_erase` applies.

## Provenance

Paper proof: `ai_research_notes/K23_MINOR_FREE_EXPLORE_2026-11-29.md`, section "Proof of (L)"
(2026-11 AI research collaboration on this repository).

Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar

open Finset

/-! ### Geometric means -/

theorem gmean_const {F : Finset ℕ} (hF : F.Nonempty) {a : ℝ} (ha : 0 < a) :
    gmean F (fun _ => a) = a := by
  have hc : (F.card : ℝ) ≠ 0 := by exact_mod_cast hF.card_ne_zero
  rw [gmean]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul, Real.exp_log ha]

theorem gmean_const_mul {F : Finset ℕ} (hF : F.Nonempty) {a : ℝ} (ha : 0 < a) {v : ℕ → ℝ}
    (hv : ∀ c ∈ F, 0 < v c) : gmean F (fun c => a * v c) = a * gmean F v := by
  rw [gmean_mul (fun _ _ => ha) hv, gmean_const hF ha]

theorem gmean_prod {ι : Type} (s : Finset ι) {F : Finset ℕ} (g : ι → ℕ → ℝ)
    (hg : ∀ i ∈ s, ∀ c ∈ F, 0 < g i c) :
    gmean F (fun c => ∏ i ∈ s, g i c) = ∏ i ∈ s, gmean F (g i) := by
  unfold gmean
  rw [← Real.exp_sum]
  congr 1
  have h1 : ∀ c ∈ F, Real.log (∏ i ∈ s, g i c) = ∑ i ∈ s, Real.log (g i c) := fun c hc =>
    Real.log_prod fun i hi => (hg i hi c hc).ne'
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]

/-- **The averaging identity.** If `τ` maps `S` injectively into `T`, both of size `m ≥ 2`,
then every colour of `T` is omitted exactly once as `d` runs over `S`. -/
theorem gmean_gmean_erase {m : ℕ} (hm : 2 ≤ m) {S T : Finset ℕ} (hS : S.card = m)
    (hT : T.card = m) {τ : ℕ → ℕ} (hτ : ∀ d ∈ S, τ d ∈ T) (hinj : Set.InjOn τ S)
    (ω : ℕ → ℝ) : gmean S (fun d => gmean (T.erase (τ d)) ω) = gmean T ω := by
  have himg : S.image τ = T := Finset.eq_of_subset_of_card_le
    (fun e he => by obtain ⟨d, hd, rfl⟩ := mem_image.mp he; exact hτ d hd)
    (by rw [Finset.card_image_of_injOn hinj, hS, hT])
  have hsum : ∑ d ∈ S, Real.log (ω (τ d)) = ∑ e ∈ T, Real.log (ω e) := by
    rw [← himg, Finset.sum_image fun a ha b hb hab => hinj ha hb hab]
  have hcard : ∀ d ∈ S, ((T.erase (τ d)).card : ℝ) = (m : ℝ) - 1 := by
    intro d hd
    rw [Finset.card_erase_of_mem (hτ d hd), hT, Nat.cast_sub (by omega), Nat.cast_one]
  unfold gmean
  congr 1
  have h1 : ∀ d ∈ S, Real.log (Real.exp (((T.erase (τ d)).card : ℝ)⁻¹
        * ∑ e ∈ T.erase (τ d), Real.log (ω e)))
      = ((m : ℝ) - 1)⁻¹ * (∑ e ∈ T, Real.log (ω e) - Real.log (ω (τ d))) := by
    intro d hd
    rw [Real.log_exp, hcard d hd, Finset.sum_erase_eq_sub (hτ d hd)]
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum, hS, hT,
    Finset.sum_const, hS, nsmul_eq_mul]
  have hm1 : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hm0 : (m : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  field_simp

/-! ### Relabelling bijections -/

/-- For lists of the same size there is a bijection `τ : S → T` fixing `S ∩ T`. -/
theorem exists_relabel {S T : Finset ℕ} (h : S.card = T.card) :
    ∃ τ : ℕ → ℕ, (∀ d ∈ S, τ d ∈ T) ∧ Set.InjOn τ S ∧ ∀ d ∈ S, T.erase (τ d) ⊆ T.erase d := by
  have h1 := Finset.card_sdiff_add_card_inter S T
  have h2 := Finset.card_sdiff_add_card_inter T S
  rw [Finset.inter_comm] at h2
  have hc : Fintype.card {x // x ∈ S \ T} = Fintype.card {x // x ∈ T \ S} := by
    simp only [Fintype.card_coe]
    omega
  obtain ⟨e⟩ := Fintype.card_eq.mp hc
  refine ⟨fun d => if hd : d ∈ S \ T then (e ⟨d, hd⟩ : ℕ) else d, ?_, ?_, ?_⟩
  · intro d hd
    by_cases hdT : d ∈ S \ T
    · simp only [hdT, dite_true]
      exact (mem_sdiff.mp (e ⟨d, hdT⟩).2).1
    · simp only [hdT, dite_false]
      by_contra hn
      exact hdT (mem_sdiff.mpr ⟨hd, hn⟩)
  · intro d hd d' hd' hdd
    simp only at hdd
    by_cases h1 : d ∈ S \ T <;> by_cases h2 : d' ∈ S \ T
    · simp only [h1, h2, dite_true] at hdd
      have := e.injective (Subtype.ext hdd)
      exact congrArg Subtype.val this
    · simp only [h1, h2, dite_true, dite_false] at hdd
      have := (mem_sdiff.mp (e ⟨d, h1⟩).2).2
      rw [hdd] at this
      exact absurd hd' this
    · simp only [h1, h2, dite_true, dite_false] at hdd
      have := (mem_sdiff.mp (e ⟨d', h2⟩).2).2
      rw [← hdd] at this
      exact absurd hd this
    · simp only [h1, h2, dite_false] at hdd
      exact hdd
  · intro d hd
    by_cases hdT : d ∈ T
    · have : d ∉ S \ T := fun h' => (mem_sdiff.mp h').2 hdT
      simp only [this, dite_false, subset_refl]
    · rw [Finset.erase_eq_of_notMem hdT]
      exact Finset.erase_subset _ _

/-! ### The weighted count of colourings of a clique -/

/-- The weighted number of proper list colourings of the complete graph on `Fin r`. -/
noncomputable def cliqueZ {r : ℕ} (T : Fin r → Finset ℕ) (θ : Fin r → ℕ → ℝ) : ℝ :=
  ∑ h ∈ (Fintype.piFinset T).filter (fun h => Function.Injective h), ∏ i, θ i (h i)

theorem sum_piFinset_cons {r : ℕ} (T : Fin (r + 1) → Finset ℕ) (g : (Fin (r + 1) → ℕ) → ℝ) :
    ∑ h ∈ Fintype.piFinset T, g h
      = ∑ d ∈ T 0, ∑ t ∈ Fintype.piFinset (fun i => T i.succ), g (Fin.cons d t) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p => Fin.cons p.1 p.2) (fun h => (h 0, Fin.tail h)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d, t⟩ hp
    rw [mem_product] at hp
    rw [Fintype.mem_piFinset]
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hp.1
    · simpa using Fintype.mem_piFinset.mp hp.2 i
  · intro h hh
    rw [Fintype.mem_piFinset] at hh
    rw [mem_product, Fintype.mem_piFinset]
    exact ⟨hh 0, fun i => hh i.succ⟩
  · rintro ⟨d, t⟩ _
    simp
  · intro h _
    simp
  · intro p _
    rfl

theorem cliqueZ_zero (T : Fin 0 → Finset ℕ) (θ : Fin 0 → ℕ → ℝ) : cliqueZ T θ = 1 := by
  unfold cliqueZ
  have : (Fintype.piFinset T).filter (fun h => Function.Injective h) = {Fin.elim0} := by
    ext h
    simp only [mem_filter, Fintype.mem_piFinset, mem_singleton]
    constructor
    · intro _
      funext i
      exact i.elim0
    · rintro rfl
      exact ⟨fun i => i.elim0, fun i => i.elim0⟩
  rw [this, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty]

/-- **Conditioning on the colour of the first vertex.** -/
theorem cliqueZ_succ {r : ℕ} (T : Fin (r + 1) → Finset ℕ) (θ : Fin (r + 1) → ℕ → ℝ) :
    cliqueZ T θ = ∑ d ∈ T 0, θ 0 d
      * cliqueZ (fun i => (T i.succ).erase d) (fun i => θ i.succ) := by
  unfold cliqueZ
  rw [Finset.sum_filter, sum_piFinset_cons]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_filter, Finset.mul_sum]
  have hsub : (Fintype.piFinset fun i : Fin r => (T i.succ).erase d)
      ⊆ Fintype.piFinset fun i : Fin r => T i.succ := fun t ht =>
    Fintype.mem_piFinset.mpr fun i => Finset.mem_of_mem_erase (Fintype.mem_piFinset.mp ht i)
  have hzero : ∀ t ∈ Fintype.piFinset (fun i : Fin r => T i.succ),
      t ∉ (Fintype.piFinset fun i : Fin r => (T i.succ).erase d) →
      (if Function.Injective (Fin.cons d t : Fin (r + 1) → ℕ)
        then ∏ i, θ i ((Fin.cons d t : Fin (r + 1) → ℕ) i) else 0) = 0 := by
    intro t ht hnot
    have hd : d ∈ Set.range t := by
      by_contra hd
      apply hnot
      exact Fintype.mem_piFinset.mpr fun i => Finset.mem_erase.mpr
        ⟨fun h => hd ⟨i, h⟩, Fintype.mem_piFinset.mp ht i⟩
    rw [ite_eq_right]
    rw [Fin.cons_injective_iff]
    exact fun h => h.1 hd
  rw [← Finset.sum_subset hsub hzero]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hd : d ∉ Set.range t := by
    rintro ⟨i, hi⟩
    have := Fintype.mem_piFinset.mp ht i
    rw [hi] at this
    simp at this
  have hiff : Function.Injective (Fin.cons d t : Fin (r + 1) → ℕ) ↔ Function.Injective t := by
    rw [Fin.cons_injective_iff]
    exact ⟨fun h => h.2, fun h => ⟨hd, h⟩⟩
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  by_cases hinj : Function.Injective t
  · rw [ite_eq_left (hiff.mpr hinj), ite_eq_left hinj]
  · rw [ite_eq_right (fun h => hinj (hiff.mp h)), ite_eq_right hinj, mul_zero]

theorem cliqueZ_nonneg {r : ℕ} (T : Fin r → Finset ℕ) {θ : Fin r → ℕ → ℝ}
    (hθ : ∀ i, ∀ c ∈ T i, 0 ≤ θ i c) : 0 ≤ cliqueZ T θ := by
  unfold cliqueZ
  refine Finset.sum_nonneg fun h hh => Finset.prod_nonneg fun i _ => ?_
  exact hθ i _ (Fintype.mem_piFinset.mp (mem_filter.mp hh).1 i)

/-- Shrinking the lists can only lower the count. -/
theorem cliqueZ_mono {r : ℕ} {T T' : Fin r → Finset ℕ} (hTT : ∀ i, T' i ⊆ T i)
    {θ : Fin r → ℕ → ℝ} (hθ : ∀ i, ∀ c ∈ T i, 0 ≤ θ i c) : cliqueZ T' θ ≤ cliqueZ T θ := by
  unfold cliqueZ
  refine Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ (Fintype.piFinset_subset _ _ hTT)) fun h hh _ => ?_
  exact Finset.prod_nonneg fun i _ => hθ i _ (Fintype.mem_piFinset.mp (mem_filter.mp hh).1 i)

/-- With one list of `m` colours for every vertex and unit weights, the count is `(m)_r`. -/
theorem cliqueZ_const (r : ℕ) (U : Finset ℕ) :
    cliqueZ (fun _ : Fin r => U) (fun _ _ => 1) = (U.card.descFactorial r : ℝ) := by
  induction r generalizing U with
  | zero => rw [cliqueZ_zero, Nat.descFactorial_zero, Nat.cast_one]
  | succ r ih =>
    rw [cliqueZ_succ]
    have h1 : ∀ d ∈ U, (1 : ℝ) * cliqueZ (fun _ : Fin r => U.erase d) (fun _ _ => 1)
        = ((U.card - 1).descFactorial r : ℝ) := by
      intro d hd
      rw [one_mul, ih, Finset.card_erase_of_mem hd]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos U.card with h0 | hpos
    · rw [h0]; simp
    · obtain ⟨n, hn⟩ : ∃ n, U.card = n + 1 := ⟨U.card - 1, by omega⟩
      rw [hn, Nat.succ_descFactorial_succ, Nat.add_sub_cancel, Nat.cast_mul]

/-- The count with the colour `c` removed from every list, as a sum over the full lists. -/
theorem cliqueZ_erase_eq {r : ℕ} (T : Fin r → Finset ℕ) (θ : Fin r → ℕ → ℝ) (c : ℕ) :
    cliqueZ (fun i => (T i).erase c) θ = ∑ h ∈ Fintype.piFinset T,
      if Function.Injective h ∧ ∀ i, h i ≠ c then ∏ i, θ i (h i) else 0 := by
  unfold cliqueZ
  rw [Finset.sum_filter]
  have hsub : (Fintype.piFinset fun i => (T i).erase c) ⊆ Fintype.piFinset T := fun t ht =>
    Fintype.mem_piFinset.mpr fun i => Finset.mem_of_mem_erase (Fintype.mem_piFinset.mp ht i)
  have hzero : ∀ t ∈ Fintype.piFinset T, t ∉ (Fintype.piFinset fun i => (T i).erase c) →
      (if Function.Injective t ∧ ∀ i, t i ≠ c then ∏ i, θ i (t i) else 0) = 0 := by
    intro t ht hnot
    rw [ite_eq_right]
    rintro ⟨-, hc⟩
    exact hnot (Fintype.mem_piFinset.mpr fun i => Finset.mem_erase.mpr
      ⟨hc i, Fintype.mem_piFinset.mp ht i⟩)
  rw [← Finset.sum_subset hsub hzero]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hc : ∀ i, t i ≠ c := fun i => Finset.ne_of_mem_erase (Fintype.mem_piFinset.mp ht i)
  by_cases hinj : Function.Injective t
  · rw [ite_eq_left hinj, ite_eq_left ⟨hinj, hc⟩]
  · rw [ite_eq_right hinj, ite_eq_right fun h => hinj h.1]

/-! ### The clique lemma -/

/-- **Clique lemma `U_r(m)`.** If every list has `m` colours, the weighted count of proper
colourings of the clique is at least `(m)_r` times the product of the geometric means. -/
theorem cliqueZ_ge {r m : ℕ} (T : Fin r → Finset ℕ) (hT : ∀ i, (T i).card = m)
    (θ : Fin r → ℕ → ℝ) (hθ : ∀ i, ∀ c ∈ T i, 0 < θ i c) :
    (m.descFactorial r : ℝ) * ∏ i, gmean (T i) (θ i) ≤ cliqueZ T θ := by
  induction r generalizing m with
  | zero => rw [cliqueZ_zero, Nat.descFactorial_zero, Nat.cast_one, Finset.univ_eq_empty,
      Finset.prod_empty, one_mul]
  | succ r ih =>
    by_cases hm : r + 1 ≤ m
    swap
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, zero_mul]
      exact cliqueZ_nonneg T fun i c hc => (hθ i c hc).le
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    -- relabelling bijections from the first list to the others
    have hrel : ∀ i : Fin r, ∃ τ : ℕ → ℕ, (∀ d ∈ T 0, τ d ∈ T i.succ) ∧ Set.InjOn τ (T 0) ∧
        ∀ d ∈ T 0, (T i.succ).erase (τ d) ⊆ (T i.succ).erase d := fun i =>
      exists_relabel (by rw [hT 0, hT i.succ])
    choose τ hτT hτinj hτsub using hrel
    have hT0 : (T 0).Nonempty := by rw [← Finset.card_pos, hT 0]; omega
    have hcard : ∀ d ∈ T 0, ∀ i : Fin r, ((T i.succ).erase (τ i d)).card = n := by
      intro d hd i
      rw [Finset.card_erase_of_mem (hτT i d hd), hT i.succ, Nat.add_sub_cancel]
    have hθs : ∀ d ∈ T 0, ∀ i : Fin r, ∀ c ∈ (T i.succ).erase (τ i d), 0 < θ i.succ c :=
      fun d _ i c hc => hθ i.succ c (Finset.mem_of_mem_erase hc)
    have hD : (0 : ℝ) < (n.descFactorial r : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
    -- the lower bound for each colour of the first vertex
    have hlow : ∀ d ∈ T 0, θ 0 d * ((n.descFactorial r : ℝ)
          * ∏ i : Fin r, gmean ((T i.succ).erase (τ i d)) (θ i.succ))
        ≤ θ 0 d * cliqueZ (fun i => (T i.succ).erase d) (fun i => θ i.succ) := by
      intro d hd
      refine mul_le_mul_of_nonneg_left ?_ (hθ 0 d hd).le
      refine le_trans (ih (fun i => (T i.succ).erase (τ i d)) (hcard d hd)
        (fun i => θ i.succ) (hθs d hd)) ?_
      exact cliqueZ_mono (fun i => hτsub i d hd) fun i c hc =>
        (hθ i.succ c (Finset.mem_of_mem_erase hc)).le
    have hpos : ∀ d ∈ T 0, 0 < θ 0 d * ((n.descFactorial r : ℝ)
          * ∏ i : Fin r, gmean ((T i.succ).erase (τ i d)) (θ i.succ)) := fun d hd =>
      mul_pos (hθ 0 d hd) (mul_pos hD (Finset.prod_pos fun i _ => gmean_pos _ _))
    have hamgm := card_mul_gmean_le_sum hT0 hpos
    rw [hT 0] at hamgm
    -- the geometric mean of the lower bound
    have hg : gmean (T 0) (fun d => θ 0 d * ((n.descFactorial r : ℝ)
          * ∏ i : Fin r, gmean ((T i.succ).erase (τ i d)) (θ i.succ)))
        = gmean (T 0) (θ 0) * ((n.descFactorial r : ℝ) * ∏ i : Fin r, gmean (T i.succ)
          (θ i.succ)) := by
      rw [gmean_mul (hθ 0) fun d _ => mul_pos hD (Finset.prod_pos fun i _ => gmean_pos _ _),
        gmean_const_mul hT0 hD fun d _ => Finset.prod_pos fun i _ => gmean_pos _ _,
        gmean_prod _ _ fun i _ d _ => gmean_pos _ _]
      congr 2
      refine Finset.prod_congr rfl fun i _ => ?_
      exact gmean_gmean_erase (m := n + 1) (by have := i.isLt; omega) (hT 0) (hT i.succ)
        (hτT i) (hτinj i) (θ i.succ)
    rw [hg] at hamgm
    rw [cliqueZ_succ, Nat.succ_descFactorial_succ, Fin.prod_univ_succ]
    refine le_trans ?_ (hamgm.trans (Finset.sum_le_sum hlow))
    push_cast
    apply le_of_eq
    ring

/-- The count after removing the colour `c` dominates the count after removing a relabelled
colour, which the clique lemma bounds. -/
theorem cliqueZ_erase_ge {r k : ℕ} {R : Finset ℕ} (T : Fin r → Finset ℕ)
    (hT : ∀ i, (T i).card = k) {τ : Fin r → ℕ → ℕ} (hτT : ∀ i, ∀ c ∈ R, τ i c ∈ T i)
    (hτsub : ∀ i, ∀ c ∈ R, (T i).erase (τ i c) ⊆ (T i).erase c) (θ : Fin r → ℕ → ℝ)
    (hθ : ∀ i, ∀ c ∈ T i, 0 < θ i c) {c : ℕ} (hc : c ∈ R) :
    ((k - 1).descFactorial r : ℝ) * ∏ i, gmean ((T i).erase (τ i c)) (θ i)
      ≤ cliqueZ (fun i => (T i).erase c) θ := by
  refine le_trans (cliqueZ_ge (fun i => (T i).erase (τ i c)) (fun i => ?_) θ
    fun i d hd => hθ i d (Finset.mem_of_mem_erase hd)) ?_
  · rw [Finset.card_erase_of_mem (hτT i c hc), hT i]
  · exact cliqueZ_mono (fun i => hτsub i c hc) fun i d hd =>
      (hθ i d (Finset.mem_of_mem_erase hd)).le

/-- With at least `r + 1` colours, every list stays large enough after removing a colour. -/
theorem cliqueZ_erase_pos {r k : ℕ} (hr : r + 1 ≤ k) (T : Fin r → Finset ℕ)
    (hT : ∀ i, (T i).card = k) (θ : Fin r → ℕ → ℝ) (hθ : ∀ i, ∀ c ∈ T i, 0 < θ i c) (c : ℕ) :
    0 < cliqueZ (fun i => (T i).erase c) θ := by
  have hrel : ∀ i, ∃ e ∈ T i, (T i).erase e ⊆ (T i).erase c := by
    intro i
    by_cases hci : c ∈ T i
    · exact ⟨c, hci, subset_refl _⟩
    · obtain ⟨e, he⟩ : (T i).Nonempty := by rw [← Finset.card_pos, hT i]; omega
      exact ⟨e, he, by rw [Finset.erase_eq_of_notMem hci]; exact Finset.erase_subset _ _⟩
  choose e he hesub using hrel
  have hD : (0 : ℝ) < ((k - 1).descFactorial r : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
  refine lt_of_lt_of_le (mul_pos hD (Finset.prod_pos fun i _ => gmean_pos _ _))
    (cliqueZ_erase_ge (R := {c}) (τ := fun i _ => e i) T hT (fun i _ _ => he i)
      (fun i c' hc' => by rw [Finset.mem_singleton.mp hc']; exact hesub i) θ hθ
      (Finset.mem_singleton_self c))

/-- **Rooted clique lemma `L_r(k)`.** -/
theorem gmean_cliqueZ_erase_ge {r k : ℕ} (hk : 2 ≤ k) {R : Finset ℕ} (hR : R.card = k)
    (T : Fin r → Finset ℕ) (hT : ∀ i, (T i).card = k) (θ : Fin r → ℕ → ℝ)
    (hθ : ∀ i, ∀ c ∈ T i, 0 < θ i c) :
    ((k - 1).descFactorial r : ℝ) * ∏ i, gmean (T i) (θ i)
      ≤ gmean R (fun c => cliqueZ (fun i => (T i).erase c) θ) := by
  by_cases hr : r + 1 ≤ k
  swap
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, zero_mul]
    exact (gmean_pos _ _).le
  have hrel : ∀ i, ∃ τ : ℕ → ℕ, (∀ d ∈ R, τ d ∈ T i) ∧ Set.InjOn τ R ∧
      ∀ d ∈ R, (T i).erase (τ d) ⊆ (T i).erase d := fun i =>
    exists_relabel (by rw [hR, hT i])
  choose τ hτT hτinj hτsub using hrel
  have hRne : R.Nonempty := by rw [← Finset.card_pos, hR]; omega
  have hD : (0 : ℝ) < ((k - 1).descFactorial r : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
  have hlowpos : ∀ c ∈ R, 0 < ((k - 1).descFactorial r : ℝ)
      * ∏ i, gmean ((T i).erase (τ i c)) (θ i) := fun c _ =>
    mul_pos hD (Finset.prod_pos fun i _ => gmean_pos _ _)
  have h1 := gmean_mono hlowpos fun c hc => cliqueZ_erase_ge T hT hτT hτsub θ hθ hc
  rw [gmean_const_mul hRne hD fun c _ => Finset.prod_pos fun i _ => gmean_pos _ _,
    gmean_prod _ _ fun i _ c _ => gmean_pos _ _] at h1
  refine le_of_eq_of_le ?_ h1
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (gmean_gmean_erase hk hR (hT i) (hτT i) (hτinj i) (θ i)).symm

/-! ### The weight a hanging clique puts on its root -/

/-- The weight that a clique of `r` new vertices, each joined to a root coloured `c`, puts on
the root: `ω j` are the vertex weights, `P j c d` the profile of the edge from the root to the
vertex `j`, and `Q j j'` the profile of the ordered pair `(j, j')`. -/
noncomputable def cliqueWeight {r : ℕ} (T : Fin r → Finset ℕ) (ω : Fin r → ℕ → ℝ)
    (P : Fin r → ℕ → ℕ → ℝ) (Q : Fin r → Fin r → ℕ → ℕ → ℝ) (c : ℕ) : ℝ :=
  ∑ h ∈ Fintype.piFinset T, (∏ j, ω j (h j)) *
    ((∏ j, P j c (h j)) * ∏ j, ∏ j', if j ≠ j' then Q j j' (h j) (h j') else 1)

/-- Rank-one domination of the profiles of a hanging clique reduces to vertex weights. -/
theorem clique_dom {r : ℕ} {R : Finset ℕ} {T : Fin r → Finset ℕ} {P : Fin r → ℕ → ℕ → ℝ}
    {Q : Fin r → Fin r → ℕ → ℕ → ℝ} {B : Fin r → ℝ} {C : Fin r → Fin r → ℝ}
    (hB : ∀ j, 0 ≤ B j) (hC : ∀ j j', 0 ≤ C j j')
    (hP : ∀ j, HasPot R (T j) (P j) (B j))
    (hQ : ∀ j j', j ≠ j' → HasPot (T j) (T j') (Q j j') (C j j')) :
    ∃ (α : ℕ → ℝ) (β : Fin r → ℕ → ℝ), (∀ c ∈ R, 0 < α c) ∧ (∀ j, ∀ d ∈ T j, 0 < β j d) ∧
      ∏ c ∈ R, α c = 1 ∧ (∀ j, ∏ d ∈ T j, β j d = 1) ∧
      ∀ c ∈ R, ∀ h ∈ Fintype.piFinset T, Function.Injective h → (∀ j, h j ≠ c) →
        (∏ j, B j) * (∏ j, ∏ j', if j ≠ j' then C j j' else 1) * (α c * ∏ j, β j (h j))
          ≤ (∏ j, P j c (h j)) * ∏ j, ∏ j', if j ≠ j' then Q j j' (h j) (h j') else 1 := by
  choose a b ha hb hpa hpb hW using hP
  have hQ' : ∀ j j', ∃ a' b' : ℕ → ℝ, (∀ c ∈ T j, 0 < a' c) ∧ (∀ d ∈ T j', 0 < b' d) ∧
      ∏ c ∈ T j, a' c = 1 ∧ ∏ d ∈ T j', b' d = 1 ∧ ∀ c ∈ T j, ∀ d ∈ T j', (j ≠ j' → c ≠ d) →
        (if j ≠ j' then C j j' else 1) * (a' c * b' d)
          ≤ if j ≠ j' then Q j j' c d else 1 := by
    intro j j'
    by_cases hjj : j ≠ j'
    · obtain ⟨a', b', ha', hb', hpa', hpb', hW'⟩ := hQ j j' hjj
      exact ⟨a', b', ha', hb', hpa', hpb', fun c hc d hd hcd => by
        simp only [hjj, ite_true, ne_eq, not_false_eq_true]
        exact hW' c hc d hd (hcd hjj)⟩
    · refine ⟨fun _ => 1, fun _ => 1, fun _ _ => one_pos, fun _ _ => one_pos, by simp, by simp,
        fun c _ d _ _ => ?_⟩
      simp only [hjj, ite_false]
      norm_num
  choose a' b' ha' hb' hpa' hpb' hW' using hQ'
  refine ⟨fun c => ∏ j, a j c, fun j d => b j d * ((∏ j', a' j j' d) * ∏ j', b' j' j d),
    fun c hc => Finset.prod_pos fun j _ => ha j c hc,
    fun j d hd => mul_pos (hb j d hd) (mul_pos (Finset.prod_pos fun j' _ => ha' j j' d hd)
      (Finset.prod_pos fun j' _ => hb' j' j d hd)), ?_, ?_, ?_⟩
  · rw [Finset.prod_comm]
    exact Finset.prod_eq_one fun j _ => hpa j
  · intro j
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hpb j, Finset.prod_comm,
      Finset.prod_comm (s := T j)]
    rw [Finset.prod_eq_one fun j' _ => hpa' j j', Finset.prod_eq_one fun j' _ => hpb' j' j]
    ring
  · intro c hc h hh hinj hhc
    have hhT := Fintype.mem_piFinset.mp hh
    have e1 : (∏ j, B j) * (∏ j, ∏ j', if j ≠ j' then C j j' else 1)
          * ((∏ j, a j c) * ∏ j, b j (h j) * ((∏ j', a' j j' (h j)) * ∏ j', b' j' j (h j)))
        = (∏ j, B j * (a j c * b j (h j)))
          * ∏ j, ∏ j', (if j ≠ j' then C j j' else 1) * (a' j j' (h j) * b' j j' (h j')) := by
      simp only [Finset.prod_mul_distrib]
      rw [Finset.prod_comm (f := fun j j' => b' j' j (h j))]
      ring
    rw [e1]
    refine mul_le_mul (Finset.prod_le_prod₀ (fun j _ => ?_) fun j _ => ?_)
      (Finset.prod_le_prod₀ (fun j _ => Finset.prod_nonneg fun j' _ => ?_)
        fun j _ => Finset.prod_le_prod₀ (fun j' _ => ?_) fun j' _ => ?_)
      (Finset.prod_nonneg fun j _ => Finset.prod_nonneg fun j' _ => ?_)
      (Finset.prod_nonneg fun j _ => ?_)
    · exact mul_nonneg (hB j) (mul_pos (ha j c hc) (hb j _ (hhT j))).le
    · exact hW j c hc (h j) (hhT j) (Ne.symm (hhc j))
    · refine mul_nonneg ?_ (mul_pos (ha' j j' _ (hhT j)) (hb' j j' _ (hhT j'))).le
      split_ifs <;> [exact hC j j'; exact zero_le_one]
    · refine mul_nonneg ?_ (mul_pos (ha' j j' _ (hhT j)) (hb' j j' _ (hhT j'))).le
      split_ifs <;> [exact hC j j'; exact zero_le_one]
    · exact hW' j j' (h j) (hhT j) (h j') (hhT j') fun hjj e => hjj (hinj e)
    · refine mul_nonneg ?_ (mul_pos (ha' j j' _ (hhT j)) (hb' j j' _ (hhT j'))).le
      split_ifs <;> [exact hC j j'; exact zero_le_one]
    · exact (mul_nonneg (hB j) (mul_pos (ha j c hc) (hb j _ (hhT j))).le).trans
        (hW j c hc (h j) (hhT j) (Ne.symm (hhc j)))

/-- **A hanging clique acts as a vertex weight on its root.** Its geometric mean is at least
`(k - 1)_r` times the constants of the profiles times the geometric means of the weights of the
clique, and it is positive when there are more colours than clique vertices. -/
theorem cliqueWeight_ge {r k : ℕ} (hk : 2 ≤ k) (hr : r + 1 ≤ k) {R : Finset ℕ}
    (hR : R.card = k) {T : Fin r → Finset ℕ} (hT : ∀ j, (T j).card = k)
    {ω : Fin r → ℕ → ℝ} (hω : ∀ j, ∀ d ∈ T j, 0 < ω j d)
    {P : Fin r → ℕ → ℕ → ℝ} {Q : Fin r → Fin r → ℕ → ℕ → ℝ}
    (hP0 : ∀ j c d, 0 ≤ P j c d) (hQ0 : ∀ j j' c d, 0 ≤ Q j j' c d)
    {B : Fin r → ℝ} {C : Fin r → Fin r → ℝ} (hB : ∀ j, 0 < B j) (hC : ∀ j j', 0 < C j j')
    (hP : ∀ j, HasPot R (T j) (P j) (B j))
    (hQ : ∀ j j', j ≠ j' → HasPot (T j) (T j') (Q j j') (C j j')) :
    (∀ c ∈ R, 0 < cliqueWeight T ω P Q c) ∧
      ((k - 1).descFactorial r : ℝ) * (∏ j, B j) * (∏ j, ∏ j', if j ≠ j' then C j j' else 1)
        * ∏ j, gmean (T j) (ω j) ≤ gmean R (cliqueWeight T ω P Q) := by
  obtain ⟨α, β, hα, hβ, hpα, hpβ, hdom⟩ := clique_dom (fun j => (hB j).le)
    (fun j j' => (hC j j').le) hP hQ
  set K := (∏ j, B j) * (∏ j, ∏ j', if j ≠ j' then C j j' else 1) with hK
  have hKpos : 0 < K := mul_pos (Finset.prod_pos fun j _ => hB j)
    (Finset.prod_pos fun j _ => Finset.prod_pos fun j' _ => by
      split_ifs <;> [exact hC j j'; exact one_pos])
  set θ : Fin r → ℕ → ℝ := fun j d => β j d * ω j d with hθdef
  have hθ : ∀ j, ∀ d ∈ T j, 0 < θ j d := fun j d hd => mul_pos (hβ j d hd) (hω j d hd)
  -- the lower bound for each colour of the root
  have hlow : ∀ c ∈ R, K * α c * cliqueZ (fun j => (T j).erase c) θ
      ≤ cliqueWeight T ω P Q c := by
    intro c hc
    rw [cliqueZ_erase_eq, Finset.mul_sum]
    unfold cliqueWeight
    refine Finset.sum_le_sum fun h hh => ?_
    have hhT := Fintype.mem_piFinset.mp hh
    have hωh : 0 ≤ ∏ j, ω j (h j) := Finset.prod_nonneg fun j _ => (hω j _ (hhT j)).le
    split_ifs with hcond
    · have := hdom c hc h hh hcond.1 hcond.2
      calc K * α c * ∏ j, θ j (h j)
          = (∏ j, ω j (h j)) * (K * (α c * ∏ j, β j (h j))) := by
            simp only [hθdef, Finset.prod_mul_distrib]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this hωh
    · rw [mul_zero]
      refine mul_nonneg hωh (mul_nonneg (Finset.prod_nonneg fun j _ => hP0 _ _ _)
        (Finset.prod_nonneg fun j _ => Finset.prod_nonneg fun j' _ => ?_))
      split_ifs <;> [exact hQ0 _ _ _ _; exact zero_le_one]
  have hlowpos : ∀ c ∈ R, 0 < K * α c * cliqueZ (fun j => (T j).erase c) θ := fun c hc =>
    mul_pos (mul_pos hKpos (hα c hc)) (cliqueZ_erase_pos hr T hT θ hθ c)
  refine ⟨fun c hc => (hlowpos c hc).trans_le (hlow c hc), ?_⟩
  have hRne : R.Nonempty := by rw [← Finset.card_pos, hR]; omega
  have h1 := gmean_mono hlowpos hlow
  rw [gmean_mul (fun c hc => mul_pos hKpos (hα c hc)) fun c _ => cliqueZ_erase_pos hr T hT θ hθ c,
    gmean_const_mul hRne hKpos hα, gmean_eq_one hα hpα, mul_one] at h1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (gmean_cliqueZ_erase_ge hk hR T hT θ hθ)
    hKpos.le |>.trans h1)
  have hg : ∀ j ∈ (univ : Finset (Fin r)), gmean (T j) (θ j) = gmean (T j) (ω j) := by
    intro j _
    rw [hθdef]
    simp only
    rw [gmean_mul (hβ j) (hω j), gmean_eq_one (hβ j) (hpβ j), one_mul]
  rw [Finset.prod_congr rfl hg]
  apply le_of_eq
  ring

/-- For constant lists `range k` and ordinary edges, a hanging clique puts the weight `(k - 1)_r`
on every colour of its root. -/
theorem cliqueWeight_const {r k : ℕ} {c : ℕ} (hc : c ∈ range k) :
    cliqueWeight (fun _ : Fin r => range k) (fun _ _ => 1)
      (fun _ c d => (if c ≠ d then (1 : ℝ) else 0) * (if d ≠ c then 1 else 0))
      (fun _ _ c d => if c ≠ d then 1 else 0) c = ((k - 1).descFactorial r : ℝ) := by
  have h := cliqueZ_const r ((range k).erase c)
  rw [Finset.card_erase_of_mem hc, Finset.card_range,
    cliqueZ_erase_eq (fun _ : Fin r => range k)] at h
  rw [← h]
  unfold cliqueWeight
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.prod_const_one, one_mul]
  by_cases hcond : Function.Injective f ∧ ∀ i, f i ≠ c
  · rw [ite_eq_left hcond]
    obtain ⟨hinj, hfc⟩ := hcond
    rw [Finset.prod_eq_one fun j _ => by simp [hfc j, Ne.symm (hfc j)], one_mul]
    refine Finset.prod_eq_one fun j _ => Finset.prod_eq_one fun j' _ => ?_
    by_cases hjj : j = j'
    · simp [hjj]
    · have hf : f j ≠ f j' := fun e => hjj (hinj e)
      simp [hjj, hf]
  · rw [ite_eq_right hcond]
    rcases not_and_or.mp hcond with hn | hn
    · obtain ⟨j, j', he, hjj⟩ : ∃ j j', f j = f j' ∧ j ≠ j' := by
        by_contra hne
        push Not at hne
        exact hn fun j j' he => hne j j' he
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j)
        (Finset.prod_eq_zero (Finset.mem_univ j') ?_))
      simp [hjj, he]
    · push Not at hn
      obtain ⟨j, hj⟩ := hn
      refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ j) ?_) _
      simp [hj]

end Outerplanar
