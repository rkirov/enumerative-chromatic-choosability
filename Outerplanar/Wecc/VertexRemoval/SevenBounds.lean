/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.VertexRemoval.Main
import Outerplanar.Wecc.VertexRemoval.SevenScalar

/-!
# Removing a vertex of degree three at seven colours: bounds for the weights

The marginals are at most `1 / 6.9999` here (`Near`).

* `Near.weight_ge`: the weights at `z` are at least `0.0524`;
* `Near.mass`: a restricted law on the colours of two adjacent neighbours of `z` that bounds the
  largest weight at `z`;
* `Near.weight_zero`, `Near.exists_row`: the resulting bounds, which depend on the number of colours of
  `z` that are missing at the two neighbours.

See `Outerplanar/Wecc/VertexRemovalSeven.md`, §1. The proof is by Codex; formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.VertexRemoval.Seven

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {z : V}
  {L : V → Finset ℕ} {ω : V → ℕ → ℝ}

/-- Normalised, nearly critical weights for lists of seven colours. -/
structure Near (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ) (ω : V → ℕ → ℝ) :
    Prop where
  card : ∀ v, (L v).card = 7
  pos : ∀ v, ∀ c ∈ L v, 0 < ω v c
  one : ∀ v, ∑ c ∈ L v, ω v c = 1
  Z_pos : 0 < wZ G L ω
  marg : ∀ v, ∀ c ∈ L v, 6.9999 * Zm G L ω v c ≤ wZ G L ω

theorem Near.br_pos (h : Near G L ω) (z : V) : 0 < br G L ω z (free G L ω z) := by
  rw [br_free G h.card]
  have := h.Z_pos
  positivity

theorem card_block (z : V) (c : ℕ) :
    (#{i ∈ G.neighborFinset z | c ∈ L i} : ℝ) ≤ G.degree z := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact_mod_cast Finset.card_filter_le _ _

theorem Near.weight_le (h : Near G L ω) {v : V} (hd : G.degree v ≤ 3) {c : ℕ} (hc : c ∈ L v) :
    ω v c ≤ 0.25001 := by
  have h1 := weight_mul_le (by norm_num) h.card h.pos (h.one v) h.Z_pos h.marg hc
  have h2 : (#{i ∈ G.neighborFinset v | c ∈ L i} : ℝ) ≤ 3 :=
    (card_block v c).trans (by exact_mod_cast hd)
  have h3 := mul_le_mul_of_nonneg_left (by linarith : (3.9999 : ℝ) ≤ 6.9999 -
    #{i ∈ G.neighborFinset v | c ∈ L i}) (h.pos v c hc).le
  linarith

theorem Near.ph_le (h : Near G L ω) (hd : G.degree z ≤ 3) (c : ℕ) : ph L ω z c ≤ 0.25001 := by
  unfold ph; split_ifs with hc
  exacts [h.weight_le hd hc, by norm_num]

theorem degree_light {j : V} (hj : G.Adj z j) (hd : (del G z).degree j ≤ 2) : G.degree j ≤ 3 := by
  have : G.neighborFinset j ⊆ insert z ((del G z).neighborFinset j) := fun i hi => by
    rw [mem_insert, SimpleGraph.mem_neighborFinset]
    by_cases h : i = z
    · exact Or.inl h
    · exact Or.inr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mp hi, hj.ne', h⟩
  have := (Finset.card_le_card this).trans (Finset.card_insert_le _ _)
  rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at this
  omega

/-- At a light end a colour that is missing at `z` can be blocked by two neighbours only. -/
theorem Near.light_le (h : Near G L ω) {j : V} (hd : (del G z).degree j ≤ 2)
    {c : ℕ} (hc : c ∈ L j) (hcz : c ∉ L z) : ω j c ≤ 0.20001 := by
  have h1 := weight_mul_le (by norm_num) h.card h.pos (h.one j) h.Z_pos h.marg hc
  have h2 : (#{i ∈ G.neighborFinset j | c ∈ L i} : ℝ) ≤ 2 := by
    refine le_trans ?_ (by exact_mod_cast hd : ((del G z).degree j : ℝ) ≤ 2)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Nat.cast_le.mpr (Finset.card_le_card fun i hi => ?_)
    obtain ⟨hi, hci⟩ := Finset.mem_filter.mp hi
    have hi := (SimpleGraph.mem_neighborFinset _ _ _).mp hi
    refine (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨hi, ?_, ?_⟩
    · by_contra e; subst e; exact hcz hc
    · rintro rfl; exact hcz hci
  have h3 := mul_le_mul_of_nonneg_left (by linarith : (4.9999 : ℝ) ≤ 6.9999 -
    #{i ∈ G.neighborFinset j | c ∈ L i}) (h.pos j c hc).le
  linarith

/-- The bracket of the weight at the colour of a neighbour. -/
theorem br_ph (F : (V → ℕ) → ℝ) (i : V) :
    br G L ω z (fun f => F f * ph L ω z (f i))
      = ∑ c ∈ L z, ω z c * br G L ω z (fun f => F f * if f i = c then 1 else 0) := by
  simp only [← br_mul]
  rw [← br_sum]
  unfold br
  refine Finset.sum_congr rfl fun f _ => ?_
  congr 1
  dsimp only
  unfold ph
  rw [Finset.sum_congr rfl fun c _ => show ω z c * (F f * if f i = c then 1 else 0)
    = if f i = c then F f * ω z c else 0 by split_ifs <;> ring, Finset.sum_ite_eq]
  split_ifs <;> simp

theorem free_ge (hω : ∀ v, ∀ c ∈ L v, 0 < ω v c) (hz : ∑ c ∈ L z, ω z c = 1) (f : V → ℕ) :
    1 - ∑ i ∈ G.neighborFinset z, ph L ω z (f i) ≤ free G L ω z f := by
  rw [free_eq hz]
  have : ∑ c ∈ nbc G z f, ph L ω z c ≤ ∑ i ∈ G.neighborFinset z, ph L ω z (f i) :=
    Finset.sum_image_le_of_nonneg fun c _ => ph_nonneg hω c
  linarith

/-- **The weights at `z` are not small.** -/
theorem Near.weight_ge (h : Near G L ω) (hd : G.degree z ≤ 3) {c : ℕ} (hc : c ∈ L z) :
    0.0524 ≤ ω z c := by
  set B := br G L ω z (free G L ω z) with hB
  have hB0 : 0 < B := h.br_pos z
  set I : ℕ → ℝ := fun c => br G L ω z (fun f => if c ∈ nbc G z f then 0 else 1) with hI
  have hdr : (G.degree z : ℝ) ≤ 3 := by exact_mod_cast hd
  -- the colours of `z` share the total mass
  have h1 : ∑ c ∈ L z, ω z c * I c = B := by
    simp only [hI, ← br_mul]
    rw [← br_sum, hB]
    unfold br free
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sdiff_eq_filter, Finset.sum_filter]
    congr 1
    exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp_all
  have h2 : 6.9999 * ∑ d ∈ (L z).erase c, ω z d * I d ≤ 6 * B := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_card_nsmul _ _ B fun d hd => marg_z h.card h.marg
      (Finset.mem_of_mem_erase hd)).trans (le_of_eq ?_)
    rw [Finset.card_erase_of_mem hc, h.card, nsmul_eq_mul]
    norm_num
  rw [← Finset.add_sum_erase _ _ hc] at h1
  -- the total mass without the vertex `z`
  have h3 : I c ≤ br G L ω z (fun f => free G L ω z f + ∑ i ∈ G.neighborFinset z,
      (0.2499 : ℝ)⁻¹ * (free G L ω z f * ph L ω z (f i))) := by
    refine br_mono G h.pos z fun f _ => ?_
    have a1 := free_ge (G := G) h.pos (h.one z) f
    have a2 := free_le_one (G := G) h.pos (h.one z) f
    have a3 : ∑ i ∈ G.neighborFinset z, ph L ω z (f i) ≤ 0.7501 := by
      refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => h.ph_le hd (f i)).trans ?_
      rw [SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
      linarith
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    refine le_trans (by split_ifs <;> norm_num : _ ≤ (1 : ℝ)) ?_
    set S := ∑ i ∈ G.neighborFinset z, ph L ω z (f i) with hS
    have a4 := mul_le_mul_of_nonneg_left (by linarith : 1 - free G L ω z f ≤ S)
      (by linarith : 0 ≤ free G L ω z f)
    have a5 := mul_nonneg (sub_nonneg.mpr a2) (by linarith : 0 ≤ free G L ω z f - 0.2499)
    norm_num at a5 ⊢
    linarith
  rw [br_add, br_sum] at h3
  simp only [br_mul] at h3
  have h4 : ∀ i ∈ G.neighborFinset z,
      6.9999 * br G L ω z (fun f => free G L ω z f * ph L ω z (f i)) ≤ B := by
    intro i hi
    rw [br_ph, Finset.mul_sum]
    calc _ ≤ ∑ c ∈ L z, ω z c * B := Finset.sum_le_sum fun c hc => by
            have := mul_le_mul_of_nonneg_left (marg_le (z := z) h.card h.Z_pos.le h.marg
              ((SimpleGraph.mem_neighborFinset _ _ _).mp hi).ne' c) (h.pos z c hc).le
            linarith
      _ = B := by rw [← Finset.sum_mul, h.one z, one_mul]
  have h5 := Finset.sum_le_card_nsmul _ _ _ h4
  rw [← Finset.mul_sum, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul] at h5
  rw [← Finset.mul_sum] at h3
  have h6 := mul_le_mul_of_nonneg_right hdr hB0.le
  change I c ≤ B + _ at h3
  have h7 : 6.9999 * I c ≤ (6.9999 + 3 / 0.2499) * B := by norm_num at h3 ⊢; linarith
  have hω := h.pos z c hc
  have h8 := mul_le_mul_of_nonneg_left h7 hω.le
  have h9 : (0.9999 : ℝ) * B ≤ ω z c * (6.9999 + 3 / 0.2499) * B := by linarith
  have h10 := le_of_mul_le_mul_right h9 hB0
  norm_num at h10 ⊢
  linarith

/-- **The restricted law.** Restrict to the event that the colour `c₀` is available at `z`, and
normalise the mass to `3.9999`; `t i c` is the mass of the colour `c` at `i`. -/
theorem Near.mass (h : Near G L ω) (hd : G.degree z ≤ 3) {u v : V} (hu : G.Adj z u) (hv : G.Adj z v)
    (huv : G.Adj u v) {c₀ : ℕ} (hc₀ : c₀ ∈ L z) :
    ∃ t : V → ℕ → ℝ, (∀ i c, 0 ≤ t i c) ∧ (∀ i, i ≠ z → ∀ c, t i c ≤ 1) ∧
      (∀ i, i ≠ z → ∑ c ∈ L i, t i c = 3.9999) ∧
      3.9999 ^ 2 * ω z c₀ + ∑ c ∈ L z, ω z c * t u c + ∑ c ∈ L z, ω z c * t v c ≤ 3.9999 := by
  set B := br G L ω z (free G L ω z) with hB
  have hB0 : 0 < B := h.br_pos z
  set ind : (V → ℕ) → ℝ := fun f => if c₀ ∈ nbc G z f then 0 else 1 with hind
  have hi0 : ∀ f, 0 ≤ ind f := fun f => by simp only [hind]; split_ifs <;> norm_num
  have hi1 : ∀ f, ind f ≤ 1 := fun f => by simp only [hind]; split_ifs <;> norm_num
  have hF0 := fun f => free_nonneg (G := G) (z := z) h.pos f
  set F : (V → ℕ) → ℝ := fun f => free G L ω z f * ind f with hF
  set T := br G L ω z F with hT
  have hr := h.pos z c₀ hc₀
  have hT1 : 3.9999 * B ≤ 6.9999 * T := by
    have h1 := avail (z := z) (by norm_num : (0 : ℝ) ≤ 6.9999) h.card h.pos h.Z_pos.le h.marg c₀
    have h2 : (#{i ∈ G.neighborFinset z | c₀ ∈ L i} : ℝ) ≤ 3 :=
      (card_block z c₀).trans (by exact_mod_cast hd)
    have h3 := mul_le_mul_of_nonneg_right (by linarith : (3.9999 : ℝ) ≤ 6.9999 -
      #{i ∈ G.neighborFinset z | c₀ ∈ L i}) hB0.le
    exact h3.trans h1
  have hT0 : 0 < T := by nlinarith
  have hy : 6.9999 * (ω z c₀ * br G L ω z ind) ≤ B := marg_z h.card h.marg hc₀
  have hnn : ∀ {F' : (V → ℕ) → ℝ}, (∀ f, 0 ≤ F' f) → 0 ≤ br G L ω z F' := fun {F'} hF' =>
    Finset.sum_nonneg fun f hf => mul_nonneg (Finset.prod_nonneg fun v _ =>
      (one_at_pos h.pos z v _ ((SimpleGraph.mem_colorings_iff.mp hf).1 v)).le) (hF' f)
  refine ⟨fun i c => 3.9999 * br G L ω z (fun f => F f * if f i = c then 1 else 0) / T,
    fun i c => ?_, fun i hi c => ?_, fun i hi => ?_, ?_⟩
  · refine div_nonneg (mul_nonneg (by norm_num) (hnn fun f => ?_)) hT0.le
    exact mul_nonneg (mul_nonneg (hF0 f) (hi0 f)) (by split_ifs <;> norm_num)
  · rw [div_le_one hT0]
    have h1 := marg_le (z := z) h.card h.Z_pos.le h.marg hi c
    have h2 : br G L ω z (fun f => F f * if f i = c then 1 else 0)
        ≤ br G L ω z (fun f => free G L ω z f * if f i = c then 1 else 0) := by
      refine br_mono G h.pos z fun f _ => mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (hF0 f) (hi1 f)) (by split_ifs <;> norm_num)
    change 6.9999 * _ ≤ B at h1
    linarith
  · rw [← Finset.sum_div, ← Finset.mul_sum, ← br_sum, div_eq_iff hT0.ne']
    congr 1
    refine Finset.sum_congr rfl fun f hf => ?_
    congr 1
    dsimp only
    rw [← Finset.mul_sum, Finset.sum_ite_eq, ite_eq_left ((SimpleGraph.mem_colorings_iff.mp hf).1 i),
      mul_one]
  · set s := 3.9999 * ω z c₀ with hs
    -- the inequality between arithmetic and geometric means, and the two distinct colours
    have h1 : br G L ω z (fun f => (2 * s) * F f + (F f * ph L ω z (f u) + F f * ph L ω z (f v)))
        ≤ br G L ω z (fun f => F f + s ^ 2 * ind f) := by
      refine br_mono G h.pos z fun f hf => ?_
      have hne : f u ≠ f v :=
        (SimpleGraph.mem_colorings_iff.mp hf).2 u v ⟨huv, hu.ne', hv.ne'⟩
      have h2 : free G L ω z f ≤ 1 - (ph L ω z (f u) + ph L ω z (f v)) := by
        rw [free_eq (h.one z), ← Finset.sum_pair hne]
        refine sub_le_sub_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun c _ _ =>
          ph_nonneg h.pos c) _
        intro c hc
        rw [mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl
        exacts [(mem_nbc G).mpr ⟨u, hu, rfl⟩, (mem_nbc G).mpr ⟨v, hv, rfl⟩]
      have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (hF0 f) (hi0 f))
      have h4 := mul_nonneg (hi0 f) (sq_nonneg (free G L ω z f - s))
      simp only [hF]
      nlinarith
    rw [br_add, br_add, br_mul, br_add, br_mul, br_ph, br_ph] at h1
    set Pu := ∑ c ∈ L z, ω z c * br G L ω z (fun f => F f * if f u = c then 1 else 0) with hPu
    set Pv := ∑ c ∈ L z, ω z c * br G L ω z (fun f => F f * if f v = c then 1 else 0) with hPv
    have e : ∀ i, ∑ c ∈ L z, ω z c *
        (3.9999 * br G L ω z (fun f => F f * if f i = c then 1 else 0) / T)
        = 3.9999 * (∑ c ∈ L z, ω z c * br G L ω z (fun f => F f * if f i = c then 1 else 0)) / T := by
      intro i
      rw [Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [e, e, ← hPu, ← hPv]
    change 2 * s * T + (Pu + Pv) ≤ T + s ^ 2 * br G L ω z ind at h1
    have h5 : s ^ 2 * br G L ω z ind ≤ s * T := by
      have h6 : 3.9999 * (6.9999 * (ω z c₀ * br G L ω z ind)) ≤ 6.9999 * T := by linarith
      have h7 : s * br G L ω z ind ≤ T := by rw [hs]; linarith
      have := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ s)
      linarith
    have h8 : 3.9999 ^ 2 * ω z c₀ = 3.9999 * (s * T) / T := by
      rw [hs]; field_simp
    rw [h8, ← add_div, ← add_div, div_le_iff₀ hT0]
    linarith

section Side

variable {t : V → ℕ → ℝ} {i : V}

/-- A side with `D` omissions. -/
theorem Near.side (h : Near G L ω) (hd : G.degree z ≤ 3) (h0 : ∀ i c, 0 ≤ t i c)
    (h1 : ∀ c, t i c ≤ 1) (hs : ∑ c ∈ L i, t i c = 3.9999) :
    0.0524 * (3.9999 - #(L z \ L i)) ≤ ∑ c ∈ L z, ω z c * t i c := by
  have e : (#(L z \ L i) : ℝ) = #(L i \ L z) := by
    have := Finset.card_sdiff_add_card_inter (L z) (L i)
    have := Finset.card_sdiff_add_card_inter (L i) (L z)
    rw [Finset.inter_comm] at this
    have := h.card z
    have := h.card i
    exact_mod_cast (by omega : #(L z \ L i) = #(L i \ L z))
  have h2 : ∑ c ∈ L i \ L z, t i c ≤ #(L i \ L z) := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun c _ => h1 c).trans (le_of_eq ?_)
    rw [nsmul_eq_mul, mul_one]
  have h3 := Finset.sum_inter_add_sum_sdiff (L i) (L z) (t i)
  have h4 : 0.0524 * ∑ c ∈ L i ∩ L z, t i c ≤ ∑ c ∈ L z, ω z c * t i c := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_right
      (h.weight_ge hd (Finset.mem_inter.mp hc).2) (h0 i c)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun c hc _ =>
        mul_nonneg (h.pos z c hc).le (h0 i c))
  rw [e]
  linarith

/-- A side without omissions. -/
theorem Near.side_full (h : Near G L ω) (he : L i = L z) {r : ℝ} (hr : ∀ c ∈ L z, ω z c ≤ r)
    (h1 : ∀ c, t i c ≤ 1) (hs : ∑ c ∈ L i, t i c = 3.9999) :
    1 - 3.0001 * r ≤ ∑ c ∈ L z, ω z c * t i c := by
  have h2 : ∑ c ∈ L z, (ω z c - ω z c * t i c) ≤ ∑ c ∈ L z, (r - r * t i c) :=
    Finset.sum_le_sum fun c hc => by
      have := mul_le_mul_of_nonneg_right (hr c hc) (sub_nonneg.mpr (h1 c))
      linarith
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h.one z, ← Finset.mul_sum, Finset.sum_const,
    h.card, ← he, hs, nsmul_eq_mul, he] at h2
  push_cast at h2
  linarith

end Side

theorem Near.exists_max (h : Near G L ω) (z : V) : ∃ c₀ ∈ L z, ∀ c ∈ L z, ω z c ≤ ω z c₀ :=
  (L z).exists_max_image (ω z) (Finset.card_pos.mp (by rw [h.card]; norm_num))

theorem Near.list_eq (h : Near G L ω) {i z : V} (h0 : #(L z \ L i) = 0) : L i = L z :=
  (Finset.eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0))
    (by rw [h.card, h.card])).symm

variable {u v : V}

/-- The bound for the weights if two adjacent neighbours have the same list as `z`. -/
theorem Near.weight_zero (h : Near G L ω) (hd : G.degree z ≤ 3) (hu : G.Adj z u) (hv : G.Adj z v)
    (huv : G.Adj u v) (eu : L u = L z) (ev : L v = L z) {c : ℕ} (hc : c ∈ L z) :
    ω z c ≤ 0.201 := by
  obtain ⟨c₀, hc₀, hmax⟩ := h.exists_max z
  obtain ⟨t, -, t1, ts, hm⟩ := h.mass hd hu hv huv hc₀
  have h1 := h.side_full eu hmax (t1 u hu.ne') (ts u hu.ne')
  have h2 := h.side_full ev hmax (t1 v hv.ne') (ts v hv.ne')
  refine (hmax c hc).trans ?_
  norm_num at hm h1 h2 ⊢
  linarith

/-- The constants for a given number of omissions at two adjacent neighbours. -/
theorem Near.exists_row (h : Near G L ω) (hd : G.degree z ≤ 3) (hu : G.Adj z u) (hv : G.Adj z v)
    (huv : G.Adj u v) (he : 1 ≤ #(L z \ L u) + #(L z \ L v)) :
    ∃ ρ : Row, ρ.Good (#(L z \ L u) + #(L z \ L v)) ∧ ∀ c ∈ L z, ω z c ≤ ρ.R := by
  obtain ⟨c₀, hc₀, hmax⟩ := h.exists_max z
  obtain ⟨t, t0, t1, ts, hm⟩ := h.mass hd hu hv huv hc₀
  have su := h.side hd t0 (t1 u hu.ne') (ts u hu.ne')
  have sv := h.side hd t0 (t1 v hv.ne') (ts v hv.ne')
  have fu := fun e => h.side_full (h.list_eq e) hmax (t1 u hu.ne') (ts u hu.ne')
  have fv := fun e => h.side_full (h.list_eq e) hmax (t1 v hv.ne') (ts v hv.ne')
  have key : ∀ ρ : Row, ω z c₀ ≤ ρ.R → ∀ c ∈ L z, ω z c ≤ ρ.R := fun ρ hρ c hc =>
    (hmax c hc).trans hρ
  rcases (by omega : #(L z \ L u) + #(L z \ L v) = 1 ∨ (2 ≤ #(L z \ L u) + #(L z \ L v) ∧
    #(L z \ L u) + #(L z \ L v) ≤ 3) ∨ 4 ≤ #(L z \ L u) + #(L z \ L v)) with e | ⟨e, e'⟩ | e
  · refine ⟨row₁, e ▸ row₁_good, key _ ?_⟩
    rcases (by omega : (#(L z \ L u) = 0 ∧ #(L z \ L v) = 1) ∨
      (#(L z \ L u) = 1 ∧ #(L z \ L v) = 0)) with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have fu := fu e1
      rw [e2] at sv
      norm_num [row₁] at hm fu sv ⊢
      linarith
    · have fv := fv e2
      rw [e1] at su
      norm_num [row₁] at hm fv su ⊢
      linarith
  · refine ⟨row₂, row₂_good e, key _ ?_⟩
    have : (#(L z \ L u) : ℝ) + #(L z \ L v) ≤ 3 := by exact_mod_cast e'
    norm_num [row₂] at hm su sv ⊢
    linarith
  · refine ⟨row₄, row₄_good e, key _ ((h.weight_le hd hc₀).trans ?_)⟩
    norm_num [row₄]

end Outerplanar.Wecc.VertexRemoval.Seven
