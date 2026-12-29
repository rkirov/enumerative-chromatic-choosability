/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.VertexRemoval.Marginals

/-!
# Removing one vertex: bounds for nearly critical weights

* `lower_bound`: `Z(G) ≥ P(H) / k · ∏ gmean`, where `H` is `G` without the vertex `z`; this only
  serves to make the infimum of `Z / ∏ gmean` positive;
* `weight_le`: nearly critical weights at `z` are at most `rb = 1.01 / n`;
* `light_le`: the weights at a neighbour of `z` with at most two other neighbours are not extreme.

See `Outerplanar/Wecc/VertexRemoval.md`, §2. Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.VertexRemoval

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem prod_gmean_one_at (L : V → Finset ℕ) (ω : V → ℕ → ℝ) (z : V) :
    ∏ v, gmean (L v) (ω v) = gmean (L z) (ω z) * ∏ v, gmean (L v) (one_at ω z v) := by
  rw [← Finset.mul_prod_erase _ _ (mem_univ z), ← Finset.mul_prod_erase _
    (fun v => gmean (L v) (one_at ω z v)) (mem_univ z)]
  have h1 : gmean (L z) (one_at ω z z) = 1 := by simp [one_at, gmean]
  rw [h1, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun v hv => ?_
  have : v ≠ z := Finset.ne_of_mem_erase hv
  simp [one_at, this]

variable {G} in
/-- Weighted ECC with the weights in two factors. -/
theorem _root_.Outerplanar.Wecc.WECC.mul {K : SimpleGraph V} [DecidableRel K.Adj] {k : ℕ}
    (h : WECC K k) {L : V → Finset ℕ} (hL : ∀ v, (L v).card = k) {ω ρ : V → ℕ → ℝ}
    (hω : ∀ v, ∀ c ∈ L v, 0 < ω v c) (hρ : ∀ v, ∀ c ∈ L v, 0 < ρ v c) :
    (K.colConst k : ℝ) * ((∏ v, gmean (L v) (ω v)) * ∏ v, gmean (L v) (ρ v))
      ≤ ∑ f ∈ K.colorings L, (∏ v, ω v (f v)) * ∏ v, ρ v (f v) := by
  have key := h L hL (fun v c => ω v c * ρ v c) fun v c hc => mul_pos (hω v c hc) (hρ v c hc)
  rw [← Finset.prod_mul_distrib]
  simp only [wZ, Finset.prod_mul_distrib] at key
  refine le_trans (le_of_eq ?_) key
  congr 1
  exact Finset.prod_congr rfl fun v _ => (gmean_mul (hω v) (hρ v)).symm

/-- What is left at `z` when the neighbours are coloured by `f`. -/
noncomputable def free (L : V → Finset ℕ) (ω : V → ℕ → ℝ) (z : V) (f : V → ℕ) : ℝ :=
  ∑ c ∈ L z \ nbc G z f, ω z c

/-- The bracket: the weighted sum over the colourings of `G - z`. -/
noncomputable def br (L : V → Finset ℕ) (ω : V → ℕ → ℝ) (z : V) (F : (V → ℕ) → ℝ) : ℝ :=
  ∑ f ∈ (del G z).colorings L, (∏ v, one_at ω z v (f v)) * F f

theorem br_mono {L : V → Finset ℕ} {ω : V → ℕ → ℝ} (hω : ∀ v, ∀ c ∈ L v, 0 < ω v c) (z : V)
    {F F' : (V → ℕ) → ℝ} (h : ∀ f ∈ (del G z).colorings L, F f ≤ F' f) :
    br G L ω z F ≤ br G L ω z F' := by
  refine Finset.sum_le_sum fun f hf => mul_le_mul_of_nonneg_left (h f hf) ?_
  exact Finset.prod_nonneg fun v _ =>
    (one_at_pos hω z v _ ((SimpleGraph.mem_colorings_iff.mp hf).1 v)).le

theorem br_add (L : V → Finset ℕ) (ω : V → ℕ → ℝ) (z : V) (F F' : (V → ℕ) → ℝ) :
    br G L ω z (fun f => F f + F' f) = br G L ω z F + br G L ω z F' := by
  simp only [br, mul_add, Finset.sum_add_distrib]

theorem br_mul (L : V → Finset ℕ) (ω : V → ℕ → ℝ) (z : V) (F : (V → ℕ) → ℝ) (a : ℝ) :
    br G L ω z (fun f => a * F f) = a * br G L ω z F := by
  rw [br, br, Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => by ring

theorem br_sum {ι : Type} (s : Finset ι) (L : V → Finset ℕ) (ω : V → ℕ → ℝ) (z : V)
    (F : ι → (V → ℕ) → ℝ) :
    br G L ω z (fun f => ∑ i ∈ s, F i f) = ∑ i ∈ s, br G L ω z (F i) := by
  simp only [br, Finset.mul_sum]; exact Finset.sum_comm

theorem nbc_update_self (z : V) (f : V → ℕ) (c : ℕ) :
    nbc G z (Function.update f z c) = nbc G z f := by
  ext d
  rw [mem_nbc, mem_nbc]
  refine exists_congr fun i => and_congr_right fun hi => ?_
  rw [Function.update_of_ne hi.ne']

theorem br_free {k : ℕ} {L : V → Finset ℕ} (hL : ∀ v, (L v).card = k) (ω : V → ℕ → ℝ) (z : V) :
    br G L ω z (free G L ω z) = k * wZ G L ω := by
  have := resample G L ω z fun _ => 1
  rw [hL] at this
  simp only [mul_one] at this
  rw [wZ, this]; rfl

theorem br_marg {k : ℕ} {L : V → Finset ℕ} (hL : ∀ v, (L v).card = k) (ω : V → ℕ → ℝ) {z i : V}
    (hi : i ≠ z) (c : ℕ) :
    br G L ω z (fun f => free G L ω z f * if f i = c then 1 else 0) = k * Zm G L ω i c := by
  have := resample G L ω z fun f => if f i = c then 1 else 0
  rw [hL] at this
  rw [Zm, this]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [free, Finset.sum_mul, Function.update_of_ne hi]

theorem br_z {k : ℕ} {L : V → Finset ℕ} (hL : ∀ v, (L v).card = k) (ω : V → ℕ → ℝ) {z : V}
    {c : ℕ} (hc : c ∈ L z) :
    ω z c * br G L ω z (fun f => if c ∈ nbc G z f then 0 else 1) = k * Zm G L ω z c := by
  have := resample G L ω z fun f => if f z = c then 1 else 0
  rw [hL] at this
  rw [Zm, this, ← br_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  congr 1
  simp only [Function.update_self, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_sdiff, hc,
    true_and]
  split_ifs <;> simp_all

/-! ### A positive lower bound -/

/-- The four largest weights. -/
theorem exists_four {T : Finset ℕ} {w : ℕ → ℝ} (hT : 4 ≤ T.card) (hw : ∀ c ∈ T, 0 < w c) :
    ∃ c₁ ∈ T, ∃ q : ℝ, 0 < q ∧ q ≤ w c₁ ∧ (∃ Q ⊆ T, Q.card = 4 ∧ ∀ c ∈ Q, q ≤ w c) ∧
      ∑ c ∈ T, Real.log (w c) ≤ 3 * Real.log (w c₁) + ((T.card : ℝ) - 3) * Real.log q := by
  obtain ⟨c₁, h1, m1⟩ := T.exists_max_image w (Finset.card_pos.mp (by omega))
  have e1 := Finset.card_erase_of_mem h1
  obtain ⟨c₂, h2, m2⟩ := (T.erase c₁).exists_max_image w (Finset.card_pos.mp (by omega))
  have e2 := Finset.card_erase_of_mem h2
  obtain ⟨c₃, h3, m3⟩ := ((T.erase c₁).erase c₂).exists_max_image w
    (Finset.card_pos.mp (by omega))
  have e3 := Finset.card_erase_of_mem h3
  obtain ⟨c₄, h4, m4⟩ := (((T.erase c₁).erase c₂).erase c₃).exists_max_image w
    (Finset.card_pos.mp (by omega))
  have h3' := Finset.mem_of_mem_erase h3
  have h4' := Finset.mem_of_mem_erase h4
  have h4'' := Finset.mem_of_mem_erase h4'
  have t2 := Finset.mem_of_mem_erase h2
  have t3 := Finset.mem_of_mem_erase h3'
  have t4 := Finset.mem_of_mem_erase h4''
  have l1 := m1 _ t2
  have l2 := m2 _ h3'
  have l3 := m3 _ h4'
  refine ⟨c₁, h1, w c₄, hw _ t4, m1 _ t4, ⟨{c₁, c₂, c₃, c₄}, ?_, ?_, ?_⟩, ?_⟩
  · intro c hc
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> assumption
  · simp only [mem_erase] at h2 h3 h4
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton] <;> simp only [mem_insert, mem_singleton] <;> tauto
  · intro c hc
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> linarith
  · rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ h2,
      ← Finset.add_sum_erase _ _ h3]
    have a2 := Real.log_le_log (hw _ t2) l1
    have a3 := Real.log_le_log (hw _ t3) (l2.trans l1)
    have a4 : ∑ c ∈ ((T.erase c₁).erase c₂).erase c₃, Real.log (w c)
        ≤ (((T.erase c₁).erase c₂).erase c₃).card • Real.log (w c₄) :=
      Finset.sum_le_card_nsmul _ _ _ fun c hc => Real.log_le_log
        (hw _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc))))
        (m4 c hc)
    have a5 : (((T.erase c₁).erase c₂).erase c₃).card = T.card - 3 := by omega
    rw [a5, nsmul_eq_mul, Nat.cast_sub (by omega)] at a4
    push_cast at a4
    linarith

theorem card_nbc_le (z : V) (f : V → ℕ) : (nbc G z f).card ≤ G.degree z := by
  rw [nbc, ← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_image_le

/-- **A positive lower bound.** -/
theorem lower_bound {k : ℕ} {z : V} (hs : G.degree z ≤ 3) (hk : G.degree z + 3 ≤ k) (hk4 : 4 ≤ k)
    (hH : WECC (del G z) k) {L : V → Finset ℕ} (hL : ∀ v, (L v).card = k) {ω : V → ℕ → ℝ}
    (hω : ∀ v, ∀ c ∈ L v, 0 < ω v c) :
    ((del G z).colConst k : ℝ) / k * ∏ v, gmean (L v) (ω v) ≤ wZ G L ω := by
  have hk0 : (0 : ℝ) < k := by positivity
  obtain ⟨c₁, hc₁, q, hq, hq1, ⟨Q, hQT, hQ4, hQ⟩, hsum⟩ :=
    exists_four (T := L z) (w := ω z) (by rw [hL]; exact hk4) (hω z)
  rw [hL] at hsum
  have hp := hω z c₁ hc₁
  set a : ℕ → ℝ := fun c => if c = c₁ then q / ω z c₁ else 1 with ha
  have ha0 : ∀ c, 0 < a c := fun c => by simp only [ha]; split_ifs <;> positivity
  have hr1 : q / ω z c₁ ≤ 1 := (div_le_one hp).mpr hq1
  have ha1 : ∀ c, a c ≤ 1 := fun c => by simp only [ha]; split_ifs <;> linarith
  set ρ : V → ℕ → ℝ := fun v c => if v ∈ G.neighborFinset z then a c else 1 with hρ
  have hρ0 : ∀ v, ∀ c ∈ L v, 0 < ρ v c := fun v c _ => by
    simp only [hρ]; split_ifs; exacts [ha0 c, one_pos]
  -- pointwise
  have hpt : ∀ f ∈ (del G z).colorings L, ω z c₁ * ∏ v, ρ v (f v) ≤ free G L ω z f := by
    intro f _
    have hprod : ∏ v, ρ v (f v) = ∏ i ∈ G.neighborFinset z, a (f i) := by
      simp only [hρ]; rw [Finset.prod_ite_mem, Finset.univ_inter]
    have hpos : ∀ c ∈ L z \ nbc G z f, 0 ≤ ω z c := fun c hc =>
      (hω z c (Finset.mem_sdiff.mp hc).1).le
    rw [hprod]
    by_cases hc : c₁ ∈ nbc G z f
    · obtain ⟨i, hi, hfi⟩ := (mem_nbc G).mp hc
      have h1 : ∏ i ∈ G.neighborFinset z, a (f i) ≤ q / ω z c₁ := by
        rw [← Finset.mul_prod_erase _ _ ((SimpleGraph.mem_neighborFinset _ _ _).mpr hi)]
        have h2 : a (f i) = q / ω z c₁ := by simp [ha, hfi]
        rw [h2]
        exact mul_le_of_le_one_right (by positivity)
          (Finset.prod_le_one₀ (fun _ _ => (ha0 _).le) fun _ _ => ha1 _)
      obtain ⟨c, hcQ, hcn⟩ : ∃ c ∈ Q, c ∉ nbc G z f := by
        by_contra hcon
        push Not at hcon
        have := (Finset.card_le_card hcon).trans (card_nbc_le G z f)
        omega
      calc ω z c₁ * ∏ i ∈ G.neighborFinset z, a (f i) ≤ ω z c₁ * (q / ω z c₁) :=
            mul_le_mul_of_nonneg_left h1 hp.le
        _ = q := by field_simp
        _ ≤ ω z c := hQ c hcQ
        _ ≤ free G L ω z f := Finset.single_le_sum hpos (Finset.mem_sdiff.mpr ⟨hQT hcQ, hcn⟩)
    · calc ω z c₁ * ∏ i ∈ G.neighborFinset z, a (f i) ≤ ω z c₁ * 1 :=
            mul_le_mul_of_nonneg_left
              (Finset.prod_le_one₀ (fun _ _ => (ha0 _).le) fun _ _ => ha1 _) hp.le
        _ = ω z c₁ := mul_one _
        _ ≤ free G L ω z f := Finset.single_le_sum hpos (Finset.mem_sdiff.mpr ⟨hc₁, hc⟩)
  have h1 := hH.mul hL (one_at_pos hω z) hρ0
  have h2 : ω z c₁ * ∑ f ∈ (del G z).colorings L, (∏ v, one_at ω z v (f v)) * ∏ v, ρ v (f v)
      ≤ k * wZ G L ω := by
    rw [← br_free G hL ω z]
    have := br_mono G hω z hpt
    rwa [br_mul] at this
  -- the geometric means
  have h3 : gmean (L z) (ω z) ≤ ω z c₁ * ∏ v, gmean (L v) (ρ v) := by
    have h4 : ∀ v ∈ G.neighborFinset z,
        Real.exp ((k : ℝ)⁻¹ * Real.log (q / ω z c₁)) ≤ gmean (L v) a := by
      intro v _
      rw [gmean, hL]
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hneg : Real.log (q / ω z c₁) ≤ 0 := Real.log_nonpos (by positivity) hr1
      have : ∑ c ∈ L v, Real.log (a c) = if c₁ ∈ L v then Real.log (q / ω z c₁) else 0 := by
        rw [← Finset.sum_ite_eq' (L v) c₁ fun _ => Real.log (q / ω z c₁)]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [ha]; split_ifs <;> simp
      rw [this]; split_ifs <;> linarith
    have h5 : ∏ v, gmean (L v) (ρ v) = ∏ v ∈ G.neighborFinset z, gmean (L v) a := by
      rw [← Finset.univ_inter (G.neighborFinset z), ← Finset.prod_ite_mem]
      refine Finset.prod_congr rfl fun v _ => ?_
      simp only [hρ]; split_ifs <;> simp [gmean]
    have h6 : Real.exp ((k : ℝ)⁻¹ * Real.log (q / ω z c₁)) ^ (G.degree z)
        ≤ ∏ v, gmean (L v) (ρ v) := by
      rw [h5, ← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) h4
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h6 hp.le)
    rw [← Real.exp_nat_mul, gmean, hL]
    have e0 : ∀ x : ℝ, ω z c₁ * Real.exp x = Real.exp (Real.log (ω z c₁) + x) := fun x => by
      rw [Real.exp_add, Real.exp_log hp]
    rw [e0]
    refine Real.exp_le_exp.mpr ?_
    rw [Real.log_div hq.ne' hp.ne']
    have hl := Real.log_le_log hq hq1
    have hd : ((G.degree z : ℕ) : ℝ) + 3 ≤ k := by exact_mod_cast hk
    refine le_of_mul_le_mul_left ?_ hk0
    have e : (k : ℝ) * (Real.log (ω z c₁) + (G.degree z : ℝ) * ((k : ℝ)⁻¹ *
        (Real.log q - Real.log (ω z c₁)))) = k * Real.log (ω z c₁) +
          (G.degree z : ℝ) * (Real.log q - Real.log (ω z c₁)) := by field_simp
    rw [e, mul_inv_cancel_left₀ hk0.ne']
    nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hk0, prod_gmean_one_at L ω z, mul_comm (wZ G L ω)]
  refine le_trans ?_ h2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 hp.le)
  have hg : 0 ≤ ∏ v, gmean (L v) (one_at ω z v) := Finset.prod_nonneg fun v _ => (gmean_pos _ _).le
  have := mul_le_mul_of_nonneg_left h3
    (mul_nonneg (Nat.cast_nonneg ((del G z).colConst k) : (0 : ℝ) ≤ _) hg)
  nlinarith

/-! ### Lemma 1 -/

section Lemma1

variable {G}
variable {k : ℕ} {z : V} {L : V → Finset ℕ} {ω : V → ℕ → ℝ}

/-- The weights at `z`, extended by zero. -/
def ph (L : V → Finset ℕ) (ω : V → ℕ → ℝ) (z : V) (c : ℕ) : ℝ := if c ∈ L z then ω z c else 0

theorem ph_nonneg (hω : ∀ v, ∀ c ∈ L v, 0 < ω v c) (c : ℕ) : 0 ≤ ph L ω z c := by
  unfold ph; split_ifs with h; exacts [(hω z c h).le, le_rfl]

theorem free_eq (hz : ∑ c ∈ L z, ω z c = 1) (f : V → ℕ) :
    free G L ω z f = 1 - ∑ c ∈ nbc G z f, ph L ω z c := by
  rw [← hz, eq_sub_iff_add_eq, free, Finset.sdiff_eq_filter, Finset.sum_filter]
  have : ∑ c ∈ nbc G z f, ph L ω z c = ∑ c ∈ L z, if c ∈ nbc G z f then ω z c else 0 := by
    simp only [ph]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext; simp [and_comm]) fun _ _ => rfl
  rw [this, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp_all

theorem free_nonneg (hω : ∀ v, ∀ c ∈ L v, 0 < ω v c) (f : V → ℕ) : 0 ≤ free G L ω z f :=
  Finset.sum_nonneg fun c hc => (hω z c (Finset.mem_sdiff.mp hc).1).le

/-- The marginals of the bracket. -/
theorem marg_le {K : ℝ} (hL : ∀ v, (L v).card = k) (hZ : 0 ≤ wZ G L ω)
    (hm : ∀ v, ∀ c ∈ L v, K * Zm G L ω v c ≤ wZ G L ω) {i : V} (hi : i ≠ z) (c : ℕ) :
    K * br G L ω z (fun f => free G L ω z f * if f i = c then 1 else 0)
      ≤ br G L ω z (free G L ω z) := by
  rw [br_marg G hL ω hi, br_free G hL]
  by_cases hc : c ∈ L i
  · have := mul_le_mul_of_nonneg_left (hm i c hc) (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
    linarith
  · have : Zm G L ω i c = 0 := by
      refine Finset.sum_eq_zero fun f hf => ?_
      have := (SimpleGraph.mem_colorings_iff.mp hf).1 i
      rw [ite_eq_right (by rintro rfl; exact hc this), mul_zero]
    rw [this, mul_zero, mul_zero]
    exact mul_nonneg (Nat.cast_nonneg k) hZ

/-- A colour of `z` is blocked only by the neighbours with this colour in their list. -/
theorem avail {K : ℝ} (hK : 0 ≤ K) (hL : ∀ v, (L v).card = k) (hω : ∀ v, ∀ c ∈ L v, 0 < ω v c)
    (hZ : 0 ≤ wZ G L ω) (hm : ∀ v, ∀ c ∈ L v, K * Zm G L ω v c ≤ wZ G L ω) (c : ℕ) :
    (K - #{i ∈ G.neighborFinset z | c ∈ L i}) * br G L ω z (free G L ω z)
      ≤ K * br G L ω z (fun f => free G L ω z f * if c ∈ nbc G z f then 0 else 1) := by
  set B := br G L ω z (free G L ω z) with hB
  set N := {i ∈ G.neighborFinset z | c ∈ L i} with hN
  have h3 : br G L ω z (fun f => free G L ω z f + ∑ i ∈ N,
      -(1 : ℝ) * (free G L ω z f * if f i = c then 1 else 0))
      ≤ br G L ω z (fun f => free G L ω z f * if c ∈ nbc G z f then 0 else 1) := by
    refine br_mono G hω z fun f hf => ?_
    have h0 := free_nonneg (G := G) (z := z) hω f
    have h4 : 0 ≤ ∑ i ∈ N, if f i = c then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    split_ifs with hcn
    · obtain ⟨i, hi, hfi⟩ := (mem_nbc G).mp hcn
      have hiN : i ∈ N := Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hi,
        hfi ▸ (SimpleGraph.mem_colorings_iff.mp hf).1 i⟩
      have : (1 : ℝ) ≤ ∑ i ∈ N, if f i = c then (1 : ℝ) else 0 := by
        have := Finset.single_le_sum (f := fun i => if f i = c then (1 : ℝ) else 0)
          (fun i _ => by split_ifs <;> norm_num) hiN
        simpa [hfi] using this
      nlinarith
    · nlinarith
  rw [br_add, br_sum] at h3
  simp only [br_mul] at h3
  have h4 : -((#N : ℝ) * B) ≤ K * ∑ i ∈ N, -(1 : ℝ) *
      br G L ω z (fun f => free G L ω z f * if f i = c then 1 else 0) := by
    rw [Finset.mul_sum, ← nsmul_eq_mul, ← smul_neg, ← Finset.sum_const]
    refine Finset.sum_le_sum fun i hi => ?_
    have := marg_le (z := z) hL hZ hm
      ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_filter.mp hi).1).ne' c
    linarith
  change B + _ ≤ _ at h3
  have := mul_le_mul_of_nonneg_left h3 hK
  linarith

theorem free_le_one (hω : ∀ v, ∀ c ∈ L v, 0 < ω v c) (hz : ∑ c ∈ L z, ω z c = 1) (f : V → ℕ) :
    free G L ω z f ≤ 1 := by
  rw [free_eq hz]
  linarith [Finset.sum_nonneg fun c (_ : c ∈ nbc G z f) => ph_nonneg (z := z) hω c]

/-- The marginal of `z` in the bracket. -/
theorem marg_z {K : ℝ} (hL : ∀ v, (L v).card = k)
    (hm : ∀ v, ∀ c ∈ L v, K * Zm G L ω v c ≤ wZ G L ω) {c : ℕ} (hc : c ∈ L z) :
    K * (ω z c * br G L ω z (fun f => if c ∈ nbc G z f then 0 else 1))
      ≤ br G L ω z (free G L ω z) := by
  rw [br_z G hL ω hc, br_free G hL]
  have := mul_le_mul_of_nonneg_left (hm z c hc) (Nat.cast_nonneg (α := ℝ) k)
  linarith

/-- **Lemma 1 (a).** A weight is at most the inverse of `K` minus the number of neighbours that can
block it. -/
theorem weight_mul_le {K : ℝ} (hK : 0 ≤ K) (hL : ∀ v, (L v).card = k)
    (hω : ∀ v, ∀ c ∈ L v, 0 < ω v c) (hz : ∑ c ∈ L z, ω z c = 1) (hZ : 0 < wZ G L ω)
    (hm : ∀ v, ∀ c ∈ L v, K * Zm G L ω v c ≤ wZ G L ω) {c : ℕ} (hc : c ∈ L z) :
    ω z c * (K - #{i ∈ G.neighborFinset z | c ∈ L i}) ≤ 1 := by
  have hk0 : (0 : ℝ) < k := by
    have := Finset.card_pos.mpr ⟨c, hc⟩; rw [hL] at this; exact_mod_cast this
  set B := br G L ω z (free G L ω z) with hB
  have hB0 : 0 < B := by rw [hB, br_free G hL]; positivity
  have h1 := avail (z := z) hK hL hω hZ.le hm c
  have h2 : br G L ω z (fun f => free G L ω z f * if c ∈ nbc G z f then 0 else 1)
      ≤ br G L ω z (fun f => if c ∈ nbc G z f then 0 else 1) := by
    refine br_mono G hω z fun f _ => mul_le_of_le_one_left ?_ (free_le_one hω hz f)
    split_ifs <;> norm_num
  have h3 := marg_z hL hm hc
  refine le_of_mul_le_mul_right ?_ hB0
  have h4 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hK)) (hω z c hc).le
  linarith

theorem weight_le (ha : Adm (G.degree z) k) (hL : ∀ v, (L v).card = k)
    (hω : ∀ v, ∀ c ∈ L v, 0 < ω v c) (hz : ∑ c ∈ L z, ω z c = 1) (hZ : 0 < wZ G L ω)
    (hm : ∀ v, ∀ c ∈ L v, kp k * Zm G L ω v c ≤ wZ G L ω) {c : ℕ} (hc : c ∈ L z) :
    ω z c ≤ rb (G.degree z) k := by
  have hn := ha.nn_ge
  have h1 := weight_mul_le (by unfold kp; linarith [ha.k_ge]) hL hω hz hZ hm hc
  have h2 : (#{i ∈ G.neighborFinset z | c ∈ L i} : ℝ) ≤ G.degree z := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact_mod_cast Finset.card_filter_le _ _
  have h3 : ω z c * (nn (G.degree z) k - 1 / 100) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (hω z c hc).le) h1
    unfold kp nn; linarith
  rw [← le_div_iff₀ (by linarith)] at h3
  refine h3.trans ?_
  unfold rb
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

theorem ph_le (ha : Adm (G.degree z) k) (hL : ∀ v, (L v).card = k)
    (hω : ∀ v, ∀ c ∈ L v, 0 < ω v c) (hz : ∑ c ∈ L z, ω z c = 1) (hZ : 0 < wZ G L ω)
    (hm : ∀ v, ∀ c ∈ L v, kp k * Zm G L ω v c ≤ wZ G L ω) (c : ℕ) :
    ph L ω z c ≤ rb (G.degree z) k := by
  unfold ph; split_ifs with h
  exacts [weight_le ha hL hω hz hZ hm h, ha.rb_pos.le]

/-- **Lemma 1 (b).** -/
theorem light_le (ha : Adm (G.degree z) k) (hL : ∀ v, (L v).card = k)
    (hω : ∀ v, ∀ c ∈ L v, 0 < ω v c) (hz : ∑ c ∈ L z, ω z c = 1) (hZ : 0 < wZ G L ω)
    (hm : ∀ v, ∀ c ∈ L v, kp k * Zm G L ω v c ≤ wZ G L ω) {j : V} (hj : G.Adj z j)
    (hdj : (del G z).degree j ≤ 2) {y : ℕ} (hy : y ∈ L j) :
    ω j y * (1 + (kp k - 3) * (1 - ph L ω z y / aa (G.degree z) k)) ≤ ∑ c ∈ L j, ω j c := by
  have hk0 : (0 : ℝ) < k := by linarith [ha.k_ge]
  have hkp : 0 < kp k := by unfold kp; linarith [ha.k_ge]
  have hap := ha.aa_pos
  have hr := ph_le ha hL hω hz hZ hm
  have hp0 := ph_nonneg (z := z) (L := L) hω
  set S := ∑ c ∈ L j, ω j c with hS
  set a := aa (G.degree z) k with haa
  set B := br G L ω z (free G L ω z) with hB
  have hB0 : 0 < B := by rw [hB, br_free G hL]; positivity
  have hβ := hω j y hy
  have hβS : ω j y ≤ S := Finset.single_le_sum (fun c hc => (hω j c hc).le) hy
  set q := ω j y * (1 - ph L ω z y / a) with hq
  have hq0 : 0 ≤ q := by
    refine mul_nonneg hβ.le (sub_nonneg.mpr ((div_le_one hap).mpr ?_))
    linarith [ha.aa_sub, hr y]
  -- the main inequality, conditionally on the colours outside `j`
  have h1 : q * br G L ω z (fun f => free G L ω z f * if y ∈ nbc (del G z) j f then 0 else 1)
      ≤ (q + S - ω j y) * br G L ω z (fun f => free G L ω z f * if f j = y then 1 else 0) := by
    refine le_of_mul_le_mul_left ?_ hk0
    rw [mul_left_comm, mul_left_comm (k : ℝ) (q + S - ω j y)]
    have e := fun F => resample (del G z) L (one_at ω z) j F
    simp only [hL] at e
    have e1 : one_at ω z j = ω j := by simp [one_at, hj.ne']
    unfold br
    rw [e, e, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun f hf => ?_
    have hprod : 0 ≤ ∏ v, one_at (one_at ω z) j v (f v) := Finset.prod_nonneg fun v _ =>
      (one_at_pos (one_at_pos hω z) j v _ ((SimpleGraph.mem_colorings_iff.mp hf).1 v)).le
    rw [mul_left_comm, mul_left_comm (q + S - ω j y)]
    refine mul_le_mul_of_nonneg_left ?_ hprod
    simp only [nbc_update_self, Function.update_self, e1]
    by_cases hyB : y ∈ nbc (del G z) j f
    · simp only [hyB, ite_true, mul_zero, Finset.sum_const_zero]
      refine mul_nonneg (by linarith) (Finset.sum_nonneg fun c hc => ?_)
      refine mul_nonneg (hω j c (Finset.mem_sdiff.mp hc).1).le
        (mul_nonneg (free_nonneg hω _) (by split_ifs <;> norm_num))
    · simp only [hyB, ite_false, mul_one]
      have hyL : y ∈ L j \ nbc (del G z) j f := Finset.mem_sdiff.mpr ⟨hy, hyB⟩
      set base := 1 - ∑ c ∈ ((G.neighborFinset z).erase j).image f, ph L ω z c with hbase
      have hba : a ≤ base := by
        have h2 : ∑ c ∈ ((G.neighborFinset z).erase j).image f, ph L ω z c
            ≤ ((G.degree z : ℝ) - 1) * rb (G.degree z) k := by
          refine (Finset.sum_le_card_nsmul _ _ _ fun c _ => hr c).trans ?_
          rw [nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ ha.rb_pos.le
          have h3 := Finset.card_image_le (s := (G.neighborFinset z).erase j) (f := f)
          rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hj),
            SimpleGraph.card_neighborFinset_eq_degree] at h3
          have h4 : ((#(image f ((G.neighborFinset z).erase j)) + 1 : ℕ) : ℝ) ≤ G.degree z := by
            have := ha.s_pos
            exact_mod_cast (by omega : #(image f ((G.neighborFinset z).erase j)) + 1 ≤ G.degree z)
          push_cast at h4; linarith
        rw [haa, aa]; linarith
      have hset : ∀ d, nbc G z (Function.update f j d)
          = insert d (((G.neighborFinset z).erase j).image f) := by
        intro d; ext c
        rw [mem_nbc, mem_insert, mem_image]
        constructor
        · rintro ⟨i, hi, hc⟩
          by_cases hij : i = j
          · subst hij; left; simpa using hc.symm
          · right
            exact ⟨i, Finset.mem_erase.mpr ⟨hij, (SimpleGraph.mem_neighborFinset _ _ _).mpr hi⟩, by
              simpa [hij] using hc⟩
        · rintro (rfl | ⟨i, hi, hc⟩)
          · exact ⟨j, hj, by simp⟩
          · rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hi
            exact ⟨i, hi.2, by simpa [hi.1] using hc⟩
      have hup : ∀ d, free G L ω z (Function.update f j d) ≤ base := by
        intro d
        rw [free_eq hz, hset, hbase]
        linarith [Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_insert d (((G.neighborFinset z).erase j).image f))
          (fun c _ _ => hp0 c)]
      have hlo : base - ph L ω z y ≤ free G L ω z (Function.update f j y) := by
        rw [free_eq hz, hset, hbase]
        by_cases hyi : y ∈ ((G.neighborFinset z).erase j).image f
        · rw [Finset.insert_eq_of_mem hyi]; linarith [hp0 y]
        · rw [Finset.sum_insert hyi]; linarith
      have h5 : ∑ c ∈ L j \ nbc (del G z) j f, ω j c * free G L ω z (Function.update f j c)
          ≤ ω j y * free G L ω z (Function.update f j y) + (S - ω j y) * base := by
        rw [← Finset.add_sum_erase _ _ hyL]
        refine add_le_add_right ?_ _
        calc ∑ c ∈ (L j \ nbc (del G z) j f).erase y, ω j c * free G L ω z (Function.update f j c)
            ≤ ∑ c ∈ (L j \ nbc (del G z) j f).erase y, ω j c * base :=
              Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (hup c)
                (hω j c (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hc)).1).le
          _ ≤ ∑ c ∈ (L j).erase y, ω j c * base :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.erase_subset_erase _ Finset.sdiff_subset)
                fun c hc _ => mul_nonneg (hω j c (Finset.mem_of_mem_erase hc)).le (by linarith)
          _ = (S - ω j y) * base := by
              rw [← Finset.sum_mul, hS, ← Finset.add_sum_erase _ _ hy]; ring
      have h6 : ∑ c ∈ L j \ nbc (del G z) j f, ω j c *
          (free G L ω z (Function.update f j c) * if c = y then 1 else 0)
          = ω j y * free G L ω z (Function.update f j y) := by
        rw [Finset.sum_eq_single_of_mem y hyL fun c _ hc => by simp [hc]]; simp
      rw [h6]
      have h7 : q * base ≤ ω j y * free G L ω z (Function.update f j y) := by
        have h8 : (1 - ph L ω z y / a) * base ≤ base - ph L ω z y := by
          have h9 : ph L ω z y ≤ ph L ω z y / a * base := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hap]
            exact mul_le_mul_of_nonneg_left hba (hp0 y)
          linarith
        rw [hq, mul_assoc]
        exact mul_le_mul_of_nonneg_left (h8.trans hlo) hβ.le
      have h10 := mul_le_mul_of_nonneg_left h5 hq0
      have h11 := mul_le_mul_of_nonneg_left h7 (sub_nonneg.mpr hβS)
      nlinarith
  -- the left side is large, the right side small
  have h2 : B * (kp k - 2) ≤ kp k *
      br G L ω z (fun f => free G L ω z f * if y ∈ nbc (del G z) j f then 0 else 1) := by
    have h3 : br G L ω z (fun f => free G L ω z f + ∑ i ∈ (del G z).neighborFinset j,
        -(1 : ℝ) * (free G L ω z f * if f i = y then 1 else 0))
        ≤ br G L ω z (fun f => free G L ω z f * if y ∈ nbc (del G z) j f then 0 else 1) := by
      refine br_mono G hω z fun f _ => ?_
      have h0 := free_nonneg (G := G) (z := z) hω f
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      split_ifs with hcn
      · obtain ⟨i, hi, hfi⟩ := (mem_nbc (del G z)).mp hcn
        have : (1 : ℝ) ≤ ∑ i ∈ (del G z).neighborFinset j, if f i = y then (1 : ℝ) else 0 := by
          have := Finset.single_le_sum (f := fun i => if f i = y then (1 : ℝ) else 0)
            (fun i _ => by split_ifs <;> norm_num)
            ((SimpleGraph.mem_neighborFinset _ _ _).mpr hi)
          simpa [hfi] using this
        nlinarith
      · have h4 : 0 ≤ ∑ i ∈ (del G z).neighborFinset j, if f i = y then (1 : ℝ) else 0 :=
          Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
        nlinarith
    rw [br_add, br_sum] at h3
    simp only [br_mul] at h3
    have h4 : kp k * ∑ i ∈ (del G z).neighborFinset j, -(1 : ℝ) *
        br G L ω z (fun f => free G L ω z f * if f i = y then 1 else 0) ≥ -(2 * B) := by
      have h5 : -(((del G z).degree j : ℝ) * B) ≤ kp k * ∑ i ∈ (del G z).neighborFinset j,
          -(1 : ℝ) * br G L ω z (fun f => free G L ω z f * if f i = y then 1 else 0) := by
        rw [Finset.mul_sum, ← SimpleGraph.card_neighborFinset_eq_degree, ← nsmul_eq_mul,
          ← smul_neg, ← Finset.sum_const]
        refine Finset.sum_le_sum fun i hi => ?_
        have := marg_le (z := z) hL hZ.le hm ((SimpleGraph.mem_neighborFinset _ _ _).mp hi).2.2 y
        linarith
      have h6 : ((del G z).degree j : ℝ) ≤ 2 := by exact_mod_cast hdj
      nlinarith
    change B + _ ≤ _ at h3
    have := mul_le_mul_of_nonneg_left h3 hkp.le
    linarith
  have h3 := marg_le (z := z) hL hZ.le hm hj.ne' y
  have h4 : (q * (kp k - 2)) * B ≤ (q + S - ω j y) * B := by
    have a1 := mul_le_mul_of_nonneg_left h2 hq0
    have a2 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ q + S - ω j y)
    have a3 := mul_le_mul_of_nonneg_left h1 hkp.le
    linarith
  have h5 := le_of_mul_le_mul_right h4 hB0
  have h6 : ω j y * (1 + (kp k - 3) * (1 - ph L ω z y / a)) = ω j y + (kp k - 3) * q := by
    rw [hq]; ring
  rw [h6]; linarith

/-- Two forbidden colours leave the share `eta` of the weights at a light end. -/
theorem light_mass (ha : Adm (G.degree z) k) (hL : ∀ v, (L v).card = k)
    (hω : ∀ v, ∀ c ∈ L v, 0 < ω v c) (hz : ∑ c ∈ L z, ω z c = 1) (hZ : 0 < wZ G L ω)
    (hm : ∀ v, ∀ c ∈ L v, kp k * Zm G L ω v c ≤ wZ G L ω) {j : V} (hj : G.Adj z j)
    (hdj : (del G z).degree j ≤ 2) (f : V → ℕ) :
    eta (G.degree z) k * ∑ y ∈ L j, ω j y ≤ ∑ y ∈ L j \ nbc (del G z) j f, ω j y := by
  have hr := ph_le ha hL hω hz hZ hm
  set S := ∑ y ∈ L j, ω j y with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun y hy => (hω j y hy).le
  set d := 1 + (kp k - 3) * (1 - rb (G.degree z) k / aa (G.degree z) k) with hd'
  have hap := ha.aa_pos
  have hkp3 : 0 ≤ kp k - 3 := by unfold kp; linarith [ha.k_ge]
  have hd0 : 0 < d := by
    have : rb (G.degree z) k / aa (G.degree z) k ≤ 1 :=
      (div_le_one hap).mpr (by linarith [ha.aa_sub])
    have := mul_nonneg hkp3 (sub_nonneg.mpr this)
    linarith
  have h2 : ∀ y ∈ L j ∩ nbc (del G z) j f, ω j y ≤ S / d := by
    intro y hy
    have hyL := (Finset.mem_inter.mp hy).1
    rw [le_div_iff₀ hd0]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (hω j y hyL).le)
      (light_le ha hL hω hz hZ hm hj hdj hyL)
    have : ph L ω z y / aa (G.degree z) k ≤ rb (G.degree z) k / aa (G.degree z) k :=
      div_le_div_of_nonneg_right (hr y) hap.le
    have := mul_le_mul_of_nonneg_left this hkp3
    linarith
  have h3 : ∑ y ∈ L j ∩ nbc (del G z) j f, ω j y ≤ 2 * (S / d) := by
    refine (Finset.sum_le_card_nsmul _ _ _ h2).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : #(L j ∩ nbc (del G z) j f) ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans ((card_nbc_le _ _ _).trans hdj)
    exact_mod_cast this
  have h4 := Finset.sum_inter_add_sum_sdiff (L j) (nbc (del G z) j f) (ω j)
  have h5 : eta (G.degree z) k * S = S - 2 * (S / d) := by
    unfold eta; rw [← hd']; ring
  rw [h5]; linarith

end Lemma1

end Outerplanar.Wecc.VertexRemoval
