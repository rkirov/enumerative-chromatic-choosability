/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Defs
import Outerplanar.Wecc.VertexRemoval.Scalar

/-!
# Removing one vertex: resampling and nearly critical weights

* `del G v`: `G` with the edges at `v` removed (the vertex stays, isolated);
* `resample`: a weighted sum over the colourings of `G`, with the colour of `v` summed last;
* `wecc_of_near_min`: to bound `Z / ∏ gmean` from below it is enough to look at weights for which
  every marginal is at most `1 / k'`, for a fixed `k' < k`. No compactness is needed.

See `Outerplanar/Wecc/VertexRemoval.md`, §2. Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.VertexRemoval

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `G` without the edges at `z`. -/
def del (G : SimpleGraph V) (z : V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ≠ z ∧ v ≠ z
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) : DecidableRel (del G z).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ u ≠ z ∧ v ≠ z))

theorem del_adj {G : SimpleGraph V} {z u v : V} :
    (del G z).Adj u v ↔ G.Adj u v ∧ u ≠ z ∧ v ≠ z := Iff.rfl

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The weights with the weight at `z` replaced by one. -/
def one_at (ω : V → ℕ → ℝ) (z : V) : V → ℕ → ℝ := Function.update ω z fun _ => 1

theorem one_at_pos {L : V → Finset ℕ} {ω : V → ℕ → ℝ} (hω : ∀ v, ∀ c ∈ L v, 0 < ω v c) (z : V) :
    ∀ v, ∀ c ∈ L v, 0 < one_at ω z v c := by
  intro v c hc
  by_cases h : v = z
  · subst h; simp [one_at]
  · simpa [one_at, h] using hω v c hc

theorem sum_update (L : V → Finset ℕ) (z : V) (F : (V → ℕ) → ℝ) :
    ∑ f ∈ Fintype.piFinset L, ∑ c ∈ L z, F (Function.update f z c)
      = (L z).card * ∑ f ∈ Fintype.piFinset L, F f := by
  have h1 : ((L z).card : ℝ) * ∑ f ∈ Fintype.piFinset L, F f
      = ∑ f ∈ Fintype.piFinset L, ∑ _c ∈ L z, F f := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => by rw [Finset.sum_const, nsmul_eq_mul]
  rw [h1, ← Finset.sum_product', ← Finset.sum_product']
  refine Finset.sum_nbij' (fun x => (Function.update x.1 z x.2, x.1 z))
    (fun x => (Function.update x.1 z x.2, x.1 z)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨f, c⟩ h
    simp only [mem_product, Fintype.mem_piFinset] at h ⊢
    refine ⟨fun v => ?_, h.1 z⟩
    by_cases hv : v = z
    · subst hv; simpa using h.2
    · simpa [hv] using h.1 v
  · rintro ⟨f, c⟩ h
    simp only [mem_product, Fintype.mem_piFinset] at h ⊢
    refine ⟨fun v => ?_, h.1 z⟩
    by_cases hv : v = z
    · subst hv; simpa using h.2
    · simpa [hv] using h.1 v
  · rintro ⟨f, c⟩ _; simp
  · rintro ⟨f, c⟩ _; simp
  · rintro ⟨f, c⟩ _; simp

/-- The colours at the neighbours of `z`. -/
def nbc (z : V) (f : V → ℕ) : Finset ℕ := (G.neighborFinset z).image f

theorem mem_nbc {z : V} {f : V → ℕ} {c : ℕ} : c ∈ nbc G z f ↔ ∃ i, G.Adj z i ∧ f i = c := by
  simp [nbc]

theorem update_proper {L : V → Finset ℕ} {z : V} {f : V → ℕ} (hf : f ∈ Fintype.piFinset L) {c : ℕ}
    (hc : c ∈ L z) :
    Function.update f z c ∈ G.colorings L ↔ f ∈ (del G z).colorings L ∧ c ∉ nbc G z f := by
  rw [Fintype.mem_piFinset] at hf
  rw [SimpleGraph.mem_colorings_iff, SimpleGraph.mem_colorings_iff, mem_nbc]
  constructor
  · rintro ⟨_, h⟩
    refine ⟨⟨hf, fun u v huv => ?_⟩, ?_⟩
    · have := h u v huv.1
      rwa [Function.update_of_ne huv.2.1, Function.update_of_ne huv.2.2] at this
    · rintro ⟨i, hi, rfl⟩
      have := h z i hi
      rw [Function.update_self, Function.update_of_ne hi.ne'] at this
      exact this rfl
  · rintro ⟨⟨_, h⟩, h2⟩
    refine ⟨fun v => ?_, fun u v huv => ?_⟩
    · by_cases hv : v = z
      · subst hv; simpa using hc
      · simpa [hv] using hf v
    · by_cases hu : u = z
      · subst hu
        rw [Function.update_self, Function.update_of_ne huv.ne']
        exact fun e => h2 ⟨v, huv, e.symm⟩
      · by_cases hv : v = z
        · subst hv
          rw [Function.update_self, Function.update_of_ne huv.ne]
          exact fun e => h2 ⟨u, huv.symm, e⟩
        · rw [Function.update_of_ne hu, Function.update_of_ne hv]
          exact h u v ⟨huv, hu, hv⟩

theorem prod_update (ω : V → ℕ → ℝ) (z : V) (f : V → ℕ) (c : ℕ) :
    ∏ v, ω v (Function.update f z c v) = ω z c * ∏ v, one_at ω z v (f v) := by
  rw [← Finset.mul_prod_erase _ _ (mem_univ z), ← Finset.mul_prod_erase _ _ (mem_univ z)]
  simp only [Function.update_self, one_at, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun v hv => ?_
  have : v ≠ z := Finset.ne_of_mem_erase hv
  simp [this]

/-- **Resampling.** The colour of `z` is summed last. -/
theorem resample (L : V → Finset ℕ) (ω : V → ℕ → ℝ) (z : V) (F : (V → ℕ) → ℝ) :
    ((L z).card : ℝ) * ∑ f ∈ G.colorings L, (∏ v, ω v (f v)) * F f
      = ∑ f ∈ (del G z).colorings L, (∏ v, one_at ω z v (f v)) *
          ∑ c ∈ L z \ nbc G z f, ω z c * F (Function.update f z c) := by
  classical
  have h0 : ∀ (K : SimpleGraph V) [DecidableRel K.Adj] (A : (V → ℕ) → ℝ),
      ∑ f ∈ K.colorings L, A f
        = ∑ f ∈ Fintype.piFinset L, if f ∈ K.colorings L then A f else 0 := by
    intro K _ A
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext f
    simp only [mem_filter, Fintype.mem_piFinset, SimpleGraph.mem_colorings_iff]
    tauto
  rw [h0, ← sum_update, h0]
  refine Finset.sum_congr rfl fun f hf => ?_
  by_cases hfd : f ∈ (del G z).colorings L
  · rw [ite_eq_left hfd, Finset.mul_sum, Finset.sdiff_eq_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c hc => ?_
    by_cases hcn : c ∈ nbc G z f
    · rw [ite_eq_right (by rw [update_proper G hf hc]; tauto), ite_eq_right (by tauto)]
    · rw [ite_eq_left ((update_proper G hf hc).mpr ⟨hfd, hcn⟩), ite_eq_left hcn, prod_update]
      ring
  · rw [ite_eq_right hfd]
    refine Finset.sum_eq_zero fun c hc => ?_
    rw [ite_eq_right (by rw [update_proper G hf hc]; tauto)]

/-! ### Nearly critical weights -/

/-- The weight of the colourings with colour `c` at `v`. -/
noncomputable def Zm (L : V → Finset ℕ) (ω : V → ℕ → ℝ) (v : V) (c : ℕ) : ℝ :=
  ∑ f ∈ G.colorings L, (∏ u, ω u (f u)) * if f v = c then 1 else 0

/-- One weight multiplied by `x`. -/
def scale (ω : V → ℕ → ℝ) (v : V) (c : ℕ) (x : ℝ) : V → ℕ → ℝ :=
  fun u d => ω u d * if u = v ∧ d = c then x else 1

theorem wZ_scale (L : V → Finset ℕ) (ω : V → ℕ → ℝ) (v : V) (c : ℕ) (x : ℝ) :
    wZ G L (scale ω v c x) = wZ G L ω - (1 - x) * Zm G L ω v c := by
  unfold wZ Zm
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  unfold scale
  rw [Finset.prod_mul_distrib]
  have : ∏ u, (if u = v ∧ f u = c then x else 1) = if f v = c then x else 1 := by
    rw [Finset.prod_eq_single v (fun u _ hu => by simp [hu]) (fun h => absurd (mem_univ v) h)]
    simp
  rw [this]
  split_ifs <;> ring

theorem prod_gmean_scale {k : ℕ} (hk : 1 ≤ k) {L : V → Finset ℕ} (hL : ∀ v, (L v).card = k)
    {ω : V → ℕ → ℝ} (hω : ∀ v, ∀ c ∈ L v, 0 < ω v c) {v : V} {c : ℕ} (hc : c ∈ L v) {y : ℝ}
    (hy : 0 < y) :
    ∏ u, gmean (L u) (scale ω v c (y ^ k) u) = y * ∏ u, gmean (L u) (ω u) := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have h1 : ∀ u, gmean (L u) (scale ω v c (y ^ k) u)
      = gmean (L u) (ω u) * if u = v then y else 1 := by
    intro u
    unfold scale
    rw [gmean_mul (hω u) (fun d _ => by split_ifs <;> positivity)]
    congr 1
    by_cases huv : u = v
    · subst huv
      rw [ite_eq_left rfl, gmean, hL, Finset.sum_eq_single c (fun d _ hd => by simp [hd])
        (fun h => absurd hc h)]
      simp only [and_self, ite_true, Real.log_pow]
      rw [inv_mul_cancel_left₀ hk0, Real.exp_log hy]
    · simp [huv, gmean]
  rw [Finset.prod_congr rfl fun u _ => h1 u, Finset.prod_mul_distrib, mul_comm]
  simp

/-- **It suffices to treat nearly critical weights.** -/
theorem wecc_of_near_min {k : ℕ} (hk : 1 ≤ k) {k' : ℝ} (hk1 : 1 ≤ k') (hk' : k' < k)
    {L : V → Finset ℕ} (hL : ∀ v, (L v).card = k) {c₀ P : ℝ} (hc₀ : 0 < c₀)
    (hlow : ∀ ω : V → ℕ → ℝ, (∀ v, ∀ c ∈ L v, 0 < ω v c) →
      c₀ * ∏ v, gmean (L v) (ω v) ≤ wZ G L ω)
    (hmain : ∀ ω : V → ℕ → ℝ, (∀ v, ∀ c ∈ L v, 0 < ω v c) →
      (∀ v, ∀ c ∈ L v, k' * Zm G L ω v c ≤ wZ G L ω) → P * ∏ v, gmean (L v) (ω v) ≤ wZ G L ω)
    (ω : V → ℕ → ℝ) (hω : ∀ v, ∀ c ∈ L v, 0 < ω v c) :
    P * ∏ v, gmean (L v) (ω v) ≤ wZ G L ω := by
  have hg : ∀ ω : V → ℕ → ℝ, 0 < ∏ v, gmean (L v) (ω v) := fun ω =>
    Finset.prod_pos fun v _ => gmean_pos _ _
  set S : Set ℝ := {r | ∃ ω : V → ℕ → ℝ, (∀ v, ∀ c ∈ L v, 0 < ω v c) ∧
    r = wZ G L ω / ∏ v, gmean (L v) (ω v)} with hS
  have hSne : S.Nonempty := ⟨_, ω, hω, rfl⟩
  have hSb : ∀ r ∈ S, c₀ ≤ r := by
    rintro r ⟨ω, hω, rfl⟩
    rw [le_div_iff₀ (hg ω)]; exact hlow ω hω
  set I := sInf S with hI
  have hIc : c₀ ≤ I := le_csInf hSne hSb
  have hI0 : 0 < I := hc₀.trans_le hIc
  have hIle : ∀ r ∈ S, I ≤ r := fun r hr => csInf_le ⟨c₀, hSb⟩ hr
  rw [← le_div_iff₀ (hg ω)]
  refine le_trans ?_ (hIle _ ⟨ω, hω, rfl⟩)
  by_contra hlt
  rw [not_le] at hlt
  have hkp : (0 : ℝ) < k := by positivity
  have hk0 : 0 < k' := by linarith
  -- the factor of the variation
  set h := (k - k') / (2 * k * k') with hh
  have hh0 : 0 < h := div_pos (by linarith) (by positivity)
  have hh1 : k * h < k / k' - 1 := by
    have e : (k : ℝ) * h = (k / k' - 1) / 2 := by rw [hh]; field_simp
    have : 0 < (k : ℝ) / k' - 1 := by rw [sub_pos, one_lt_div hk0]; exact hk'
    linarith
  have hh2 : h < 1 := by
    rw [hh, div_lt_one (by positivity)]
    nlinarith
  set y := 1 - h with hy
  have hy0 : 0 < y := by linarith
  have hyk : k' * h < 1 - y ^ k := by
    have h1 : y ^ k * (1 + k * h) ≤ 1 := by
      have h2 : 1 + k * h ≤ (1 + h) ^ k := one_add_mul_le_pow (by linarith) k
      calc y ^ k * (1 + k * h) ≤ y ^ k * (1 + h) ^ k :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (y * (1 + h)) ^ k := by rw [mul_pow]
        _ ≤ 1 := pow_le_one₀ (by positivity) (by rw [hy]; nlinarith)
    have h3 : 0 < 1 + (k : ℝ) * h := by positivity
    have h4 : y ^ k ≤ 1 / (1 + k * h) := by rw [le_div_iff₀ h3]; exact h1
    have h5 : 1 / (1 + (k : ℝ) * h) < 1 - k' * h := by
      rw [div_lt_iff₀ h3]
      have : k' * (1 + k * h) < k := by
        have := mul_lt_mul_of_pos_left hh1 hk0
        have e : k' * (k / k' - 1) = k - k' := by field_simp
        linarith
      nlinarith
    linarith
  have hx1 : 0 < 1 - y ^ k := by nlinarith
  set q := 1 - (1 - y ^ k) / k' with hq
  have hqy : q < y := by
    have : h < (1 - y ^ k) / k' := by rw [lt_div_iff₀ hk0]; linarith
    linarith
  obtain ⟨T, hT1, hTI, hTq⟩ : ∃ T : ℝ, 1 < T ∧ T * I < P ∧ T * q ≤ y := by
    have h1 : 1 < P / I := by rwa [one_lt_div hI0]
    rcases le_or_gt q 0 with h0 | h0
    · obtain ⟨T, h2, h3⟩ := exists_between h1
      exact ⟨T, h2, by rwa [lt_div_iff₀ hI0] at h3, by nlinarith⟩
    · obtain ⟨T, h2, h3⟩ := exists_between (lt_min h1 ((one_lt_div h0).mpr hqy))
      refine ⟨T, h2, ?_, ?_⟩
      · have := h3.trans_le (min_le_left _ _)
        rwa [lt_div_iff₀ hI0] at this
      · have := (h3.trans_le (min_le_right _ _)).le
        rwa [le_div_iff₀ h0] at this
  obtain ⟨r, ⟨ω₁, hω₁, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hSne
    (show I < T * I by nlinarith)
  have hZ1 : 0 < wZ G L ω₁ := (mul_pos hc₀ (hg ω₁)).trans_le (hlow ω₁ hω₁)
  have hPle := hmain ω₁ hω₁ fun v c hc => by
    have hω2 : ∀ u, ∀ d ∈ L u, 0 < scale ω₁ v c (y ^ k) u d := fun u d hd =>
      mul_pos (hω₁ u d hd) (by split_ifs <;> positivity)
    have h1 := hIle _ ⟨_, hω2, rfl⟩
    rw [prod_gmean_scale hk hL hω₁ hc hy0, wZ_scale, le_div_iff₀ (mul_pos hy0 (hg ω₁))] at h1
    rw [div_lt_iff₀ (hg ω₁)] at hr
    have h2 : y * wZ G L ω₁ ≤ T * (wZ G L ω₁ - (1 - y ^ k) * Zm G L ω₁ v c) := by
      have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ T)
      have h4 := mul_le_mul_of_nonneg_left hr.le hy0.le
      nlinarith
    have h5 : T * q * wZ G L ω₁ ≤ y * wZ G L ω₁ := mul_le_mul_of_nonneg_right hTq hZ1.le
    have h6 : q * wZ G L ω₁ ≤ wZ G L ω₁ - (1 - y ^ k) * Zm G L ω₁ v c := by
      refine le_of_mul_le_mul_left ?_ (by linarith : 0 < T)
      linarith
    have h7 : (1 - y ^ k) * Zm G L ω₁ v c ≤ (1 - y ^ k) / k' * wZ G L ω₁ := by
      rw [hq] at h6; linarith
    have h8 : (1 - y ^ k) * (k' * Zm G L ω₁ v c) ≤ (1 - y ^ k) * wZ G L ω₁ := by
      have := mul_le_mul_of_nonneg_left h7 hk0.le
      have e : k' * ((1 - y ^ k) / k' * wZ G L ω₁) = (1 - y ^ k) * wZ G L ω₁ := by field_simp
      linarith
    exact le_of_mul_le_mul_left h8 hx1
  rw [← le_div_iff₀ (hg ω₁)] at hPle
  linarith

end Outerplanar.Wecc.VertexRemoval
