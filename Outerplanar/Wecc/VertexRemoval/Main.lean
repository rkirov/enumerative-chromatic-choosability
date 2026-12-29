/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.CliqueLemma
import Outerplanar.Wecc.VertexRemoval.Decompose

/-!
# Removing one vertex

`wecc_of_pairs`: let `z` have degree `s ≤ 3` in `G`, and let `E` be the set of non-adjacent pairs
of neighbours of `z` (`Pairs G z E`): each has an end with at most two neighbours besides `z`, and
there are fewer than `s` of them. If `G - z` is weighted `k`-ECC, and also every graph obtained from
`G - z` by identifying one of these pairs, then `G` is weighted `k`-ECC, for `k ≥ 6` if `s ≤ 2` and
`k ≥ 8` if `s = 3`.

See `Outerplanar/Wecc/VertexRemoval.md`. Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.VertexRemoval

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {z : V}
  {E : Finset (V × V)} {k : ℕ}

theorem cast_card_sdiff' {s t : Finset ℕ} (h : s ⊆ t) :
    ((t \ s).card : ℝ) = t.card - s.card := by
  rw [eq_sub_iff_add_eq]; exact_mod_cast Finset.card_sdiff_add_card_eq_card h

/-! ### Counting colourings -/

theorem count_mrg (h : Pairs G z E) {b : V × V} (hb : b ∈ E) :
    (k : ℝ) * ∑ f ∈ (del G z).colorings (SimpleGraph.constList V k),
        (if f b.1 = f b.2 then (1 : ℝ) else 0) = (mrg (del G z) b.1 b.2).colConst k := by
  obtain ⟨i, j⟩ := b
  have hij : i ≠ j := h.ne _ hb
  have hnij : ¬ (del G z).Adj j i := fun h' => h.nadj _ hb h'.1
  have e := resample (del G z) (SimpleGraph.constList V k) (fun _ _ => 1) j
    fun f => if f i = f j then (1 : ℝ) else 0
  have e1 : one_at (fun (_ : V) (_ : ℕ) => (1 : ℝ)) j = fun _ _ => 1 := by
    unfold one_at; exact Function.update_eq_self j _
  simp only [e1, Finset.prod_const_one, one_mul, SimpleGraph.constList_apply, Finset.card_range,
    Function.update_self, Function.update_of_ne hij, Finset.sum_ite_eq, Finset.mem_sdiff] at e
  simp only
  rw [e, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, SimpleGraph.colConst,
    SimpleGraph.col]
  congr 2
  ext f
  rw [mem_mrg hnij, Finset.mem_filter]
  constructor
  · exact fun h => ⟨h.1, h.2.2⟩
  · exact fun h => ⟨h.1, (SimpleGraph.mem_colorings_iff.mp h.1).1 i, h.2⟩

theorem count_G (h : Pairs G z E) (hs : G.degree z ≤ 3) :
    (k : ℝ) * G.colConst k = nn (G.degree z) k * (del G z).colConst k
      + ∑ b ∈ E, ∑ f ∈ (del G z).colorings (SimpleGraph.constList V k),
        (if f b.1 = f b.2 then (1 : ℝ) else 0) := by
  have e := resample G (SimpleGraph.constList V k) (fun _ _ => 1) z fun _ => 1
  have e1 : one_at (fun (_ : V) (_ : ℕ) => (1 : ℝ)) z = fun _ _ => 1 := by
    unfold one_at; exact Function.update_eq_self z _
  simp only [e1, Finset.prod_const_one, one_mul, SimpleGraph.constList_apply, Finset.card_range,
    Finset.sum_const, nsmul_eq_mul, mul_one] at e
  rw [SimpleGraph.colConst, SimpleGraph.col, e, Finset.sum_comm, SimpleGraph.colConst,
    SimpleGraph.col, mul_comm (nn _ _), ← nsmul_eq_mul, ← Finset.sum_const,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f hf => ?_
  have h1 := h.sum_nbc hs hf fun _ => 1
  have h2 : nbc G z f ⊆ range k := by
    intro c hc
    obtain ⟨i, _, rfl⟩ := (mem_nbc G).mp hc
    exact (SimpleGraph.mem_colorings_iff.mp hf).1 i
  rw [cast_card_sdiff' h2, Finset.card_range]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree]
    at h1
  unfold nn; linarith

theorem count_le (h : Pairs G z E) (hk : 2 ≤ k) {b : V × V} (hb : b ∈ E) :
    ((mrg (del G z) b.1 b.2).colConst k : ℝ) * ((k : ℝ) - 2) ≤ k * (del G z).colConst k := by
  obtain ⟨i, j⟩ := b
  have hnij : ¬ (del G z).Adj j i := fun h' => h.nadj _ hb h'.1
  have e := resample (del G z) (SimpleGraph.constList V k) (fun _ _ => 1) j fun _ => 1
  have e1 : one_at (fun (_ : V) (_ : ℕ) => (1 : ℝ)) j = fun _ _ => 1 := by
    unfold one_at; exact Function.update_eq_self j _
  simp only [e1, Finset.prod_const_one, one_mul, SimpleGraph.constList_apply, Finset.card_range,
    Finset.sum_const, nsmul_eq_mul, mul_one] at e
  rw [SimpleGraph.colConst, SimpleGraph.col, SimpleGraph.colConst, SimpleGraph.col, e,
    ← nsmul_eq_mul, ← Finset.sum_const]
  have hsub : (mrg (del G z) i j).colorings (SimpleGraph.constList V k)
      ⊆ (del (del G z) j).colorings (SimpleGraph.constList V k) :=
    fun f hf => ((mem_mrg hnij).mp hf).1
  refine le_trans (Finset.sum_le_sum fun f _ => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
  have h1 := Finset.le_card_sdiff (nbc (del G z) j f) (range k)
  have h2 := (card_nbc_le (del G z) j f).trans (h.light _ hb)
  rw [Finset.card_range] at h1
  have h3 : k ≤ #(range k \ nbc (del G z) j f) + 2 := by omega
  have : (k : ℝ) ≤ #(range k \ nbc (del G z) j f) + 2 := by exact_mod_cast h3
  linarith

/-! ### Logarithms -/

section Logs

variable {L : V → Finset ℕ} {ω : V → ℕ → ℝ}

theorem Ib_sub₁ (b : V × V) : Ib L z b ⊆ L b.1 := fun _ h =>
  (Finset.mem_inter.mp (Finset.mem_inter.mp h).1).1
theorem Ib_sub₂ (b : V × V) : Ib L z b ⊆ L b.2 := fun _ h =>
  (Finset.mem_inter.mp (Finset.mem_inter.mp h).1).2
theorem Ib_subz (b : V × V) : Ib L z b ⊆ L z := fun _ h => (Finset.mem_inter.mp h).2

theorem card_sdiff_Ib (hL : ∀ v, (L v).card = k) (b : V × V) {v : V} (h : Ib L z b ⊆ L v) :
    ((L v \ Ib L z b).card : ℝ) = k - (Ib L z b).card := by
  rw [cast_card_sdiff' h, hL]

theorem le_log_ratio {k x gi gj gz : ℝ} (hk : 0 < k) (hi : 0 < gi) (hj : 0 < gj) (hz : 0 < gz)
    (h : -x ≤ k * (Real.log gi - Real.log gj - Real.log gz)) :
    -(x / k) ≤ Real.log (gi / (gj * gz)) := by
  rw [Real.log_div hi.ne' (mul_pos hj hz).ne', Real.log_mul hj.ne' hz.ne', ← neg_div, div_le_iff₀ hk]
  linarith

/-- The logarithm of the `H`-term, colour by colour. -/
theorem log_rho {δ δ' a η : ℝ} {A : V → ℕ → ℝ} (hs : Split G L ω z E δ δ' a η A) (hk : 1 ≤ k)
    (hL : ∀ v, (L v).card = k) :
    k * Real.log (∏ v, gmean (L v) (rho G L z E δ A v))
      = ∑ i ∈ G.neighborFinset z, ∑ c ∈ L i, Real.log (A i c)
        + ∑ b ∈ E, ∑ _c ∈ L z \ Ib L z b, Real.log (1 - δ) := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have h1 : k * Real.log (∏ v, gmean (L v) (rho G L z E δ A v))
      = ∑ i ∈ G.neighborFinset z, ∑ c ∈ L i, Real.log (A i c)
        + ∑ b ∈ E, ∑ c ∈ L b.1, Real.log (dd L z δ b c) := by
    rw [Real.log_prod fun v _ => (gmean_pos _ _).ne', Finset.mul_sum]
    have : ∀ v, k * Real.log (gmean (L v) (rho G L z E δ A v))
        = (if v ∈ G.neighborFinset z then ∑ c ∈ L v, Real.log (A v c) else 0)
          + ∑ b ∈ E, if b.1 = v then ∑ c ∈ L v, Real.log (dd L z δ b c) else 0 := by
      intro v
      rw [log_gmean, hL, mul_inv_cancel_left₀ hk0]
      have : ∀ c ∈ L v, Real.log (rho G L z E δ A v c)
          = (if v ∈ G.neighborFinset z then Real.log (A v c) else 0)
            + ∑ b ∈ E, if b.1 = v then Real.log (dd L z δ b c) else 0 := by
        intro c _
        have p1 : ∀ b ∈ E, (if b.1 = v then dd L z δ b c else 1) ≠ 0 := fun b _ => by
          split_ifs; exacts [(dd_pos hs.dl_lt b c).ne', one_ne_zero]
        have p2 : (if v ∈ G.neighborFinset z then A v c else 1) ≠ 0 := by
          split_ifs; exacts [(hs.A_pos v c).ne', one_ne_zero]
        unfold rho
        rw [Real.log_mul p2 (Finset.prod_ne_zero_iff.mpr p1), Real.log_prod p1]
        congr 1
        · split_ifs <;> simp
        · exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_comm (s := L v)]
      congr 1
      · split_ifs <;> simp
      · exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
    rw [Finset.sum_congr rfl fun v _ => this v, Finset.sum_add_distrib, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.sum_comm (s := univ)]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_ite_eq univ b.1 fun v => ∑ c ∈ L v, Real.log (dd L z δ b c)]
    simp
  rw [h1]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul, card_sdiff_Ib hL b (Ib_subz b),
    ← card_sdiff_Ib hL b (Ib_sub₁ b), ← nsmul_eq_mul, ← Finset.sum_const,
    ← Finset.sum_sdiff (Ib_sub₁ b), Finset.sum_eq_zero (s := Ib L z b), add_zero]
  · refine Finset.sum_congr rfl fun c hc => ?_
    rw [dd, ite_eq_right (Finset.mem_sdiff.mp hc).2]
  · intro c hc; rw [dd, ite_eq_left hc, Real.log_one]

/-- A sum over the list of a neighbour of a function that vanishes outside the list of `z`. -/
theorem sum_list_eq (i : V) {φ : ℕ → ℝ} (h0 : ∀ c, c ∉ L z → φ c = 0) :
    ∑ c ∈ L i, φ c = ∑ c ∈ L z, if c ∈ L i then φ c else 0 := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_subset_zero_on_sdiff (fun c hc => (Finset.mem_filter.mp hc).2) (fun c hc => ?_)
    fun _ _ => rfl
  rw [Finset.mem_sdiff, Finset.mem_filter] at hc
  exact h0 c fun hz => hc.2 ⟨hz, hc.1⟩

end Logs

/-! ### The conclusion -/

section Assemble

variable {L : V → Finset ℕ} {ω : V → ℕ → ℝ} {δ δ' a η : ℝ} {A : V → ℕ → ℝ}

/-- The last step, for normalised weights at `z`. The gain `∑ e b` of the `H`-term pays for the loss in
the terms of the pairs. -/
theorem assemble (h : Pairs G z E) (hs : Split G L ω z E δ δ' a η A) (hk : 4 ≤ k)
    (hn : 0 < nn (G.degree z) k) (hL : ∀ v, (L v).card = k) (hω : ∀ v, ∀ c ∈ L v, 0 < ω v c)
    (hz : ∑ c ∈ L z, ω z c = 1) {e : V × V → ℝ} (he : ∀ b ∈ E, 0 ≤ e b)
    (hX : k * Real.log (nn (G.degree z) k) + ∑ b ∈ E, e b
      ≤ k * (Real.log (∏ v, gmean (L v) (rho G L z E δ A v)) - Real.log (gmean (L z) (ω z))))
    (hY : ∀ b ∈ E, (1 - MM (G.degree z) k * e b / k) * (gmean (L b.2) (ω b.2) * gmean (L z) (ω z))
      ≤ gmean (L b.1) (ze L ω z δ' a η b))
    (hH : WECC (del G z) k) (hK : ∀ b ∈ E, WECC (mrg (del G z) b.1 b.2) k) :
    (G.colConst k : ℝ) * ∏ v, gmean (L v) (ω v) ≤ wZ G L ω := by
  have hk0 : (0 : ℝ) < k := by positivity
  set s := G.degree z with hsdef
  set PH : ℝ := ((del G z).colConst k : ℝ) with hPH
  set gz := gmean (L z) (ω z) with hgz
  have hgz0 : 0 < gz := gmean_pos _ _
  set G' := ∏ v, gmean (L v) (one_at ω z v) with hG'
  have hG0 : 0 < G' := Finset.prod_pos fun v _ => gmean_pos _ _
  have hprod : ∏ v, gmean (L v) (ω v) = gz * G' := prod_gmean_one_at L ω z
  set X := ∏ v, gmean (L v) (rho G L z E δ A v) with hXd
  have hX0 : 0 < X := Finset.prod_pos fun v _ => gmean_pos _ _
  -- the term of `G - z`
  have t1 : nn s k * (1 + (∑ b ∈ E, e b) / k) * gz ≤ X := by
    have h2 : Real.log (nn s k) + (∑ b ∈ E, e b) / k ≤ Real.log X - Real.log gz := by
      refine le_of_mul_le_mul_left ?_ hk0
      rw [mul_add, mul_div_cancel₀ _ hk0.ne']; exact hX
    have h3 := Real.exp_le_exp.mpr h2
    rw [Real.exp_add, Real.exp_sub, Real.exp_log hn, Real.exp_log hX0, Real.exp_log hgz0,
      le_div_iff₀ hgz0] at h3
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hn.le) hgz0.le) h3
    linarith [Real.add_one_le_exp ((∑ b ∈ E, e b) / k)]
  -- the terms of the pairs
  have t2 : ∀ b ∈ E, (1 - MM s k * e b / k) * (gz * G')
      ≤ (∏ v, gmean (L v) (one_at (one_at ω z) b.2 v)) * gmean (L b.1) (ze L ω z δ' a η b) := by
    intro b hb
    set gi := gmean (L b.1) (ze L ω z δ' a η b) with hgi
    set gj := gmean (L b.2) (ω b.2) with hgj
    have e1 : G' = gj * ∏ v, gmean (L v) (one_at (one_at ω z) b.2 v) := by
      rw [hG', prod_gmean_one_at L (one_at ω z) b.2]
      have : one_at ω z b.2 = ω b.2 := by simp [one_at, (h.adj₂ b hb).ne']
      rw [this]
    set G'' := ∏ v, gmean (L v) (one_at (one_at ω z) b.2 v) with hG''
    have hG''0 : 0 < G'' := Finset.prod_pos fun v _ => gmean_pos _ _
    have h6 := mul_le_mul_of_nonneg_left (hY b hb) hG''0.le
    rw [e1]; linarith
  -- everything together
  have s1 := br_mono G hω z fun f hf => pointwise h hs hz hf
  rw [br_free G hL, br_add, br_sum] at s1
  have s2 := h_term hs hL hω hH
  have s3 : ∀ b ∈ E, ((mrg (del G z) b.1 b.2).colConst k : ℝ) / k *
      ((1 - MM s k * e b / k) * (gz * G')) ≤ br G L ω z (Tb G L ω z δ' b) := by
    intro b hb
    have h1 := k_term h hs (by omega) hL hω hb (hK b hb)
    have h2 := mul_le_mul_of_nonneg_left (t2 b hb)
      (Nat.cast_nonneg ((mrg (del G z) b.1 b.2).colConst k) : (0 : ℝ) ≤ _)
    rw [div_mul_eq_mul_div, div_le_iff₀ hk0]
    linarith
  have s4 := Finset.sum_le_sum s3
  have s5 : PH * (nn s k * (1 + (∑ b ∈ E, e b) / k) * gz * G') ≤ PH * (G' * X) :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_right t1 hG0.le])
      (Nat.cast_nonneg _)
  have c1 := count_G (k := k) h hs.deg_le
  have c2 : ∀ b ∈ E, ((mrg (del G z) b.1 b.2).colConst k : ℝ) / k
      = ∑ f ∈ (del G z).colorings (SimpleGraph.constList V k),
        (if f b.1 = f b.2 then (1 : ℝ) else 0) := by
    intro b hb
    rw [← count_mrg h hb, mul_div_cancel_left₀ _ hk0.ne']
  rw [← Finset.sum_congr rfl c2] at c1
  have c3 : ∀ b ∈ E, ((mrg (del G z) b.1 b.2).colConst k : ℝ) / k * (gz * G')
      - PH * (nn s k * (e b / k) * (gz * G'))
      ≤ ((mrg (del G z) b.1 b.2).colConst k : ℝ) / k *
        ((1 - MM s k * e b / k) * (gz * G')) := by
    intro b hb
    have h1 := count_le (k := k) h (by omega) hb
    have h2 : ((mrg (del G z) b.1 b.2).colConst k : ℝ) / k * ((k : ℝ) - 2) ≤ PH := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hk0]; linarith
    have h3 : 0 ≤ nn s k * (e b / k) * (gz * G') := by
      have := he b hb; positivity
    have h4 := mul_le_mul_of_nonneg_right h2 h3
    have e : MM s k * e b / k = ((k : ℝ) - 2) * (nn s k * (e b / k)) := by
      unfold MM; ring
    rw [e]; linarith
  have s6 := (Finset.sum_le_sum c3).trans s4
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul,
    ← Finset.mul_sum] at s6
  refine le_of_mul_le_mul_left ?_ hk0
  rw [hprod, ← mul_assoc, c1]
  have s7 := s5.trans s2
  rw [Finset.sum_div] at s7
  change (nn s k * PH + _) * _ ≤ _
  linarith

/-- **It suffices to treat normalised, nearly critical weights.** -/
theorem wecc_of_normalised (hd : G.degree z ≤ 3) (hk : G.degree z + 3 ≤ k) (hk4 : 4 ≤ k) {K : ℝ}
    (hK1 : 1 ≤ K) (hKk : K < k) (hH : WECC (del G z) k)
    (hmain : ∀ L : V → Finset ℕ, (∀ v, (L v).card = k) → ∀ ω : V → ℕ → ℝ,
      (∀ v, ∀ c ∈ L v, 0 < ω v c) → (∀ v, ∑ c ∈ L v, ω v c = 1) → 0 < wZ G L ω →
      (∀ v, ∀ c ∈ L v, K * Zm G L ω v c ≤ wZ G L ω) →
      (G.colConst k : ℝ) * ∏ v, gmean (L v) (ω v) ≤ wZ G L ω) : WECC G k := by
  intro L hL ω hω
  have hk0 : (0 : ℝ) < k := by positivity
  rcases Nat.eq_zero_or_pos (G.colConst k) with h0 | h0
  · rw [h0, Nat.cast_zero, zero_mul]
    exact Finset.sum_nonneg fun f hf => Finset.prod_nonneg fun v _ =>
      (hω v _ ((SimpleGraph.mem_colorings_iff.mp hf).1 v)).le
  have hPH : 0 < (del G z).colConst k := by
    refine h0.trans_le (Finset.card_le_card fun f hf => ?_)
    rw [SimpleGraph.mem_colorings_iff] at hf ⊢
    exact ⟨hf.1, fun u v huv => hf.2 u v huv.1⟩
  have hc₀ : (0 : ℝ) < (del G z).colConst k / k := div_pos (by exact_mod_cast hPH) hk0
  have hlow := fun (ω : V → ℕ → ℝ) (hω : ∀ v, ∀ c ∈ L v, 0 < ω v c) =>
    lower_bound G hd hk hk4 hH hL hω
  refine wecc_of_near_min G (by omega) hK1 hKk hL hc₀ hlow (fun ω hω hm => ?_) ω hω
  have hne : ∀ v, (L v).Nonempty := fun v => Finset.card_pos.mp (by rw [hL]; omega)
  set τ : V → ℝ := fun v => (∑ c ∈ L v, ω v c)⁻¹ with hτ
  have hτ0 : ∀ v, 0 < τ v := fun v => inv_pos.mpr (Finset.sum_pos (hω v) (hne v))
  set T := ∏ v, τ v with hT
  have hT0 : 0 < T := Finset.prod_pos fun v _ => hτ0 v
  set ω₁ : V → ℕ → ℝ := fun v c => ω v c * τ v with hω₁
  have hω₁0 : ∀ v, ∀ c ∈ L v, 0 < ω₁ v c := fun v c hc => mul_pos (hω v c hc) (hτ0 v)
  have e0 : ∀ f : V → ℕ, ∏ v, ω₁ v (f v) = T * ∏ v, ω v (f v) := fun f => by
    simp only [hω₁, Finset.prod_mul_distrib]; exact mul_comm _ _
  have e1 : wZ G L ω₁ = T * wZ G L ω := by simp only [wZ, e0, Finset.mul_sum]
  have e2 : ∀ v c, Zm G L ω₁ v c = T * Zm G L ω v c := fun v c => by
    simp only [Zm, e0, Finset.mul_sum, mul_assoc]
  have e3 : ∏ v, gmean (L v) (ω₁ v) = T * ∏ v, gmean (L v) (ω v) := by
    rw [mul_comm, hT, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [hω₁, gmean_mul (hω v) fun c _ => hτ0 v, gmean_const (hne v) (hτ0 v)]
  have hZ : 0 < wZ G L ω := (mul_pos hc₀ (Finset.prod_pos fun v _ => gmean_pos _ _)).trans_le
    (hlow ω hω)
  have key := hmain L hL ω₁ hω₁0
    (fun v => by
      simp only [hω₁, ← Finset.sum_mul]
      exact mul_inv_cancel₀ (Finset.sum_pos (hω v) (hne v)).ne')
    (by rw [e1]; positivity)
    (fun v c hc => by
      rw [e1, e2, mul_left_comm]; exact mul_le_mul_of_nonneg_left (hm v c hc) hT0.le)
  rw [e1, e3, mul_left_comm] at key
  exact le_of_mul_le_mul_left key hT0

end Assemble

/-! ### The estimates for `k ≥ 6`, and `k ≥ 8` at degree three -/

section Large

variable {L : V → Finset ℕ} {ω : V → ℕ → ℝ}

/-- The share of the gain that belongs to the pair `b`. -/
noncomputable def Eb (L : V → Finset ℕ) (ω : V → ℕ → ℝ) (z : V) (s k : ℕ) (b : V × V) : ℝ :=
  ∑ c ∈ L z \ Ib L z b, (gg s k (ω z c) / (s * ((s : ℝ) - 1)) + Real.log (1 - dl s k))

theorem one_sub_pos (ha : Adm (G.degree z) k) (hr : ∀ c, ph L ω z c ≤ rb (G.degree z) k) (c : ℕ) :
    0 < 1 - (G.degree z : ℝ) * ph L ω z c := by
  have := mul_le_mul_of_nonneg_left (hr c) (Nat.cast_nonneg (G.degree z) : (0 : ℝ) ≤ _)
  linarith [ha.s_rb]

theorem weight_le_rb (hr : ∀ c, ph L ω z c ≤ rb (G.degree z) k) {c : ℕ} (hc : c ∈ L z) :
    ω z c ≤ rb (G.degree z) k := by simpa [ph, hc] using hr c

theorem two_le (h : Pairs G z E) {b : V × V} (hb : b ∈ E) : 2 ≤ G.degree z := by
  have := h.card; have := Finset.card_pos.mpr ⟨_, hb⟩; omega

theorem Eb_nonneg (h : Pairs G z E) (ha : Adm (G.degree z) k) (hω : ∀ v, ∀ c ∈ L v, 0 < ω v c)
    (hr : ∀ c, ph L ω z c ≤ rb (G.degree z) k) {b : V × V} (hb : b ∈ E) :
    0 ≤ Eb L ω z (G.degree z) k b := Finset.sum_nonneg fun c hc =>
  (missing ha (two_le h hb) (hω z c (Finset.mem_sdiff.mp hc).1)
    (weight_le_rb hr (Finset.mem_sdiff.mp hc).1)).1

/-- The gain in the `H`-term. -/
theorem log_X (h : Pairs G z E) (ha : Adm (G.degree z) k) (hL : ∀ v, (L v).card = k)
    (hω : ∀ v, ∀ c ∈ L v, 0 < ω v c) (hz : ∑ c ∈ L z, ω z c = 1)
    (hr : ∀ c, ph L ω z c ≤ rb (G.degree z) k)
    (hsp : Split G L ω z E (dl (G.degree z) k) (dl' (G.degree z) k) (aa (G.degree z) k)
      (eta (G.degree z) k) (fun _ => al L ω z (G.degree z))) :
    k * Real.log (nn (G.degree z) k) + ∑ b ∈ E, Eb L ω z (G.degree z) k b
      ≤ k * (Real.log (∏ v, gmean (L v)
          (rho G L z E (dl (G.degree z) k) (fun _ => al L ω z (G.degree z)) v))
        - Real.log (gmean (L z) (ω z))) := by
  have hk0 : (k : ℝ) ≠ 0 := by linarith [ha.k_ge]
  have hs0 : (0 : ℝ) < G.degree z := by exact_mod_cast ha.s_pos
  have hn := ha.nn_pos
  set s := G.degree z with hs
  have h1 := log_rho hsp (by have := ha.six; omega) hL
  have h3 : ∀ i, ∑ c ∈ L i, Real.log (al L ω z s c)
      = ∑ c ∈ L z, if c ∈ L i then (s : ℝ)⁻¹ * Real.log (1 - s * ω z c) else 0 := by
    intro i
    have e : ∀ c, Real.log (al L ω z s c)
        = if c ∈ L z then (s : ℝ)⁻¹ * Real.log (1 - s * ω z c) else 0 := by
      intro c
      rw [al, Real.log_rpow (one_sub_pos ha hr c)]
      unfold ph; split_ifs
      · rfl
      · simp
    rw [Finset.sum_congr rfl fun c _ => e c, ← Finset.sum_filter, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext; simp [and_comm]) fun _ _ => rfl
  -- the value of a colour
  have h4 : ∑ c ∈ L z, (lam s k * ω z c - Real.log (nn s k) - k / nn s k)
      = -(k * Real.log (nn s k)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hz, Finset.sum_const,
      Finset.sum_const, hL, nsmul_eq_mul, nsmul_eq_mul, lam]
    field_simp; ring
  have h5 : ∀ c ∈ L z, ∑ b ∈ E, (if c ∈ Ib L z b then 0 else gg s k (ω z c) / (s * ((s : ℝ) - 1)))
      ≤ ∑ i ∈ G.neighborFinset z, (if c ∈ L i then (s : ℝ)⁻¹ * Real.log (1 - s * ω z c) else 0)
        - Real.log (ω z c) + (lam s k * ω z c - Real.log (nn s k) - k / nn s k) := by
    intro c hc
    have hp := hω z c hc
    have hpr := weight_le_rb hr hc
    have hg := gg_nonneg ha hp
    have hf := ff_nonneg ha hp hpr
    have e : ∑ i ∈ G.neighborFinset z,
        (if c ∈ L i then (s : ℝ)⁻¹ * Real.log (1 - s * ω z c) else 0)
        - Real.log (ω z c) + (lam s k * ω z c - Real.log (nn s k) - k / nn s k)
        = ∑ i ∈ G.neighborFinset z,
          (s : ℝ)⁻¹ * (if c ∈ L i then ff s k (ω z c) else gg s k (ω z c)) := by
      have e1 : ∑ _i ∈ G.neighborFinset z, (s : ℝ)⁻¹ * gg s k (ω z c) = gg s k (ω z c) := by
        rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul,
          mul_inv_cancel_left₀ hs0.ne']
      have e2 : -Real.log (ω z c) + (lam s k * ω z c - Real.log (nn s k) - k / nn s k)
          = gg s k (ω z c) := by unfold gg; ring
      rw [sub_eq_add_neg, add_assoc, e2, ← e1, ← Finset.sum_add_distrib, e1]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · unfold ff; ring
      · ring
    rw [e]
    have hnn : ∀ i ∈ G.neighborFinset z,
        0 ≤ (s : ℝ)⁻¹ * (if c ∈ L i then ff s k (ω z c) else gg s k (ω z c)) := fun i _ =>
      mul_nonneg (by positivity) (by split_ifs <;> assumption)
    by_cases hall : ∀ b ∈ E, c ∈ Ib L z b
    · rw [Finset.sum_eq_zero fun b hb => ite_eq_left (hall b hb)]
      exact Finset.sum_nonneg hnn
    · push Not at hall
      obtain ⟨b, hb, hcb⟩ := hall
      obtain ⟨i, hi, hci⟩ : ∃ i ∈ G.neighborFinset z, c ∉ L i := by
        by_contra hcon
        push Not at hcon
        refine hcb (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hcon _ ?_, hcon _ ?_⟩, hc⟩)
        · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (h.adj₁ b hb)
        · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (h.adj₂ b hb)
      have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast two_le h hb
      have hs1 : (0 : ℝ) < s - 1 := by linarith
      have hq : 0 ≤ gg s k (ω z c) / (s * ((s : ℝ) - 1)) := by positivity
      calc ∑ b ∈ E, (if c ∈ Ib L z b then 0 else gg s k (ω z c) / (s * ((s : ℝ) - 1)))
          ≤ ∑ _b ∈ E, gg s k (ω z c) / (s * ((s : ℝ) - 1)) :=
            Finset.sum_le_sum fun b _ => by split_ifs; exacts [hq, le_rfl]
        _ ≤ ((s : ℝ) - 1) * (gg s k (ω z c) / (s * ((s : ℝ) - 1))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ hq
            have : ((E.card + 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast h.card
            push_cast at this; linarith
        _ = (s : ℝ)⁻¹ * (if c ∈ L i then ff s k (ω z c) else gg s k (ω z c)) := by
            rw [ite_eq_right hci]; field_simp
        _ ≤ _ := Finset.single_le_sum hnn hi
  have h6 := Finset.sum_le_sum h5
  have h7 : ∑ c ∈ L z, ∑ b ∈ E,
        (if c ∈ Ib L z b then 0 else gg s k (ω z c) / (s * ((s : ℝ) - 1)))
      = ∑ b ∈ E, ∑ c ∈ L z \ Ib L z b, gg s k (ω z c) / (s * ((s : ℝ) - 1)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sdiff_eq_filter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp_all
  rw [h7, Finset.sum_add_distrib, Finset.sum_sub_distrib, h4, Finset.sum_comm (s := L z)] at h6
  have h8 : (k : ℝ) * Real.log (gmean (L z) (ω z)) = ∑ c ∈ L z, Real.log (ω z c) := by
    rw [log_gmean, hL, mul_inv_cancel_left₀ hk0]
  have h9 : ∑ b ∈ E, Eb L ω z s k b
      = ∑ b ∈ E, ∑ c ∈ L z \ Ib L z b, gg s k (ω z c) / (s * ((s : ℝ) - 1))
        + ∑ b ∈ E, ∑ _c ∈ L z \ Ib L z b, Real.log (1 - dl s k) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_add_distrib
  rw [mul_sub, h1, h8, h9, Finset.sum_congr rfl fun i _ => h3 i]
  linarith

/-- The loss in the term of a pair. -/
theorem log_Y (h : Pairs G z E) (ha : Adm (G.degree z) k) (hL : ∀ v, (L v).card = k)
    (hω : ∀ v, ∀ c ∈ L v, 0 < ω v c) (hz : ∑ c ∈ L z, ω z c = 1) (hZ : 0 < wZ G L ω)
    (hm : ∀ v, ∀ c ∈ L v, kp k * Zm G L ω v c ≤ wZ G L ω) {b : V × V} (hb : b ∈ E) :
    -(MM (G.degree z) k * Eb L ω z (G.degree z) k b)
      ≤ k * (Real.log (gmean (L b.1)
          (ze L ω z (dl' (G.degree z) k) (aa (G.degree z) k) (eta (G.degree z) k) b))
        - Real.log (gmean (L b.2) (ω b.2)) - Real.log (gmean (L z) (ω z))) := by
  have hk0 : (k : ℝ) ≠ 0 := by linarith [ha.k_ge]
  have hr := ph_le ha hL hω hz hZ hm
  have hp0 := ph_nonneg (z := z) (L := L) hω
  have hs2 := two_le h hb
  have heta := ha.eta_pos hs2
  have hap := ha.aa_pos
  have hab := ha.aa_sub
  have hdl := ha.dl'_pos
  have hkp : 0 < kp k - 2 := by unfold kp; linarith [ha.k_ge]
  have hj := h.adj₂ b hb
  have hd := h.light b hb
  set s := G.degree z with hs
  set I := Ib L z b with hI
  set S := ∑ y ∈ L b.2, ω b.2 y with hS
  have hS0 : 0 < S := Finset.sum_pos (hω b.2) (Finset.card_pos.mp (by
    rw [hL]; have := ha.six; omega))
  set ℓ : ℕ → ℝ := fun c => Real.log (1 - ph L ω z c / aa s k) with hℓ
  have hv : ∀ c, 0 < 1 - ph L ω z c / aa s k := fun c => by
    rw [sub_pos, div_lt_one hap]; linarith [hr c]
  have hℓ0 : ∀ c, ℓ c ≤ 0 := fun c =>
    Real.log_nonpos (hv c).le (by have := div_nonneg (hp0 c) hap.le; linarith)
  have hℓz : ∀ c, c ∉ L z → ℓ c = 0 := fun c hc => by simp [hℓ, ph, hc]
  -- the three parts outside the common colours
  have g1 : ∑ c ∈ L b.1 \ I, Real.log (ze L ω z (dl' s k) (aa s k) (eta s k) b c)
      = ∑ c ∈ L b.1 \ I, (Real.log (dl' s k * aa s k * eta s k) + Real.log S + ℓ c) := by
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [ze, ite_eq_right (Finset.mem_sdiff.mp hc).2, ← Real.log_mul (by positivity) hS0.ne',
      ← Real.log_mul (by positivity) (hv c).ne']
    congr 1
    field_simp
    rw [hS]
  have g2 : ∑ y ∈ L b.2 \ I, (Real.log (kp k - 2) + ℓ y - Real.log S)
      ≤ ∑ y ∈ L b.2 \ I, -Real.log (ω b.2 y) := by
    refine Finset.sum_le_sum fun y hy => ?_
    have hyL := (Finset.mem_sdiff.mp hy).1
    have hβ := hω b.2 y hyL
    have h1 := light_le ha hL hω hz hZ hm hj hd hyL
    have h2 : ω b.2 y * ((kp k - 2) * (1 - ph L ω z y / aa s k)) ≤ S := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hβ.le) h1
      have := div_nonneg (hp0 y) hap.le
      linarith
    have h3 := Real.log_le_log (mul_pos hβ (mul_pos hkp (hv y))) h2
    rw [Real.log_mul hβ.ne' (mul_pos hkp (hv y)).ne', Real.log_mul hkp.ne' (hv y).ne'] at h3
    simp only [hℓ]; linarith
  have g3 : ∑ c ∈ L z \ I, ℓ c ≤ ∑ c ∈ L b.1 \ I, ℓ c + ∑ c ∈ L b.2 \ I, ℓ c := by
    have e : ∀ v, ∑ c ∈ L v \ I, ℓ c = ∑ c ∈ L z \ I, if c ∈ L v then ℓ c else 0 := by
      intro v
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_subset (fun c hc => ?_) fun c hc hc' => hℓz c fun hcz => hc' ?_
      · have := Finset.mem_filter.mp hc
        exact Finset.mem_sdiff.mpr ⟨this.2, (Finset.mem_sdiff.mp this.1).2⟩
      · have := Finset.mem_sdiff.mp hc
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hcz, this.2⟩, this.1⟩
    rw [e b.1, e b.2, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c hc => ?_
    have h1 := Finset.mem_sdiff.mp hc
    have h2 : ¬ (c ∈ L b.1 ∧ c ∈ L b.2) := fun h' => h1.2
      (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr h', h1.1⟩)
    have := hℓ0 c
    split_ifs <;> first | (exfalso; tauto) | linarith
  have g4 : ∑ c ∈ L z \ I, (Real.log (ω z c)
        - Real.log (dl' s k * aa s k * eta s k * (kp k - 2)) - ℓ c)
      ≤ MM s k * Eb L ω z s k b := by
    rw [Eb, Finset.mul_sum]
    refine Finset.sum_le_sum fun c hc => ?_
    have hcz := (Finset.mem_sdiff.mp hc).1
    have := (missing ha hs2 (hω z c hcz) (weight_le_rb hr hcz)).2
    simpa [hℓ, ph, hcz] using this
  have g5 : Real.log (dl' s k * aa s k * eta s k * (kp k - 2))
      = Real.log (dl' s k * aa s k * eta s k) + Real.log (kp k - 2) :=
    Real.log_mul (by positivity) hkp.ne'
  -- the common colours cancel
  have g6 : ∑ c ∈ I, Real.log (ze L ω z (dl' s k) (aa s k) (eta s k) b c)
      = ∑ c ∈ I, Real.log (ω b.2 c) + ∑ c ∈ I, Real.log (ω z c) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [ze, ite_eq_left hc, Real.log_mul (hω _ _ (Ib_sub₂ b hc)).ne' (hω _ _ (Ib_subz b hc)).ne']
  have c1 := card_sdiff_Ib (z := z) hL b (Ib_sub₁ b)
  have c2 := card_sdiff_Ib (z := z) hL b (Ib_sub₂ b)
  have c3 := card_sdiff_Ib (z := z) hL b (Ib_subz b)
  rw [← hI] at c1 c2 c3
  rw [mul_sub, mul_sub, log_gmean, log_gmean, log_gmean, hL, hL, hL, mul_inv_cancel_left₀ hk0,
    mul_inv_cancel_left₀ hk0, mul_inv_cancel_left₀ hk0, ← Finset.sum_sdiff (Ib_sub₁ (L := L) (z := z) b),
    ← Finset.sum_sdiff (Ib_sub₂ (L := L) (z := z) b), ← Finset.sum_sdiff (Ib_subz (L := L) (z := z) b),
    ← hI, g6, g1]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.sum_neg_distrib, c1, c2, c3, g5] at g2 g4 ⊢
  linarith

end Large

/-- **Removing one vertex.** -/
theorem wecc_of_pairs (h : Pairs G z E) (ha : Adm (G.degree z) k) (hH : WECC (del G z) k)
    (hK : ∀ b ∈ E, WECC (mrg (del G z) b.1 b.2) k) : WECC G k := by
  have hk6 := ha.six
  have hk0 : (0 : ℝ) < k := by linarith [ha.k_ge]
  refine wecc_of_normalised ha.s_le (by rcases ha with h | h | h <;> omega) (by omega)
    (K := kp k) (by unfold kp; linarith [ha.k_ge]) (by unfold kp; linarith) hH
    fun L hL ω hω hz hZ hm => ?_
  have hr := ph_le ha hL hω (hz z) hZ hm
  have hdl := ha.dl_le
  have hsp : Split G L ω z E (dl (G.degree z) k) (dl' (G.degree z) k) (aa (G.degree z) k)
      (eta (G.degree z) k) (fun _ => al L ω z (G.degree z)) :=
    { deg_pos := ha.s_pos
      deg_le := ha.s_le
      dl_pos := ha.dl_pos
      dl_lt := by linarith
      dl'_pos := ha.dl'_pos
      dl'_le := le_rfl
      eta_pos := fun ⟨_, hb⟩ => ha.eta_pos (two_le h hb)
      a_gt := fun c => by linarith [ha.aa_sub, hr c]
      a_le := fun f i hi => mm_ge ha.s_pos hr f hi
      A_pos := fun _ c => Real.rpow_pos_of_pos (one_sub_pos ha hr c) _
      A_le := fun f _ => prod_al_le ha.s_pos (one_sub_pos ha hr) f
      light := fun b hb f => light_mass ha hL hω (hz z) hZ hm (h.adj₂ b hb) (h.light b hb) f }
  refine assemble h hsp (by omega) ha.nn_pos hL hω (hz z)
    (fun b hb => Eb_nonneg h ha hω hr hb) (log_X h ha hL hω (hz z) hr hsp) (fun b hb => ?_) hH hK
  have h1 := log_Y h ha hL hω (hz z) hZ hm hb
  have hgi := gmean_pos (L b.1) (ze L ω z (dl' (G.degree z) k) (aa (G.degree z) k)
    (eta (G.degree z) k) b)
  have hgj := gmean_pos (L b.2) (ω b.2)
  have hgz := gmean_pos (L z) (ω z)
  have h2 := le_log_ratio hk0 hgi hgj hgz h1
  rw [← le_div_iff₀ (mul_pos hgj hgz)]
  linarith [Real.log_le_sub_one_of_pos (div_pos hgi (mul_pos hgj hgz))]

end Outerplanar.Wecc.VertexRemoval
