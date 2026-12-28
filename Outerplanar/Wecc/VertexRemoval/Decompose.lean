/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.VertexRemoval.Critical
import Mathlib.Analysis.MeanInequalities

/-!
# Removing one vertex: the decomposition

* `mrg H i j`: `H` with the vertex `j` identified with `i` (`j` stays as an isolated vertex);
* `Pairs G z E`: `E` contains every non-adjacent pair of neighbours of `z` once, oriented so that
  the second vertex has at most two neighbours besides `z`, and there are fewer pairs than
  neighbours;
* `pointwise`: the lower bound for what is left at `z`;
* `h_term`, `k_term`: the two kinds of partition functions.

See `Outerplanar/Wecc/VertexRemoval.md`, §3. Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.VertexRemoval

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `H` with `j` identified with `i`; the vertex `j` stays, isolated. -/
def mrg (H : SimpleGraph V) (i j : V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((del H j).Adj u v ∨ (u = i ∧ H.Adj j v) ∨ (v = i ∧ H.Adj j u))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim (fun h => Or.inl h.symm) fun h => Or.inr h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (H : SimpleGraph V) [DecidableRel H.Adj] (i j : V) : DecidableRel (mrg H i j).Adj :=
  fun u v => inferInstanceAs
    (Decidable (u ≠ v ∧ ((del H j).Adj u v ∨ (u = i ∧ H.Adj j v) ∨ (v = i ∧ H.Adj j u))))

theorem mem_mrg {H : SimpleGraph V} [DecidableRel H.Adj] {i j : V} (hij : ¬ H.Adj j i)
    {L : V → Finset ℕ} {f : V → ℕ} :
    f ∈ (mrg H i j).colorings L ↔ f ∈ (del H j).colorings L ∧ f i ∉ nbc H j f := by
  rw [SimpleGraph.mem_colorings_iff, SimpleGraph.mem_colorings_iff, mem_nbc]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, fun u v h => h2 u v ⟨h.ne, Or.inl h⟩⟩, ?_⟩
    rintro ⟨v, hv, he⟩
    have : i ≠ v := by rintro rfl; exact hij hv
    exact h2 i v ⟨this, Or.inr (Or.inl ⟨rfl, hv⟩)⟩ he.symm
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, ?_⟩
    rintro u v ⟨-, h | ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
    · exact h2 u v h
    · exact fun e => h3 ⟨v, h, e.symm⟩
    · exact fun e => h3 ⟨u, h, e⟩

/-- The non-adjacent pairs of neighbours of `z`, each once, with the light end second. -/
structure Pairs (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) (E : Finset (V × V)) : Prop where
  adj₁ : ∀ b ∈ E, G.Adj z b.1
  adj₂ : ∀ b ∈ E, G.Adj z b.2
  ne : ∀ b ∈ E, b.1 ≠ b.2
  nadj : ∀ b ∈ E, ¬ G.Adj b.2 b.1
  cover : ∀ i j, G.Adj z i → G.Adj z j → i ≠ j → G.Adj i j ∨ (i, j) ∈ E ∨ (j, i) ∈ E
  asymm : ∀ i j, (i, j) ∈ E → (j, i) ∉ E
  card : E.card + 1 ≤ G.degree z
  light : ∀ b ∈ E, (del G z).degree b.2 ≤ 2

variable {G : SimpleGraph V} [DecidableRel G.Adj] {z : V} {E : Finset (V × V)}

/-- A colour that is used at the neighbours of `z` is used once more than there are pairs with it. -/
theorem Pairs.count (h : Pairs G z E) (hs : G.degree z ≤ 3) {L : V → Finset ℕ} {f : V → ℕ}
    (hf : f ∈ (del G z).colorings L) {c : ℕ} (hc : c ∈ nbc G z f) :
    1 + (E.filter fun b => f b.1 = c ∧ f b.2 = c).card
      = ((G.neighborFinset z).filter fun i => f i = c).card := by
  set A := (G.neighborFinset z).filter fun i => f i = c with hA
  set Ec := E.filter fun b => f b.1 = c ∧ f b.2 = c with hEc
  have memA : ∀ i, i ∈ A ↔ G.Adj z i ∧ f i = c := fun i => by simp [hA]
  have hdis : Disjoint Ec (Ec.map (Equiv.prodComm V V).toEmbedding) := by
    rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ h1 h2
    rw [Finset.mem_map] at h2
    obtain ⟨⟨a, b⟩, h3, h4⟩ := h2
    simp only [Equiv.coe_toEmbedding, Equiv.prodComm_apply, Prod.swap_prod_mk, Prod.mk.injEq] at h4
    obtain ⟨rfl, rfl⟩ := h4
    exact h.asymm _ _ (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h3).1
  have hun : Ec ∪ Ec.map (Equiv.prodComm V V).toEmbedding = A.offDiag := by
    ext ⟨i, j⟩
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_offDiag, memA]
    constructor
    · rintro (h1 | ⟨⟨a, b⟩, h1, h2⟩)
      · have h2 := Finset.mem_filter.mp h1
        exact ⟨⟨h.adj₁ _ h2.1, h2.2.1⟩, ⟨h.adj₂ _ h2.1, h2.2.2⟩, h.ne _ h2.1⟩
      · simp only [Equiv.coe_toEmbedding, Equiv.prodComm_apply, Prod.swap_prod_mk,
          Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        have h2 := Finset.mem_filter.mp h1
        exact ⟨⟨h.adj₂ _ h2.1, h2.2.2⟩, ⟨h.adj₁ _ h2.1, h2.2.1⟩, (h.ne _ h2.1).symm⟩
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
      rcases h.cover i j h1 h3 h5 with h6 | h6 | h6
      · exact absurd (h2.trans h4.symm)
          ((SimpleGraph.mem_colorings_iff.mp hf).2 i j ⟨h6, h1.ne', h3.ne'⟩)
      · exact Or.inl (Finset.mem_filter.mpr ⟨h6, h2, h4⟩)
      · exact Or.inr ⟨(j, i), Finset.mem_filter.mpr ⟨h6, h4, h2⟩, rfl⟩
  have h1 := congrArg Finset.card hun
  rw [Finset.card_union_of_disjoint hdis, Finset.card_map, Finset.offDiag_card] at h1
  have h2 : A.card ≤ 3 := (Finset.card_filter_le _ _).trans
    ((SimpleGraph.card_neighborFinset_eq_degree _ _).le.trans hs)
  have h3 : 0 < A.card := by
    obtain ⟨i, hi, hfi⟩ := (mem_nbc G).mp hc
    exact Finset.card_pos.mpr ⟨i, (memA i).mpr ⟨hi, hfi⟩⟩
  have h4 : Ec.card ≤ E.card := Finset.card_filter_le _ _
  have h5 := h.card
  have h6 : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 := by omega
  rcases h6 with h6 | h6 | h6 <;> rw [h6] at h1 ⊢ <;> omega

/-- **The counting identity**, for any weights of the colours. -/
theorem Pairs.sum_nbc (h : Pairs G z E) (hs : G.degree z ≤ 3) {L : V → Finset ℕ} {f : V → ℕ}
    (hf : f ∈ (del G z).colorings L) (w : ℕ → ℝ) :
    ∑ c ∈ nbc G z f, w c + ∑ b ∈ E, (if f b.1 = f b.2 then w (f b.1) else 0)
      = ∑ i ∈ G.neighborFinset z, w (f i) := by
  have h1 : ∑ i ∈ G.neighborFinset z, w (f i)
      = ∑ c ∈ nbc G z f, ∑ i ∈ (G.neighborFinset z).filter fun i => f i = c, w (f i) :=
    (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem f hi) _).symm
  have h2 : ∑ b ∈ E, (if f b.1 = f b.2 then w (f b.1) else 0)
      = ∑ c ∈ nbc G z f, ∑ b ∈ E.filter fun b => f b.1 = c,
          (if f b.1 = f b.2 then w (f b.1) else 0) :=
    (Finset.sum_fiberwise_of_maps_to (fun b hb => Finset.mem_image_of_mem f
      ((SimpleGraph.mem_neighborFinset _ _ _).mpr (h.adj₁ b hb))) _).symm
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  have h3 := h.count hs hf hc
  have h4 : ∑ i ∈ (G.neighborFinset z).filter fun i => f i = c, w (f i)
      = ((G.neighborFinset z).filter fun i => f i = c).card * w c := by
    rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2], Finset.sum_const,
      nsmul_eq_mul]
  have h5 : ∑ b ∈ E.filter fun b => f b.1 = c, (if f b.1 = f b.2 then w (f b.1) else 0)
      = (E.filter fun b => f b.1 = c ∧ f b.2 = c).card * w c := by
    rw [← Finset.filter_filter, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Eq.trans ?_ (Finset.sum_filter _ _).symm
    refine Finset.sum_congr rfl fun b hb => ?_
    have := (Finset.mem_filter.mp hb).2
    rw [this]
    by_cases hbc : f b.2 = c
    · simp [hbc]
    · simp [hbc, Ne.symm hbc]
  rw [h4, h5, ← h3]
  push_cast; ring

/-! ### The pointwise bound -/

section Pointwise

variable {k : ℕ} {L : V → Finset ℕ} {ω : V → ℕ → ℝ}

/-- The colours common to the lists of a pair and of `z`. -/
def Ib (L : V → Finset ℕ) (z : V) (b : V × V) : Finset ℕ := L b.1 ∩ L b.2 ∩ L z

/-- What is left at `z` if the colours of its neighbours were distinct. -/
noncomputable def mm (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ) (ω : V → ℕ → ℝ)
    (z : V) (f : V → ℕ) : ℝ := 1 - ∑ i ∈ G.neighborFinset z, ph L ω z (f i)

/-- The factor of the AM–GM step. -/
noncomputable def al (L : V → Finset ℕ) (ω : V → ℕ → ℝ) (z : V) (s : ℕ) (c : ℕ) : ℝ :=
  (1 - s * ph L ω z c) ^ ((s : ℝ)⁻¹)

/-- The factor that is given away at a missing colour. -/
noncomputable def dd (L : V → Finset ℕ) (z : V) (s k : ℕ) (b : V × V) (c : ℕ) : ℝ :=
  if c ∈ Ib L z b then 1 else 1 - dl s k

/-- The share of the pair `b`. -/
noncomputable def Tb (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ) (ω : V → ℕ → ℝ)
    (z : V) (k : ℕ) (b : V × V) (f : V → ℕ) : ℝ :=
  (if f b.1 = f b.2 then ph L ω z (f b.1) else 0) +
    if f b.1 ∈ Ib L z b then 0 else dl' (G.degree z) k * mm G L ω z f

theorem mm_ge (ha : Adm (G.degree z) k) (hr : ∀ c, ph L ω z c ≤ rb (G.degree z) k) (f : V → ℕ)
    {i : V} (hi : G.Adj z i) : aa (G.degree z) k - ph L ω z (f i) ≤ mm G L ω z f := by
  have hi' := (SimpleGraph.mem_neighborFinset _ _ _).mpr hi
  unfold mm aa
  rw [← Finset.add_sum_erase _ _ hi']
  have h1 := Finset.sum_le_card_nsmul ((G.neighborFinset z).erase i) (fun i => ph L ω z (f i))
    _ fun j _ => hr (f j)
  rw [Finset.card_erase_of_mem hi', SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul,
    Nat.cast_sub ha.s_pos] at h1
  push_cast at h1
  linarith

theorem mm_pos (ha : Adm (G.degree z) k) (hr : ∀ c, ph L ω z c ≤ rb (G.degree z) k) (f : V → ℕ) :
    0 < mm G L ω z f := by
  obtain ⟨i, hi⟩ : (G.neighborFinset z).Nonempty := by
    rw [← Finset.card_pos, SimpleGraph.card_neighborFinset_eq_degree]; exact ha.s_pos
  have := mm_ge ha hr f ((SimpleGraph.mem_neighborFinset _ _ _).mp hi)
  linarith [ha.aa_sub, hr (f i)]

theorem one_sub_pos (ha : Adm (G.degree z) k) (hr : ∀ c, ph L ω z c ≤ rb (G.degree z) k) (c : ℕ) :
    0 < 1 - (G.degree z : ℝ) * ph L ω z c := by
  have := mul_le_mul_of_nonneg_left (hr c) (Nat.cast_nonneg (G.degree z) : (0 : ℝ) ≤ _)
  linarith [ha.s_rb]

theorem prod_al_le (ha : Adm (G.degree z) k) (hr : ∀ c, ph L ω z c ≤ rb (G.degree z) k)
    (f : V → ℕ) : ∏ i ∈ G.neighborFinset z, al L ω z (G.degree z) (f i) ≤ mm G L ω z f := by
  have hs : (0 : ℝ) < G.degree z := by exact_mod_cast ha.s_pos
  have hsum : ∑ _i ∈ G.neighborFinset z, ((G.degree z : ℝ))⁻¹ = 1 := by
    rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul,
      mul_inv_cancel₀ hs.ne']
  have key := Real.geom_mean_le_arith_mean_weighted (G.neighborFinset z)
    (fun _ => ((G.degree z : ℝ))⁻¹) (fun i => 1 - (G.degree z : ℝ) * ph L ω z (f i))
    (fun _ _ => by positivity) hsum fun i _ => (one_sub_pos ha hr _).le
  refine key.trans (le_of_eq ?_)
  have e : ∀ i ∈ G.neighborFinset z, ((G.degree z : ℝ))⁻¹ * (1 - (G.degree z : ℝ) * ph L ω z (f i))
      = ((G.degree z : ℝ))⁻¹ - ph L ω z (f i) := fun i _ => by field_simp
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, hsum]
  rfl

theorem prod_dd_le (ha : Adm (G.degree z) k) (hE : E.card ≤ 2) (f : V → ℕ) :
    ∏ b ∈ E, dd L z (G.degree z) k b (f b.1)
      + ∑ b ∈ E, (if f b.1 ∈ Ib L z b then 0 else dl' (G.degree z) k) ≤ 1 := by
  have h0 := ha.dl_pos
  have h1 := ha.dl_le
  have h2 : dl' (G.degree z) k = dl (G.degree z) k * (1 - dl (G.degree z) k / 2) := rfl
  set δ := dl (G.degree z) k
  have hc : E.card = 0 ∨ E.card = 1 ∨ E.card = 2 := by omega
  rcases hc with hc | hc | hc
  · rw [Finset.card_eq_zero] at hc; subst hc; simp
  · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hc
    simp only [Finset.prod_singleton, Finset.sum_singleton, dd]
    rw [h2]; split_ifs
    · simp
    · change 1 - δ + _ ≤ _; nlinarith
  · obtain ⟨b, b', hne, rfl⟩ := Finset.card_eq_two.mp hc
    rw [Finset.prod_pair hne, Finset.sum_pair hne]
    simp only [dd]
    rw [h2]; split_ifs
    · simp
    · change 1 * (1 - δ) + _ ≤ _; nlinarith
    · change (1 - δ) * 1 + _ ≤ _; nlinarith
    · change (1 - δ) * (1 - δ) + _ ≤ _; nlinarith

/-- **The pointwise bound.** -/
theorem pointwise (h : Pairs G z E) (ha : Adm (G.degree z) k) (hz : ∑ c ∈ L z, ω z c = 1)
    (hr : ∀ c, ph L ω z c ≤ rb (G.degree z) k) {f : V → ℕ} (hf : f ∈ (del G z).colorings L) :
    (∏ i ∈ G.neighborFinset z, al L ω z (G.degree z) (f i)) *
        ∏ b ∈ E, dd L z (G.degree z) k b (f b.1) + ∑ b ∈ E, Tb G L ω z k b f
      ≤ free G L ω z f := by
  have h1 := h.sum_nbc ha.s_le hf (ph L ω z)
  have hm := mm_pos (G := G) (z := z) ha hr f
  have h2 := prod_al_le (G := G) (z := z) ha hr f
  have h3 := prod_dd_le (L := L) (z := z) ha (by have := h.card; have := ha.s_le; omega : E.card ≤ 2) f
  have h4 : 0 ≤ ∏ b ∈ E, dd L z (G.degree z) k b (f b.1) := Finset.prod_nonneg fun b _ => by
    unfold dd; split_ifs; exacts [one_pos.le, by linarith [ha.dl_le]]
  have h5 : ∑ b ∈ E, Tb G L ω z k b f = ∑ b ∈ E, (if f b.1 = f b.2 then ph L ω z (f b.1) else 0)
      + (∑ b ∈ E, (if f b.1 ∈ Ib L z b then 0 else dl' (G.degree z) k)) * mm G L ω z f := by
    simp only [Tb, Finset.sum_add_distrib, Finset.sum_mul, ite_mul, zero_mul]
  have h6 : free G L ω z f = mm G L ω z f
      + ∑ b ∈ E, (if f b.1 = f b.2 then ph L ω z (f b.1) else 0) := by
    rw [free_eq hz, mm]; linarith
  rw [h5, h6]
  have h7 := mul_le_mul_of_nonneg_right h2 h4
  have h8 := mul_le_mul_of_nonneg_right h3 hm.le
  linarith

theorem Tb_nonneg (ha : Adm (G.degree z) k) (hω : ∀ v, ∀ c ∈ L v, 0 < ω v c)
    (hr : ∀ c, ph L ω z c ≤ rb (G.degree z) k) (b : V × V) (f : V → ℕ) :
    0 ≤ Tb G L ω z k b f := by
  unfold Tb
  refine add_nonneg ?_ ?_
  · split_ifs; exacts [ph_nonneg hω _, le_rfl]
  · split_ifs; exacts [le_rfl, mul_nonneg ha.dl'_pos.le (mm_pos ha hr f).le]

/-! ### The partition function of `G - z` -/

/-- The factors of the `H`-term, collected at the vertices. -/
noncomputable def rho (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ) (ω : V → ℕ → ℝ)
    (z : V) (k : ℕ) (E : Finset (V × V)) (v : V) (c : ℕ) : ℝ :=
  (if v ∈ G.neighborFinset z then al L ω z (G.degree z) c else 1) *
    ∏ b ∈ E, if b.1 = v then dd L z (G.degree z) k b c else 1

theorem al_pos (ha : Adm (G.degree z) k) (hr : ∀ c, ph L ω z c ≤ rb (G.degree z) k) (c : ℕ) :
    0 < al L ω z (G.degree z) c := Real.rpow_pos_of_pos (one_sub_pos ha hr c) _

theorem dd_pos {s : ℕ} (ha : Adm s k) (b : V × V) (c : ℕ) : 0 < dd L z s k b c := by
  unfold dd; split_ifs; exacts [one_pos, by linarith [ha.dl_le]]

theorem rho_pos (ha : Adm (G.degree z) k) (hr : ∀ c, ph L ω z c ≤ rb (G.degree z) k) (v : V)
    (c : ℕ) : 0 < rho G L ω z k E v c := by
  refine mul_pos ?_ (Finset.prod_pos fun b _ => ?_)
  · split_ifs; exacts [al_pos ha hr c, one_pos]
  · split_ifs; exacts [dd_pos ha b c, one_pos]

theorem h_term (ha : Adm (G.degree z) k) (hL : ∀ v, (L v).card = k)
    (hω : ∀ v, ∀ c ∈ L v, 0 < ω v c) (hr : ∀ c, ph L ω z c ≤ rb (G.degree z) k)
    (hH : WECC (del G z) k) :
    ((del G z).colConst k : ℝ) *
        ((∏ v, gmean (L v) (one_at ω z v)) * ∏ v, gmean (L v) (rho G L ω z k E v))
      ≤ br G L ω z fun f => (∏ i ∈ G.neighborFinset z, al L ω z (G.degree z) (f i)) *
        ∏ b ∈ E, dd L z (G.degree z) k b (f b.1) := by
  refine (hH.mul hL (one_at_pos hω z) fun v c _ => rho_pos (E := E) ha hr v c).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun f _ => ?_
  congr 1
  unfold rho
  rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_comm]
  congr 1
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [Finset.prod_ite_eq univ b.1 fun v => dd L z (G.degree z) k b (f v)]
  simp

/-! ### The partition function with two neighbours identified -/

/-- The weights of the merged vertex. -/
noncomputable def ze (L : V → Finset ℕ) (ω : V → ℕ → ℝ) (z : V) (s k : ℕ) (b : V × V) (c : ℕ) : ℝ :=
  if c ∈ Ib L z b then ω b.2 c * ω z c
  else dl' s k * (aa s k - ph L ω z c) * (eta s k * ∑ y ∈ L b.2, ω b.2 y)

theorem k_term (h : Pairs G z E) (ha : Adm (G.degree z) k) (hL : ∀ v, (L v).card = k)
    (hω : ∀ v, ∀ c ∈ L v, 0 < ω v c) (hz : ∑ c ∈ L z, ω z c = 1) (hZ : 0 < wZ G L ω)
    (hm : ∀ v, ∀ c ∈ L v, kp k * Zm G L ω v c ≤ wZ G L ω) {b : V × V} (hb : b ∈ E)
    (hK : WECC (mrg (del G z) b.1 b.2) k) :
    ((mrg (del G z) b.1 b.2).colConst k : ℝ) *
        ((∏ v, gmean (L v) (one_at (one_at ω z) b.2 v)) *
          gmean (L b.1) (ze L ω z (G.degree z) k b))
      ≤ k * br G L ω z (Tb G L ω z k b) := by
  obtain ⟨i, j⟩ := b
  have hi := h.adj₁ _ hb
  have hj := h.adj₂ _ hb
  have hij := h.ne _ hb
  have hnij := h.nadj _ hb
  have hd := h.light _ hb
  have hs2 : 2 ≤ G.degree z := by have := h.card; have := Finset.card_pos.mpr ⟨_, hb⟩; omega
  simp only at hi hj hij hnij hd ⊢
  have hr := ph_le ha hL hω hz hZ hm
  have hp0 := ph_nonneg (z := z) (L := L) hω
  have heta := ha.eta_pos hs2
  set S := ∑ y ∈ L j, ω j y with hS
  have hk0 : 0 < k := by have := ha.six; omega
  have hS0 : 0 < S := Finset.sum_pos (hω j) (Finset.card_pos.mp (by rw [hL]; exact hk0))
  have hζ : ∀ c ∈ L i, 0 < ze L ω z (G.degree z) k (i, j) c := by
    intro c _
    unfold ze; split_ifs with hc
    · simp only [Ib, mem_inter] at hc
      exact mul_pos (hω j c hc.1.2) (hω z c hc.2)
    · exact mul_pos (mul_pos ha.dl'_pos (by linarith [ha.aa_sub, hr c])) (mul_pos heta hS0)
  set ρ : V → ℕ → ℝ := fun v c => if v = i then ze L ω z (G.degree z) k (i, j) c else 1 with hρ
  have key := hK.mul hL (one_at_pos (one_at_pos hω z) j) (ρ := ρ) fun v c hc => by
    simp only [hρ]; split_ifs with hv
    · subst hv; exact hζ c hc
    · exact one_pos
  have e1 : ∏ v, gmean (L v) (ρ v) = gmean (L i) (ze L ω z (G.degree z) k (i, j)) := by
    rw [Finset.prod_eq_single i (fun v _ hv => by simp [hρ, hv, gmean])
      (fun h => absurd (mem_univ i) h)]
    simp [hρ]
  have e2 : ∀ f : V → ℕ, ∏ v, ρ v (f v) = ze L ω z (G.degree z) k (i, j) (f i) := by
    intro f
    rw [Finset.prod_eq_single i (fun v _ hv => by simp [hρ, hv]) (fun h => absurd (mem_univ i) h)]
    simp [hρ]
  simp only [e1, e2] at key
  refine key.trans ?_
  have e3 := resample (del G z) L (one_at ω z) j (Tb G L ω z k (i, j))
  rw [hL] at e3
  unfold br
  rw [e3]
  have e4 : one_at ω z j = ω j := by simp [one_at, hj.ne']
  rw [e4]
  have hnadj : ¬ (del G z).Adj j i := fun h => hnij h.1
  have hsub : (mrg (del G z) i j).colorings L ⊆ (del (del G z) j).colorings L :=
    fun f hf => ((mem_mrg hnadj).mp hf).1
  have hw : ∀ f ∈ (del (del G z) j).colorings L,
      0 ≤ ∏ v, one_at (one_at ω z) j v (f v) := fun f hf => Finset.prod_nonneg fun v _ =>
    (one_at_pos (one_at_pos hω z) j v _ ((SimpleGraph.mem_colorings_iff.mp hf).1 v)).le
  have hin : ∀ f : V → ℕ, ∀ y ∈ L j \ nbc (del G z) j f,
      0 ≤ ω j y * Tb G L ω z k (i, j) (Function.update f j y) := fun f y hy =>
    mul_nonneg (hω j y (Finset.mem_sdiff.mp hy).1).le (Tb_nonneg ha hω hr _ _)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun f hf _ =>
    mul_nonneg (hw f hf) (Finset.sum_nonneg (hin f)))
  refine Finset.sum_le_sum fun f hf => mul_le_mul_of_nonneg_left ?_ (hw f (hsub hf))
  have hfi := ((mem_mrg hnadj).mp hf).2
  unfold ze
  split_ifs with hc
  · -- a common colour
    have hc' := hc
    simp only [Ib, mem_inter] at hc'
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (hin f)
      (Finset.mem_sdiff.mpr ⟨hc'.1.2, hfi⟩))
    congr 1
    simp [Tb, Function.update_of_ne hij, hc, ph, hc'.2]
  · -- a missing colour
    have h1 : ∀ y ∈ L j \ nbc (del G z) j f,
        ω j y * (dl' (G.degree z) k * (aa (G.degree z) k - ph L ω z (f i)))
          ≤ ω j y * Tb G L ω z k (i, j) (Function.update f j y) := by
      intro y hy
      refine mul_le_mul_of_nonneg_left ?_ (hω j y (Finset.mem_sdiff.mp hy).1).le
      have h2 := mm_ge (G := G) (z := z) ha hr (Function.update f j y) hi
      rw [Function.update_of_ne hij] at h2
      unfold Tb
      simp only [Function.update_of_ne hij, hc, ite_false]
      refine le_add_of_nonneg_of_le (by split_ifs; exacts [hp0 _, le_rfl])
        (mul_le_mul_of_nonneg_left h2 ha.dl'_pos.le)
    refine le_trans ?_ (Finset.sum_le_sum h1)
    rw [← Finset.sum_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_
      (mul_nonneg ha.dl'_pos.le (by linarith [ha.aa_sub, hr (f i)]))
    -- two colours are forbidden at `j`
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
        (light_le ha hL hω hz hZ hm hj hd hyL)
      have : ph L ω z y / aa (G.degree z) k ≤ rb (G.degree z) k / aa (G.degree z) k :=
        div_le_div_of_nonneg_right (hr y) hap.le
      have := mul_le_mul_of_nonneg_left this hkp3
      linarith
    have h3 : ∑ y ∈ L j ∩ nbc (del G z) j f, ω j y ≤ 2 * (S / d) := by
      refine (Finset.sum_le_card_nsmul _ _ _ h2).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : #(L j ∩ nbc (del G z) j f) ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_right).trans ((card_nbc_le _ _ _).trans hd)
      exact_mod_cast this
    have h4 := Finset.sum_inter_add_sum_sdiff (L j) (nbc (del G z) j f) (ω j)
    have h5 : eta (G.degree z) k * S = S - 2 * (S / d) := by
      unfold eta; rw [← hd']; ring
    rw [h5]; linarith

end Pointwise

end Outerplanar.Wecc.VertexRemoval
