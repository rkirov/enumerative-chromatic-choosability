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
* `Split`: the parameters of the decomposition, supplied by the estimates;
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
noncomputable def dd (L : V → Finset ℕ) (z : V) (δ : ℝ) (b : V × V) (c : ℕ) : ℝ :=
  if c ∈ Ib L z b then 1 else 1 - δ

/-- The share of the pair `b`. -/
noncomputable def Tb (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ) (ω : V → ℕ → ℝ)
    (z : V) (δ' : ℝ) (b : V × V) (f : V → ℕ) : ℝ :=
  (if f b.1 = f b.2 then ph L ω z (f b.1) else 0) +
    if f b.1 ∈ Ib L z b then 0 else δ' * mm G L ω z f

theorem mm_ge {r : ℝ} (hd : 1 ≤ G.degree z) (hr : ∀ c, ph L ω z c ≤ r) (f : V → ℕ) {i : V}
    (hi : G.Adj z i) : 1 - ((G.degree z : ℝ) - 1) * r - ph L ω z (f i) ≤ mm G L ω z f := by
  have hi' := (SimpleGraph.mem_neighborFinset _ _ _).mpr hi
  unfold mm
  rw [← Finset.add_sum_erase _ _ hi']
  have h1 := Finset.sum_le_card_nsmul ((G.neighborFinset z).erase i) (fun i => ph L ω z (f i))
    _ fun j _ => hr (f j)
  rw [Finset.card_erase_of_mem hi', SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul,
    Nat.cast_sub hd] at h1
  push_cast at h1
  linarith

theorem prod_al_le (h1 : 1 ≤ G.degree z) (hp : ∀ c, 0 < 1 - (G.degree z : ℝ) * ph L ω z c)
    (f : V → ℕ) : ∏ i ∈ G.neighborFinset z, al L ω z (G.degree z) (f i) ≤ mm G L ω z f := by
  have hs : (0 : ℝ) < G.degree z := by exact_mod_cast h1
  have hsum : ∑ _i ∈ G.neighborFinset z, ((G.degree z : ℝ))⁻¹ = 1 := by
    rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul,
      mul_inv_cancel₀ hs.ne']
  have key := Real.geom_mean_le_arith_mean_weighted (G.neighborFinset z)
    (fun _ => ((G.degree z : ℝ))⁻¹) (fun i => 1 - (G.degree z : ℝ) * ph L ω z (f i))
    (fun _ _ => by positivity) hsum fun i _ => (hp _).le
  refine key.trans (le_of_eq ?_)
  have e : ∀ i ∈ G.neighborFinset z, ((G.degree z : ℝ))⁻¹ * (1 - (G.degree z : ℝ) * ph L ω z (f i))
      = ((G.degree z : ℝ))⁻¹ - ph L ω z (f i) := fun i _ => by field_simp
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, hsum]
  rfl

theorem prod_dd_le {δ δ' : ℝ} (h0 : 0 < δ) (h2 : δ' ≤ δ * (1 - δ / 2))
    (hE : E.card ≤ 2) (f : V → ℕ) :
    ∏ b ∈ E, dd L z δ b (f b.1) + ∑ b ∈ E, (if f b.1 ∈ Ib L z b then 0 else δ') ≤ 1 := by
  have hc : E.card = 0 ∨ E.card = 1 ∨ E.card = 2 := by omega
  rcases hc with hc | hc | hc
  · rw [Finset.card_eq_zero] at hc; subst hc; simp
  · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hc
    simp only [Finset.prod_singleton, Finset.sum_singleton, dd]
    split_ifs
    · simp
    · nlinarith
  · obtain ⟨b, b', hne, rfl⟩ := Finset.card_eq_two.mp hc
    rw [Finset.prod_pair hne, Finset.sum_pair hne]
    simp only [dd]
    split_ifs
    · simp
    · nlinarith
    · nlinarith
    · nlinarith

/-- What the estimates have to supply for the decomposition: the factor `1 - δ` given away in the
`H`-term at a missing colour, the share `δ'` received by a pair, the lower bound `a - p` for what is
left at `z`, the share `η` left at a light end, and factors `A` of single vertices whose product
bounds `mm` from below. -/
structure Split (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ) (ω : V → ℕ → ℝ) (z : V)
    (E : Finset (V × V)) (δ δ' a η : ℝ) (A : V → ℕ → ℝ) : Prop where
  deg_pos : 1 ≤ G.degree z
  deg_le : G.degree z ≤ 3
  dl_pos : 0 < δ
  dl_lt : δ < 1
  dl'_pos : 0 < δ'
  dl'_le : δ' ≤ δ * (1 - δ / 2)
  eta_pos : E.Nonempty → 0 < η
  a_gt : ∀ c, 0 < a - ph L ω z c
  a_le : ∀ (f : V → ℕ) (i : V), G.Adj z i → a - ph L ω z (f i) ≤ mm G L ω z f
  A_pos : ∀ v c, 0 < A v c
  A_le : ∀ f ∈ (del G z).colorings L, ∏ i ∈ G.neighborFinset z, A i (f i) ≤ mm G L ω z f
  light : ∀ b ∈ E, ∀ f : V → ℕ,
    η * ∑ y ∈ L b.2, ω b.2 y ≤ ∑ y ∈ L b.2 \ nbc (del G z) b.2 f, ω b.2 y

variable {δ δ' a η : ℝ} {A : V → ℕ → ℝ}

theorem Split.mm_pos (h : Split G L ω z E δ δ' a η A) (f : V → ℕ) : 0 < mm G L ω z f := by
  obtain ⟨i, hi⟩ : (G.neighborFinset z).Nonempty := by
    rw [← Finset.card_pos, SimpleGraph.card_neighborFinset_eq_degree]; exact h.deg_pos
  exact (h.a_gt _).trans_le (h.a_le f i ((SimpleGraph.mem_neighborFinset _ _ _).mp hi))

/-- **The pointwise bound.** -/
theorem pointwise (h : Pairs G z E) (hs : Split G L ω z E δ δ' a η A) (hz : ∑ c ∈ L z, ω z c = 1)
    {f : V → ℕ} (hf : f ∈ (del G z).colorings L) :
    (∏ i ∈ G.neighborFinset z, A i (f i)) * ∏ b ∈ E, dd L z δ b (f b.1) + ∑ b ∈ E, Tb G L ω z δ' b f
      ≤ free G L ω z f := by
  have h1 := h.sum_nbc hs.deg_le hf (ph L ω z)
  have hm := hs.mm_pos f
  have h3 := prod_dd_le (L := L) (z := z) hs.dl_pos hs.dl'_le
    (by have := h.card; have := hs.deg_le; omega : E.card ≤ 2) f
  have h4 : 0 ≤ ∏ b ∈ E, dd L z δ b (f b.1) := Finset.prod_nonneg fun b _ => by
    unfold dd; split_ifs; exacts [one_pos.le, by linarith [hs.dl_lt]]
  have h5 : ∑ b ∈ E, Tb G L ω z δ' b f = ∑ b ∈ E, (if f b.1 = f b.2 then ph L ω z (f b.1) else 0)
      + (∑ b ∈ E, (if f b.1 ∈ Ib L z b then 0 else δ')) * mm G L ω z f := by
    simp only [Tb, Finset.sum_add_distrib, Finset.sum_mul, ite_mul, zero_mul]
  have h6 : free G L ω z f = mm G L ω z f
      + ∑ b ∈ E, (if f b.1 = f b.2 then ph L ω z (f b.1) else 0) := by
    rw [free_eq hz, mm]; linarith
  rw [h5, h6]
  have h7 := mul_le_mul_of_nonneg_right (hs.A_le f hf) h4
  have h8 := mul_le_mul_of_nonneg_right h3 hm.le
  linarith

theorem Tb_nonneg (hs : Split G L ω z E δ δ' a η A) (hω : ∀ v, ∀ c ∈ L v, 0 < ω v c) (b : V × V)
    (f : V → ℕ) : 0 ≤ Tb G L ω z δ' b f := by
  unfold Tb
  refine add_nonneg ?_ ?_
  · split_ifs; exacts [ph_nonneg hω _, le_rfl]
  · split_ifs; exacts [le_rfl, mul_nonneg hs.dl'_pos.le (hs.mm_pos f).le]

/-! ### The partition function of `G - z` -/

/-- The factors of the `H`-term, collected at the vertices. -/
noncomputable def rho (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ) (z : V)
    (E : Finset (V × V)) (δ : ℝ) (A : V → ℕ → ℝ) (v : V) (c : ℕ) : ℝ :=
  (if v ∈ G.neighborFinset z then A v c else 1) * ∏ b ∈ E, if b.1 = v then dd L z δ b c else 1

theorem dd_pos (hδ : δ < 1) (b : V × V) (c : ℕ) : 0 < dd L z δ b c := by
  unfold dd; split_ifs; exacts [one_pos, by linarith]

theorem rho_pos (hs : Split G L ω z E δ δ' a η A) (v : V) (c : ℕ) : 0 < rho G L z E δ A v c := by
  refine mul_pos ?_ (Finset.prod_pos fun b _ => ?_)
  · split_ifs; exacts [hs.A_pos v c, one_pos]
  · split_ifs; exacts [dd_pos hs.dl_lt b c, one_pos]

theorem h_term (hs : Split G L ω z E δ δ' a η A) (hL : ∀ v, (L v).card = k)
    (hω : ∀ v, ∀ c ∈ L v, 0 < ω v c) (hH : WECC (del G z) k) :
    ((del G z).colConst k : ℝ) *
        ((∏ v, gmean (L v) (one_at ω z v)) * ∏ v, gmean (L v) (rho G L z E δ A v))
      ≤ br G L ω z fun f => (∏ i ∈ G.neighborFinset z, A i (f i)) *
        ∏ b ∈ E, dd L z δ b (f b.1) := by
  refine (hH.mul hL (one_at_pos hω z) fun v c _ => rho_pos hs v c).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun f _ => ?_
  congr 1
  unfold rho
  rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_comm]
  congr 1
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [Finset.prod_ite_eq univ b.1 fun v => dd L z δ b (f v)]
  simp

/-! ### The partition function with two neighbours identified -/

/-- The weights of the merged vertex. -/
noncomputable def ze (L : V → Finset ℕ) (ω : V → ℕ → ℝ) (z : V) (δ' a η : ℝ) (b : V × V) (c : ℕ) :
    ℝ :=
  if c ∈ Ib L z b then ω b.2 c * ω z c
  else δ' * (a - ph L ω z c) * (η * ∑ y ∈ L b.2, ω b.2 y)

theorem ze_pos (hs : Split G L ω z E δ δ' a η A) (hω : ∀ v, ∀ c ∈ L v, 0 < ω v c) {b : V × V}
    (hb : b ∈ E) (hne : (L b.2).Nonempty) (c : ℕ) : 0 < ze L ω z δ' a η b c := by
  unfold ze; split_ifs with hc
  · simp only [Ib, mem_inter] at hc
    exact mul_pos (hω _ c hc.1.2) (hω z c hc.2)
  · exact mul_pos (mul_pos hs.dl'_pos (hs.a_gt c))
      (mul_pos (hs.eta_pos ⟨b, hb⟩) (Finset.sum_pos (hω _) hne))

theorem k_term (h : Pairs G z E) (hs : Split G L ω z E δ δ' a η A) (hk : 1 ≤ k)
    (hL : ∀ v, (L v).card = k) (hω : ∀ v, ∀ c ∈ L v, 0 < ω v c) {b : V × V} (hb : b ∈ E)
    (hK : WECC (mrg (del G z) b.1 b.2) k) :
    ((mrg (del G z) b.1 b.2).colConst k : ℝ) *
        ((∏ v, gmean (L v) (one_at (one_at ω z) b.2 v)) * gmean (L b.1) (ze L ω z δ' a η b))
      ≤ k * br G L ω z (Tb G L ω z δ' b) := by
  obtain ⟨i, j⟩ := b
  have hi := h.adj₁ _ hb
  have hj := h.adj₂ _ hb
  have hij := h.ne _ hb
  have hnij := h.nadj _ hb
  have hlight := hs.light _ hb
  simp only at hi hj hij hnij hlight ⊢
  have hp0 := ph_nonneg (z := z) (L := L) hω
  have hζ : ∀ c, 0 < ze L ω z δ' a η (i, j) c :=
    ze_pos hs hω hb (Finset.card_pos.mp (by rw [hL]; exact hk))
  set ρ : V → ℕ → ℝ := fun v c => if v = i then ze L ω z δ' a η (i, j) c else 1 with hρ
  have key := hK.mul hL (one_at_pos (one_at_pos hω z) j) (ρ := ρ) fun v c hc => by
    simp only [hρ]; split_ifs with hv
    · exact hζ c
    · exact one_pos
  have e1 : ∏ v, gmean (L v) (ρ v) = gmean (L i) (ze L ω z δ' a η (i, j)) := by
    rw [Finset.prod_eq_single i (fun v _ hv => by simp [hρ, hv, gmean])
      (fun h => absurd (mem_univ i) h)]
    simp [hρ]
  have e2 : ∀ f : V → ℕ, ∏ v, ρ v (f v) = ze L ω z δ' a η (i, j) (f i) := by
    intro f
    rw [Finset.prod_eq_single i (fun v _ hv => by simp [hρ, hv]) (fun h => absurd (mem_univ i) h)]
    simp [hρ]
  simp only [e1, e2] at key
  refine key.trans ?_
  have e3 := resample (del G z) L (one_at ω z) j (Tb G L ω z δ' (i, j))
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
      0 ≤ ω j y * Tb G L ω z δ' (i, j) (Function.update f j y) := fun f y hy =>
    mul_nonneg (hω j y (Finset.mem_sdiff.mp hy).1).le (Tb_nonneg hs hω _ _)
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
        ω j y * (δ' * (a - ph L ω z (f i)))
          ≤ ω j y * Tb G L ω z δ' (i, j) (Function.update f j y) := by
      intro y hy
      refine mul_le_mul_of_nonneg_left ?_ (hω j y (Finset.mem_sdiff.mp hy).1).le
      have h2 := hs.a_le (Function.update f j y) i hi
      rw [Function.update_of_ne hij] at h2
      unfold Tb
      simp only [Function.update_of_ne hij, hc, ite_false]
      refine le_add_of_nonneg_of_le (by split_ifs; exacts [hp0 _, le_rfl])
        (mul_le_mul_of_nonneg_left h2 hs.dl'_pos.le)
    refine le_trans ?_ (Finset.sum_le_sum h1)
    rw [← Finset.sum_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hlight f) (mul_nonneg hs.dl'_pos.le (hs.a_gt (f i)).le)

end Pointwise

end Outerplanar.Wecc.VertexRemoval
