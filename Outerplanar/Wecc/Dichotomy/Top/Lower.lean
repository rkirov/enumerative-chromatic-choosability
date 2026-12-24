/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Top.TopMinor

/-!
# The threshold is at least linear in `t`

Let `k = 2s` be even. The complete `k`-partite graph `K₄,₂,…,₂` (one part of size four, `k - 1` parts of
size two) has `2k + 2` vertices. It is `k`-colourable and not `k`-choosable, so it is not `k`-ECC, and it
has too few vertices for a `K₂,ₜ` minor with `t ≥ 2k + 1`.

* `not_choosable_K42`, `not_eccAt_K42`: `K₄,₂,…,₂` is not `k`-choosable and not `k`-ECC.
* `exists_not_eccAt_of_even`: for even `k ≥ 2` and `t ≥ 2k + 1` some graph without `K₂,ₜ` as a minor or a
  topological minor is not `k`-ECC.
* `le_threshold`: a threshold `K ≥ 1` that works for all graphs without a `K₂,ₜ` minor has `t ≤ 2K + 2`.
  The threshold of `wecc_of_not_isMinor` is quadratic in `t`.

The lists: divide `2k` colours into blocks `A, B, C, D` of size `s`. A part of size two gets `A ∪ B` and
`C ∪ D`, the part of size four gets `A ∪ C`, `A ∪ D`, `B ∪ C`, `B ∪ D`. The `k - 1` parts of size two use all
of `A` or all of `B`, and all of `C` or all of `D`, so one vertex of the large part has no colour left.

## Provenance

The graph and its choice number are due to H. Enomoto, K. Ohba, K. Ota and J. Sakamoto, *Choice number
of some complete multi-partite graphs*, Discrete Math. 244 (2002), 55–66. The lists are as in J. Noel,
*Choosability of graphs with bounded order: Ohba's conjecture and beyond*, arXiv:1309.0225,
Proposition 3.6. The use for excluded `K₂,ₜ` and the formalization are by Claude.
-/

namespace Outerplanar.Wecc.Dichotomy

open SimpleGraph Finset

variable {s : ℕ}

/-- The vertices of `K₄,₂,…,₂` with `2s` parts. -/
abbrev V42 (s : ℕ) : Type := (Fin (2 * s - 1) × Bool) ⊕ (Bool × Bool)

/-- The part of a vertex; `none` is the part of size four. -/
def part42 : V42 s → Option (Fin (2 * s - 1)) := Sum.elim (fun p => some p.1) fun _ => none

/-- The complete multipartite graph `K₄,₂,…,₂` with `2s` parts. -/
def K42 (s : ℕ) : SimpleGraph (V42 s) where
  Adj a b := part42 a ≠ part42 b
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

instance : DecidableRel (K42 s).Adj := fun a b => inferInstanceAs (Decidable (part42 a ≠ part42 b))

theorem card_V42 (hs : 1 ≤ s) : Fintype.card (V42 s) = 4 * s + 2 := by
  simp; omega

theorem colorable_K42 (hs : 1 ≤ s) : (K42 s).Colorable (2 * s) := by
  have h : (K42 s).Coloring (Option (Fin (2 * s - 1))) := Coloring.mk part42 fun h => h
  have := h.colorable
  rwa [Fintype.card_option, Fintype.card_fin, Nat.sub_add_cancel (by omega)] at this

/-- The lists of size `2s` without a colouring. -/
def list42 : ListAssignment (V42 s) := Sum.elim
  (fun p => Ico (2 * s * p.2.toNat) (2 * s * p.2.toNat + 2 * s))
  fun q => Ico (s * q.1.toNat) (s * q.1.toNat + s) ∪
    Ico (2 * s + s * q.2.toNat) (2 * s + s * q.2.toNat + s)

theorem card_list42 : IsNListAssignment (list42 (s := s)) (2 * s) := by
  rintro (⟨j, b⟩ | ⟨x, y⟩)
  · simp [list42]
  · have hd : Disjoint (Ico (s * x.toNat) (s * x.toNat + s))
        (Ico (2 * s + s * y.toNat) (2 * s + s * y.toNat + s)) := by
      rw [Finset.disjoint_left]
      intro c h1 h2
      rw [mem_Ico] at h1 h2
      cases x <;> cases y <;> simp at h1 h2 <;> omega
    simp only [list42, Sum.elim_inr]
    rw [card_union_of_disjoint hd, Nat.card_Ico, Nat.card_Ico]
    omega

/-- `2s - 1` different colours in an interval of size `2s` fill one of its halves. -/
theorem exists_half (hs : 1 ≤ s) (b : ℕ) {g : Fin (2 * s - 1) → ℕ} (hg : Function.Injective g)
    (h : ∀ j, g j ∈ Ico b (b + 2 * s)) :
    ∃ x : Bool, ∀ c ∈ Ico (b + s * x.toNat) (b + s * x.toNat + s), ∃ j, g j = c := by
  by_contra! hn
  obtain ⟨c, hc, hc'⟩ := hn false
  obtain ⟨d, hd, hd'⟩ := hn true
  simp only [Bool.toNat_false, Bool.toNat_true, mem_Ico] at hc hd
  have hsub : univ.image g ⊆ ((Ico b (b + 2 * s)).erase c).erase d := by
    intro y hy
    obtain ⟨j, -, rfl⟩ := mem_image.mp hy
    exact mem_erase.mpr ⟨hd' j, mem_erase.mpr ⟨hc' j, h j⟩⟩
  have := card_le_card hsub
  rw [card_image_of_injective _ hg, card_univ, Fintype.card_fin, card_erase_of_mem, card_erase_of_mem,
    Nat.card_Ico] at this
  · omega
  · rw [mem_Ico]; omega
  · rw [mem_erase, mem_Ico]; omega

/-- **`K₄,₂,…,₂` with an even number `k` of parts is not `k`-choosable.** -/
theorem not_choosable_K42 (hs : 1 ≤ s) : ¬ (K42 s).Choosable (2 * s) := by
  intro h
  obtain ⟨f, hf⟩ := card_pos.mp (h _ card_list42)
  obtain ⟨hL, hp⟩ := mem_colorings.mp hf
  have hi (b : Bool) : Function.Injective fun j => f (.inl (j, b)) := by
    intro i j hij
    by_contra hne
    exact hp (v := .inl (i, b)) (w := .inl (j, b)) (by simpa [K42, part42] using hne) hij
  obtain ⟨x, hx⟩ := exists_half hs 0 (hi false) fun j => by
    simpa [list42] using hL (.inl (j, false))
  obtain ⟨y, hy⟩ := exists_half hs (2 * s) (hi true) fun j => by
    simpa [list42] using hL (.inl (j, true))
  have hv := hL (.inr (x, y))
  simp only [list42, Sum.elim_inr, mem_union] at hv
  have hne (j b) : f (.inl (j, b)) ≠ f (.inr (x, y)) := hp (by simp [K42, part42])
  rcases hv with hv | hv
  · obtain ⟨j, hj⟩ := hx _ (by simpa using hv)
    exact hne _ _ hj
  · obtain ⟨j, hj⟩ := hy _ hv
    exact hne _ _ hj

theorem not_eccAt_K42 (hs : 1 ≤ s) : ¬ (K42 s).ECCAt (2 * s) :=
  not_ecc_of_colorable_of_not_choosable (colorable_K42 hs) (not_choosable_K42 hs)

/-- A minor has at most as many vertices as the graph. -/
theorem card_le_of_isMinor {V W : Type} [Fintype V] [Fintype W] {H : SimpleGraph W}
    {G : SimpleGraph V} (h : IsMinor H G) : Fintype.card W ≤ Fintype.card V := by
  obtain ⟨B, hn, hd, -⟩ := h
  choose f hf using hn
  refine Fintype.card_le_of_injective f fun w w' e => ?_
  by_contra hne
  exact hd w w' hne _ (hf w) (e ▸ hf w')

/-- For even `k ≥ 2` and `t ≥ 2k + 1`, excluding `K₂,ₜ` does not give `k`-ECC. -/
theorem exists_not_eccAt_of_even {k t : ℕ} (hk : 2 ≤ k) (he : Even k) (ht : 2 * k + 1 ≤ t) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G ∧
      ¬ IsTopMinor (completeBipartiteGraph (Fin 2) (Fin t)) G ∧ ¬ G.ECCAt k := by
  obtain ⟨s, rfl⟩ := he
  have hs : 1 ≤ s := by omega
  have hm : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) (K42 s) := fun h => by
    have := card_le_of_isMinor h
    rw [card_V42 hs, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at this
    omega
  exact ⟨V42 s, inferInstance, inferInstance, K42 s, inferInstance, hm,
    fun h => hm (HasTopK2t.of_isTopMinor h).isMinor, by rw [← two_mul]; exact not_eccAt_K42 hs⟩

/-- **A uniform threshold is at least linear in `t`.** If all finite graphs without a `K₂,ₜ` minor are
`k`-ECC for every `k ≥ K`, then `t ≤ 2K + 2`. -/
theorem le_threshold {K t : ℕ} (hK : 1 ≤ K)
    (h : ∀ k ≥ K, ClassECCAt
      (fun G => ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G) k) : t ≤ 2 * K + 2 := by
  by_contra! ht
  obtain ⟨k, hk, hk', he⟩ : ∃ k, K ≤ k ∧ k ≤ K + 1 ∧ Even k := by
    rcases Nat.even_or_odd K with e | e
    · exact ⟨K, le_rfl, by omega, e⟩
    · exact ⟨K + 1, by omega, le_rfl, e.add_one⟩
  have hk2 : 2 ≤ k := by obtain ⟨r, rfl⟩ := he; omega
  obtain ⟨V, _, _, G, _, hm, -, hn⟩ := exists_not_eccAt_of_even (t := t) hk2 he (by omega)
  exact hn (h k hk G hm)

/-- The same for topological minors. -/
theorem le_threshold_top {K t : ℕ} (hK : 1 ≤ K)
    (h : ∀ k ≥ K, ClassECCAt
      (fun G => ¬ IsTopMinor (completeBipartiteGraph (Fin 2) (Fin t)) G) k) : t ≤ 2 * K + 2 :=
  le_threshold hK fun k hk _ _ _ G _ hG =>
    h k hk G fun hT => hG (HasTopK2t.of_isTopMinor hT).isMinor

end Outerplanar.Wecc.Dichotomy

#print axioms Outerplanar.Wecc.Dichotomy.not_eccAt_K42
#print axioms Outerplanar.Wecc.Dichotomy.le_threshold
#print axioms Outerplanar.Wecc.Dichotomy.le_threshold_top
