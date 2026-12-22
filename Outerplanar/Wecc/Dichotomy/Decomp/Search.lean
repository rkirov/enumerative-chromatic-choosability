/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Decomp.Basic

/-!
# A graph search, and hitting sets for families of connected sets

Let `G` have no `K₂,ₜ` minor.

* `exists_search`: for a nonempty family of nonempty connected sets there are `Y` and `X`, with at
  most `t + 1` vertices in `X`, such that `Y` contains a member of the family and every member
  avoiding `X` avoids `Y`. The search keeps a connected set `D` of explored vertices; all neighbours
  of the current set `Y`, with at most one exception, touch `D` and `Y`, so there are at most `t` of
  them.
* `exists_hitting`: **the Erdős–Pósa property**. If every packing of members has at most `n` sets,
  then `n (t + 1)` vertices meet every member.

## Provenance

Paper proof: `ai_research_notes/MINOR_DICHOTOMY_STAGE3_PROOF.md`, Lemmas 1 and 2 (Claude,
2026-12-22). The search is in the style of the treewidth bound for `K₂,ₜ`-minor-free graphs of
Bodlaender, van Leeuwen, Tan and Thilikos (1997). The Erdős–Pósa property of connected subgraphs in
graphs of bounded treewidth is standard (Robertson–Seymour, Thomassen).
Formalized by Claude.
-/

namespace Outerplanar.Wecc.Dichotomy

open Finset Relation

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t : ℕ}

/-- The explored set `D` covers `N`: at most one element of `N` is in `D`, and the others have a
neighbour in `D`. -/
structure Covers (G : SimpleGraph V) (D : Set V) (N : Finset V) : Prop where
  conn : IsConn G D
  one : ∀ z ∈ N, ∀ z' ∈ N, z ∈ D → z' ∈ D → z = z'
  nbr : ∀ z ∈ N, z ∈ D ∨ ∃ d ∈ D, G.Adj d z

omit [Fintype V] [DecidableEq V] in
theorem Covers.mono {D : Set V} {N N' : Finset V} (h : Covers G D N) (hN : N' ⊆ N) :
    Covers G D N' :=
  ⟨h.conn, fun z hz z' hz' => h.one z (hN hz) z' (hN hz'), fun z hz => h.nbr z (hN hz)⟩

omit [DecidableEq V] in
/-- A connected set whose neighbourhood is covered has at most `t` neighbours. -/
theorem Covers.card_le (hG : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G) {D : Set V}
    {Y : Finset V} (h : Covers G D (nbd G Y)) (hY : Y.Nonempty) (cY : IsConn G (Y : Set V))
    (hDY : ∀ x ∈ D, x ∉ Y) : (nbd G Y).card ≤ t := by
  classical
  rcases (nbd G Y).eq_empty_or_nonempty with h0 | ⟨z₀, hz₀⟩
  · rw [h0, card_empty]; exact Nat.zero_le t
  have hD : D.Nonempty := by
    rcases h.nbr z₀ hz₀ with h1 | ⟨d, hd, _⟩
    exacts [⟨_, h1⟩, ⟨_, hd⟩]
  have h1 : ((nbd G Y).filter fun z => z ∉ D).card < t := by
    refine card_common_nbd_lt hG hD hY h.conn cY hDY fun z hz => ?_
    obtain ⟨hz1, hz2⟩ := mem_filter.mp hz
    exact ⟨hz2, hz1, (h.nbr z hz1).resolve_left hz2⟩
  have h2 : ((nbd G Y).filter fun z => z ∈ D).card ≤ 1 := by
    refine card_le_one.mpr fun z hz z' hz' => ?_
    obtain ⟨hz1, hz2⟩ := mem_filter.mp hz
    obtain ⟨hz1', hz2'⟩ := mem_filter.mp hz'
    exact h.one z hz1 z' hz1' hz2 hz2'
  have h3 := card_filter_add_card_filter_not (s := nbd G Y) fun z => z ∈ D
  omega

/-- One step of the search: a vertex `y` of `Y` after whose removal the neighbours are still
covered. -/
theorem Covers.step {D : Set V} {Y : Finset V} (h : Covers G D (nbd G Y)) (hY : Y.Nonempty)
    (hDY : ∀ x ∈ D, x ∉ Y) :
    ∃ y ∈ Y, ∃ D' : Set V, Covers G D' (insert y (nbd G Y)) ∧ ∀ x ∈ D', x ∉ Y.erase y := by
  by_cases h1 : ∃ x ∈ nbd G Y, x ∈ D
  · obtain ⟨x, hx, hxD⟩ := h1
    obtain ⟨y, hy, hyx⟩ := (mem_nbd.mp hx).2
    refine ⟨y, hy, D, ⟨h.conn, ?_, ?_⟩, fun z hz hz' => hDY z hz (mem_of_mem_erase hz')⟩
    · intro z hz z' hz' hzD hzD'
      have key : ∀ z ∈ insert y (nbd G Y), z ∈ D → z ∈ nbd G Y := fun z hz hzD =>
        (mem_insert.mp hz).resolve_left fun e => hDY z hzD (e ▸ hy)
      exact h.one z (key z hz hzD) z' (key z' hz' hzD') hzD hzD'
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact Or.inr ⟨x, hxD, hyx.symm⟩
      · exact h.nbr z hz
  push Not at h1
  rcases (nbd G Y).eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · obtain ⟨y, hy⟩ := hY
    refine ⟨y, hy, {y}, ⟨isConn_singleton G y, ?_, ?_⟩, ?_⟩
    · exact fun z _ z' _ hz hz' => (Set.mem_singleton_iff.mp hz).trans
        (Set.mem_singleton_iff.mp hz').symm
    · intro z hz
      rw [h0, insert_empty_eq, mem_singleton] at hz
      exact Or.inl hz
    · rintro x rfl hx
      exact notMem_erase x Y hx
  · obtain ⟨hxY, y, hy, hyx⟩ := mem_nbd.mp hx
    obtain ⟨d, hd, hdx⟩ := (h.nbr x hx).resolve_left (h1 x hx)
    refine ⟨y, hy, D ∪ {x}, ⟨isConn_union h.conn (isConn_singleton G x) hd rfl hdx, ?_, ?_⟩, ?_⟩
    · have key : ∀ z ∈ insert y (nbd G Y), z ∈ D ∪ {x} → z = x := by
        rintro z hz (hzD | hzx)
        · rcases mem_insert.mp hz with rfl | hz
          · exact absurd hy (hDY z hzD)
          · exact absurd hzD (h1 z hz)
        · exact hzx
      exact fun z hz z' hz' hzD hzD' => (key z hz hzD).trans (key z' hz' hzD').symm
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact Or.inr ⟨x, Or.inr rfl, hyx.symm⟩
      · obtain ⟨d', hd', h'⟩ := (h.nbr z hz).resolve_left (h1 z hz)
        exact Or.inr ⟨d', Or.inl hd', h'⟩
    · rintro z (hz | hz) hz'
      · exact hDY z hz (mem_of_mem_erase hz')
      · rw [Set.mem_singleton_iff.mp hz] at hz'
        exact hxY (mem_of_mem_erase hz')

/-- **The search** (Lemma 1). -/
theorem exists_search (hG : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G)
    {F : Finset V → Prop} (hF : ∀ K, F K → K.Nonempty ∧ IsConn G (K : Set V)) {K₀ : Finset V}
    (hK₀ : F K₀) :
    ∃ Y X : Finset V, X.card ≤ t + 1 ∧ (∃ K, F K ∧ K ⊆ Y) ∧
      ∀ K, F K → (∀ x ∈ K, x ∉ X) → ∀ x ∈ K, x ∉ Y := by
  have main : ∀ (n : ℕ) (Y : Finset V) (D : Set V), Y.card = n → IsConn G (Y : Set V) →
      (∃ K, F K ∧ K ⊆ Y) → Covers G D (nbd G Y) → (∀ x ∈ D, x ∉ Y) →
      ∃ Y X : Finset V, X.card ≤ t + 1 ∧ (∃ K, F K ∧ K ⊆ Y) ∧
        ∀ K, F K → (∀ x ∈ K, x ∉ X) → ∀ x ∈ K, x ∉ Y := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro Y D hn cY hK hD hDY
      have hYne : Y.Nonempty := by
        obtain ⟨K, hK, hKY⟩ := hK
        exact (hF K hK).1.mono hKY
      obtain ⟨y, hy, D', hD', hDY'⟩ := hD.step hYne hDY
      by_cases hdone : ∀ K, F K → (∀ x ∈ K, x ∉ insert y (nbd G Y)) → ∀ x ∈ K, x ∉ Y
      · exact ⟨Y, insert y (nbd G Y),
          (card_insert_le _ _).trans (Nat.succ_le_succ (hD.card_le hG hYne cY hDY)), hK, hdone⟩
      push Not at hdone
      obtain ⟨K, hFK, hKX, a, haK, haY⟩ := hdone
      have cK := (hF K hFK).2
      have hKY : K ⊆ Y :=
        subset_of_conn cK (fun z hz hz' => hKX z hz (mem_insert_of_mem hz')) haK haY
      have hKe : K ⊆ Y.erase y := fun z hz =>
        mem_erase.mpr ⟨fun e => hKX z hz (e ▸ mem_insert_self _ _), hKY hz⟩
      have hsub : cpt G (Y.erase y) a ⊆ Y.erase y := cpt_subset (hKe haK)
      have hN : nbd G (cpt G (Y.erase y) a) ⊆ insert y (nbd G Y) := by
        intro z hz
        have h1 := notMem_of_mem_nbd_cpt hz
        obtain ⟨_, w, hw, hwz⟩ := mem_nbd.mp hz
        by_cases hzy : z = y
        · exact hzy ▸ mem_insert_self _ _
        · exact mem_insert_of_mem (mem_nbd.mpr
            ⟨fun h => h1 (mem_erase.mpr ⟨hzy, h⟩), w, mem_of_mem_erase (hsub hw), hwz⟩)
      refine ih _ ?_ (cpt G (Y.erase y) a) D' rfl (isConn_cpt _ _) ⟨K, hFK, ?_⟩ (hD'.mono hN)
        fun x hx hx' => hDY' x hx (hsub hx')
      · rw [← hn]
        exact (card_le_card hsub).trans_lt (card_erase_lt_of_mem hy)
      · intro z hz
        exact mem_cpt.mpr (reflTransGen_mono (by exact_mod_cast hKe) (cK a haK z hz))
  obtain ⟨⟨a, ha⟩, cK⟩ := hF K₀ hK₀
  have h0 : nbd G (cpt G univ a) = ∅ :=
    eq_empty_of_forall_notMem fun z hz => notMem_of_mem_nbd_cpt hz (mem_univ z)
  refine main _ (cpt G univ a) ∅ rfl (isConn_cpt _ _) ⟨K₀, hK₀, fun z hz => ?_⟩ ?_
    fun x hx => absurd hx (Set.notMem_empty x)
  · exact mem_cpt.mpr (reflTransGen_mono (by simp) (cK a ha z hz))
  · rw [h0]
    exact ⟨fun x hx => absurd hx (Set.notMem_empty x), fun z hz => absurd hz (notMem_empty z),
      fun z hz => absurd hz (notMem_empty z)⟩

/-- **The Erdős–Pósa property** (Lemma 2): if packings of members of `F` have at most `n` sets,
then at most `n (t + 1)` vertices meet every member of `F`. -/
theorem exists_hitting (hG : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G) (n : ℕ) :
    ∀ F : Finset V → Prop, (∀ K, F K → K.Nonempty ∧ IsConn G (K : Set V)) →
      (∀ 𝒦 : Finset (Finset V), Packing 𝒦 → (∀ K ∈ 𝒦, F K) → 𝒦.card ≤ n) →
      ∃ X : Finset V, X.card ≤ n * (t + 1) ∧ ∀ K, F K → ∃ x ∈ K, x ∈ X := by
  induction n with
  | zero =>
    intro F _ hn
    refine ⟨∅, by simp, fun K hK => ?_⟩
    have := hn {K} (fun A hA B hB _ _ _ => (mem_singleton.mp hA).trans (mem_singleton.mp hB).symm)
      (fun A hA => (mem_singleton.mp hA) ▸ hK)
    rw [card_singleton] at this
    omega
  | succ n ih =>
    intro F hF hn
    by_cases hne : ∃ K, F K
    swap
    · exact ⟨∅, by simp, fun K hK => absurd ⟨K, hK⟩ hne⟩
    obtain ⟨K₁, hK₁⟩ := hne
    obtain ⟨Y, X₀, hX₀, ⟨K₀, hK₀, hKY⟩, hY⟩ := exists_search hG hF hK₁
    obtain ⟨X₁, hX₁, hhit⟩ := ih (fun K => F K ∧ ∀ x ∈ K, x ∉ X₀) (fun K hK => hF K hK.1) (by
      intro 𝒦 hd hm
      have hoff : ∀ K ∈ 𝒦, ∀ x ∈ K, x ∉ K₀ := fun K hK x hx hx' =>
        hY K (hm K hK).1 (hm K hK).2 x hx (hKY hx')
      have hnot : K₀ ∉ 𝒦 := fun h => by
        obtain ⟨x, hx⟩ := (hF K₀ hK₀).1
        exact hoff K₀ h x hx hx
      have := hn (insert K₀ 𝒦) (by
        intro A hA B hB x hxA hxB
        rcases mem_insert.mp hA with eA | hA' <;> rcases mem_insert.mp hB with eB | hB'
        · exact eA.trans eB.symm
        · exact absurd (eA ▸ hxA) (hoff B hB' x hxB)
        · exact absurd (eB ▸ hxB) (hoff A hA' x hxA)
        · exact hd A hA' B hB' x hxA hxB) (by
        intro A hA
        rcases mem_insert.mp hA with rfl | hA
        exacts [hK₀, (hm A hA).1])
      rw [card_insert_of_notMem hnot] at this
      omega)
    refine ⟨X₀ ∪ X₁, ?_, fun K hK => ?_⟩
    · refine (card_union_le _ _).trans ?_
      rw [Nat.succ_mul]
      omega
    · by_cases h : ∀ x ∈ K, x ∉ X₀
      · obtain ⟨x, hx, hx'⟩ := hhit K ⟨hK, h⟩
        exact ⟨x, hx, mem_union_right _ hx'⟩
      · push Not at h
        obtain ⟨x, hx, hx'⟩ := h
        exact ⟨x, hx, mem_union_left _ hx'⟩

end Outerplanar.Wecc.Dichotomy
