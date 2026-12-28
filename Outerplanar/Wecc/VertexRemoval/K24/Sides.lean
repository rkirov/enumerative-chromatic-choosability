/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.VertexRemoval.K24.Ends

/-!
# Minimal sides link every pair of the separator twice

Let `S` be a side as in `exists_minimal`, in a stuck graph without a `K₂,₄` minor.

* `end_dp`: `S` links any two vertices of its separator twice in parallel;
* `no_two`: hence two such separations cannot exist: a minimal side `S` and a minimal side `S'` on
  the other side of `S`, joined by two disjoint paths, give a `K₂,₄` minor.

See `Outerplanar/Wecc/VertexRemoval.md`, §6. Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.VertexRemoval.K24

open Finset Relation Outerplanar.Wecc.Dichotomy

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableEq V]

theorem Conn.exists_adj {S : Finset V} (cS : Conn G S) {z s : V} (hz : z ∈ S) (hs : s ∈ S)
    (hne : s ≠ z) : ∃ w ∈ S, G.Adj z w := by
  by_contra hno
  push Not at hno
  exact hne (cS.induct (P := fun y => y = z) hz rfl (fun a _ b hb hab e =>
    absurd (e ▸ hab) (hno b hb)) s hs)

theorem big_single {x : V} (h : 4 ≤ (nbd G {x}).card) : Big G {x} := ⟨conn_singleton G x, h⟩

section End

variable {S F : Finset V}

/-- A minimal side. -/
structure MinSide (G : SimpleGraph V) (S F : Finset V) : Prop where
  full : Full G S F
  big : ∃ W ⊆ S, Big G W
  min : ∀ W ⊆ S, Big G W → nbd G S ⊆ nbd G W

variable (h : MinSide G S F)

include h

theorem MinSide.cases {z w : V} (hz : z ∈ S) (hw : G.Adj z w) : w ∈ S ∨ w ∈ nbd G S := by
  by_cases hwS : w ∈ S
  · exact Or.inl hwS
  · exact Or.inr (mem_nbd.mpr ⟨hwS, z, hz, hw⟩)

theorem MinSide.big_adj {x : V} (hx : x ∈ S) (h4 : 4 ≤ (nbd G {x}).card) :
    ∀ c ∈ nbd G S, G.Adj x c := fun _ hc =>
  mem_nb.mp (h.min {x} (singleton_subset_iff.mpr hx) (big_single h4) hc)

/-- A side with exactly one vertex `x` of degree at least 4 is impossible if the separator has three
vertices. -/
theorem MinSide.lone_false (hs : Stuck G) (hG : Free G) (h3 : (nbd G S).card = 3) {x : V}
    (hx : x ∈ S) (h4 : 4 ≤ (nbd G {x}).card)
    (hlow : ∀ z ∈ S, z ≠ x → (nbd G {z}).card ≤ 3) : False := by
  have hxC := h.big_adj hx h4
  -- a neighbour of `x` in `S` has no other neighbour in `S`
  have hA : ∀ z ∈ S, G.Adj x z → ∀ z' ∈ S, G.Adj z z' → z' = x := by
    intro z hz hxz z' hz' hzz
    by_contra hne
    have hlow' := hlow z' hz' hne
    have hlz := hlow z hz hxz.ne'
    have hxN : x ∈ nbd G {z} := mem_nb.mpr hxz.symm
    have hzN : z' ∈ nbd G {z} := mem_nb.mpr hzz
    rcases hs.fact z hlz with ⟨u, v, hu, hv, huv, hna, hu4, hv4⟩ | ⟨hz3, hind⟩
    · -- the two big neighbours are adjacent
      have hzu : ∀ u, 4 ≤ (nbd G {u}).card → u ≠ z' := fun u hu e => by subst e; omega
      have key : ∀ u, G.Adj z u → 4 ≤ (nbd G {u}).card → u = x ∨ u ∈ nbd G S := fun u hu hu4 => by
        rcases h.cases hz hu with hu' | hu'
        · by_contra hno
          rw [not_or] at hno
          have := hlow u hu' hno.1
          omega
        · exact Or.inr hu'
      have hx1 : u = x ∨ v = x := by
        by_contra hno
        rw [not_or] at hno
        have hsub : ({z', x, u, v} : Finset V) ⊆ nbd G {z} := by
          intro w hw
          simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl
          exacts [hzN, hxN, mem_nb.mpr hu, mem_nb.mpr hv]
        have hc : ({z', x, u, v} : Finset V).card = 4 := by
          rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · simpa using huv
          · simp [Ne.symm hno.1, Ne.symm hno.2]
          · simp [hne, (hzu u hu4).symm, (hzu v hv4).symm]
        have := card_le_card hsub
        omega
      rcases hx1 with rfl | rfl
      · exact hna (hxC v ((key v hv hv4).resolve_left huv.symm))
      · exact hna (hxC u ((key u hu hu4).resolve_left huv)).symm
    · -- the pair `{z, z'}` is big, and is not adjacent to the whole separator
      have hz'3 : (nbd G {z'}).card = 3 := by
        rcases hs.fact z' hlow' with ⟨u, v, hu, hv, huv, -, hu4, hv4⟩ | ⟨h, -⟩
        · have hzu : ∀ u, 4 ≤ (nbd G {u}).card → u ≠ z := fun u hu e => by subst e; omega
          have hsub : ({z, u, v} : Finset V) ⊆ nbd G {z'} := by
            intro w hw
            simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl | rfl
            exacts [mem_nb.mpr hzz.symm, mem_nb.mpr hu, mem_nb.mpr hv]
          have hc : ({z, u, v} : Finset V).card = 3 := by
            rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
            · simpa using huv
            · simp [(hzu u hu4).symm, (hzu v hv4).symm]
          have := card_le_card hsub
          omega
        · exact h
      have hsub : (nbd G {z}).erase z' ∪ (nbd G {z'}).erase z ⊆ nbd G {z, z'} := by
        intro w hw
        rw [mem_nbd]
        rcases mem_union.mp hw with hw | hw
        · obtain ⟨h1, h2⟩ := mem_erase.mp hw
          have h2 := mem_nb.mp h2
          exact ⟨by simp [h1, h2.ne'], z, by simp, h2⟩
        · obtain ⟨h1, h2⟩ := mem_erase.mp hw
          have h2 := mem_nb.mp h2
          exact ⟨by simp [h1, h2.ne'], z', by simp, h2⟩
      have hdis : Disjoint ((nbd G {z}).erase z') ((nbd G {z'}).erase z) := by
        rw [disjoint_left]
        intro w hw hw'
        exact hind z' w hzz (mem_nb.mp (mem_of_mem_erase hw)) (mem_nb.mp (mem_of_mem_erase hw'))
      have hcard : 4 ≤ (nbd G {z, z'}).card := by
        refine le_trans ?_ (card_le_card hsub)
        rw [card_union_of_disjoint hdis, card_erase_of_mem hzN,
          card_erase_of_mem (mem_nb.mpr hzz.symm)]
        omega
      have hC := h.min {z, z'} (insert_subset hz (singleton_subset_iff.mpr hz'))
        ⟨conn_pair hzz, hcard⟩
      -- the separator misses the neighbours of `z`
      have hsub' : nbd G S ⊆ (nbd G {z'}).erase z := by
        intro c hc
        obtain ⟨hc1, y, hy, hyc⟩ := mem_nbd.mp (hC hc)
        simp only [mem_insert, mem_singleton, not_or] at hc1 hy
        rcases hy with rfl | rfl
        · exact absurd (hxC c hc) (hind x c hxz.symm hyc)
        · exact mem_erase.mpr ⟨hc1.1, mem_nb.mpr hyc⟩
      have := card_le_card hsub'
      rw [card_erase_of_mem (mem_nb.mpr hzz.symm)] at this
      omega
  have hB : ∀ z ∈ S, z = x ∨ G.Adj x z := by
    refine h.full.cS.induct hx (Or.inl rfl) fun a ha b hb hab hP => ?_
    rcases hP with rfl | hP
    · exact Or.inr hab
    · exact Or.inl (hA a ha hP b hb hab)
  have hD : ∀ z ∈ S, G.Adj x z → ∃ u v, u ∈ nbd G S ∧ v ∈ nbd G S ∧ u ≠ v ∧ ¬ G.Adj u v ∧
      G.Adj z u ∧ G.Adj z v ∧ 4 ≤ (nbd G {u}).card ∧ 4 ≤ (nbd G {v}).card ∧
      ∀ w, G.Adj z w → w = x ∨ w = u ∨ w = v := by
    intro z hz hxz
    have hlz := hlow z hz hxz.ne'
    have hzN : ∀ w, G.Adj z w → w = x ∨ w ∈ nbd G S := fun w hw =>
      (h.cases hz hw).imp (fun h' => hA z hz hxz w h' hw) id
    rcases hs.fact z hlz with ⟨u, v, hu, hv, huv, hna, hu4, hv4⟩ | ⟨hz3, hind⟩
    · have hux : u ≠ x := by
        rintro rfl
        exact hna (hxC v ((hzN v hv).resolve_left huv.symm))
      have hvx : v ≠ x := by
        rintro rfl
        exact hna (hxC u ((hzN u hu).resolve_left huv)).symm
      refine ⟨u, v, (hzN u hu).resolve_left hux, (hzN v hv).resolve_left hvx, huv, hna, hu, hv, hu4,
        hv4, ?_⟩
      have hsub : ({x, u, v} : Finset V) ⊆ nbd G {z} := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        exacts [mem_nb.mpr hxz.symm, mem_nb.mpr hu, mem_nb.mpr hv]
      have hc : ({x, u, v} : Finset V).card = 3 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simpa using huv
        · simp [hux.symm, hvx.symm]
      have he := eq_of_subset_of_card_le hsub (by omega)
      intro w hw
      have := mem_nb.mpr hw
      rw [← he] at this
      simpa using this
    · exfalso
      have : ∃ w ∈ nbd G {z}, w ≠ x := by
        by_contra hno
        push Not at hno
        have := card_le_one.mpr fun a ha b hb => (hno a ha).trans (hno b hb).symm
        omega
      obtain ⟨w, hw, hwx⟩ := this
      have hw := mem_nb.mp hw
      exact hind x w hxz.symm hw (hxC w ((hzN w hw).resolve_left hwx))
  have hE : ∃ z ∈ S, G.Adj x z := by
    by_contra hno
    push Not at hno
    have : nbd G {x} ⊆ nbd G S := fun w hw =>
      (h.cases hx (mem_nb.mp hw)).resolve_left fun h' => hno w h' (mem_nb.mp hw)
    have := card_le_card this
    omega
  obtain ⟨z, hz, hxz⟩ := hE
  have hFx : ∀ y ∈ S, y ∉ F := fun y hy hy' => disjoint_left.mp h.full.disj hy hy'
  have hu : ∀ z' ∈ S, G.Adj x z' → z' = z := by
    intro z' hz' hxz'
    by_contra hne
    obtain ⟨u, v, hu, hv, huv, -, hzu, hzv, -⟩ := hD z hz hxz
    obtain ⟨u', v', hu', hv', huv', -, hzu', hzv', -⟩ := hD z' hz' hxz'
    -- a common vertex `e` of the separator
    have : ∃ e ∈ nbd G S, G.Adj z e ∧ G.Adj z' e := by
      by_contra hno
      push Not at hno
      have hsub : ({u, v} : Finset V) ∪ {u', v'} ⊆ nbd G S := by
        intro w hw
        simp only [mem_union, mem_insert, mem_singleton] at hw
        rcases hw with (rfl | rfl) | (rfl | rfl) <;> assumption
      have hdis : Disjoint ({u, v} : Finset V) {u', v'} := by
        rw [disjoint_left]
        intro w hw hw'
        simp only [mem_insert, mem_singleton] at hw hw'
        have h1 : w ∈ nbd G S ∧ G.Adj z w := by rcases hw with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
        have h2 : G.Adj z' w := by rcases hw' with rfl | rfl <;> assumption
        exact hno w h1.1 h1.2 h2
      have := card_le_card hsub
      rw [card_union_of_disjoint hdis, card_pair huv, card_pair huv'] at this
      omega
    obtain ⟨e, he, hze, hze'⟩ := this
    have hc2 : ((nbd G S).erase e).card = 2 := by rw [card_erase_of_mem he]; omega
    obtain ⟨f, g, hfg, hfgC⟩ := card_eq_two.mp hc2
    have hf : f ∈ (nbd G S).erase e := by rw [hfgC]; simp
    have hg : g ∈ (nbd G S).erase e := by rw [hfgC]; simp
    obtain ⟨hfe, hfC⟩ := mem_erase.mp hf
    obtain ⟨hge, hgC⟩ := mem_erase.mp hg
    have hCF : ∀ c ∈ nbd G S, c ∈ nbd G F := fun c hc => h.full.eq ▸ hc
    have hCS : ∀ c ∈ nbd G S, ∀ s ∈ S, c ≠ s := fun c hc s hs' e => notMem_of_mem_nbd hc (e ▸ hs')
    have cP : Conn G ({e} ∪ F) := (conn_singleton G e).union h.full.cF (tch_of_mem_nbd (hCF e he))
    have dP : ∀ w, w ≠ e → w ∉ F → Disjoint ({e} ∪ F) {w} := fun w h1 h2 => by
      rw [disjoint_singleton_right, mem_union, not_or, mem_singleton]
      exact ⟨h1, h2⟩
    have hd1 : Dbl G {x} ({e} ∪ F) {z} {z'} := by
      refine ⟨conn_singleton G x, cP, conn_singleton G z, conn_singleton G z',
        (dP x (hCS e he x hx).symm (hFx x hx)).symm, disjoint_singleton.mpr hxz.ne,
        disjoint_singleton.mpr hxz'.ne, dP z (hCS e he z hz).symm (hFx z hz),
        dP z' (hCS e he z' hz').symm (hFx z' hz'), disjoint_singleton.mpr (Ne.symm hne),
        ⟨x, by simp, z, by simp, hxz⟩, ⟨x, by simp, z', by simp, hxz'⟩, ⟨e, by simp, z, by simp,
        hze.symm⟩, ⟨e, by simp, z', by simp, hze'.symm⟩⟩
    have hd2 : Dbl G {x} ({e} ∪ F) {f} {g} := by
      refine ⟨conn_singleton G x, cP, conn_singleton G f, conn_singleton G g, hd1.dAP,
        disjoint_singleton.mpr (hxC f hfC).ne, disjoint_singleton.mpr (hxC g hgC).ne,
        dP f hfe (notMem_of_mem_nbd (hCF f hfC)), dP g hge (notMem_of_mem_nbd (hCF g hgC)),
        disjoint_singleton.mpr hfg, ⟨x, by simp, f, by simp, hxC f hfC⟩,
        ⟨x, by simp, g, by simp, hxC g hgC⟩,
        (tch_of_mem_nbd (hCF f hfC)).symm.mono subset_union_right subset_rfl,
        (tch_of_mem_nbd (hCF g hgC)).symm.mono subset_union_right subset_rfl⟩
    exact hd1.false hG hd2 (disjoint_singleton.mpr (hCS f hfC z hz).symm)
      (disjoint_singleton.mpr (hCS g hgC z hz).symm) (disjoint_singleton.mpr (hCS f hfC z' hz').symm)
      (disjoint_singleton.mpr (hCS g hgC z' hz').symm)
  obtain ⟨a, b, ha, hb, hab, hna, hza, hzb, ha4, hb4, hzN⟩ := hD z hz hxz
  have hc1 : (((nbd G S).erase a).erase b).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb⟩), card_erase_of_mem ha]
    omega
  obtain ⟨c, hc⟩ := card_eq_one.mp hc1
  refine pair_false hs hG (c := c) hab hxz.ne hna (fun w hw => ?_) hzN (hxC a ha) (hxC b hb) hza hzb
    ha4 hb4 h.full.cF (h.full.eq ▸ ha) (h.full.eq ▸ hb) (hFx x hx) (hFx z hz)
  rcases h.cases hx hw with hw' | hw'
  · exact Or.inr (Or.inr (Or.inr (hu w hw' hw)))
  · by_cases h1 : w = a
    · exact Or.inl h1
    by_cases h2 : w = b
    · exact Or.inr (Or.inl h2)
    have : w ∈ ((nbd G S).erase a).erase b := mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hw'⟩⟩
    rw [hc] at this
    exact Or.inr (Or.inr (Or.inl (mem_singleton.mp this)))

/-- A side whose vertices all have degree at most 3: `K₃,₃` without a vertex. -/
theorem MinSide.low (hs : Stuck G) (h3 : (nbd G S).card = 3)
    (hlow : ∀ z ∈ S, (nbd G {z}).card ≤ 3) :
    ∀ a ∈ nbd G S, ∀ b ∈ nbd G S, a ≠ b → DP G S a b := by
  have hCS : ∀ c ∈ nbd G S, ∀ s ∈ S, c ≠ s := fun c hc s hs' e => notMem_of_mem_nbd hc (e ▸ hs')
  -- the neighbours of a vertex of an edge in `S`
  have hdeg : ∀ z ∈ S, ∀ z' ∈ S, G.Adj z z' → (nbd G {z}).card = 3 ∧
      ((∀ u v, G.Adj z u → G.Adj z v → ¬ G.Adj u v) ∨
        ∀ w, G.Adj z w → w = z' ∨ w ∈ nbd G S) := by
    intro z hz z' hz' hzz
    rcases hs.fact z (hlow z hz) with ⟨u, v, hu, hv, huv, -, hu4, hv4⟩ | ⟨h, hi⟩
    · have key : ∀ u, G.Adj z u → 4 ≤ (nbd G {u}).card → u ∈ nbd G S := fun u hu hu4 =>
        (h.cases hz hu).resolve_left fun h' => by have := hlow u h'; omega
      have huC := key u hu hu4
      have hvC := key v hv hv4
      have hsub : ({z', u, v} : Finset V) ⊆ nbd G {z} := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        exacts [mem_nb.mpr hzz, mem_nb.mpr hu, mem_nb.mpr hv]
      have hc : ({z', u, v} : Finset V).card = 3 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simpa using huv
        · simp [(hCS u huC z' hz').symm, (hCS v hvC z' hz').symm]
      have he := eq_of_subset_of_card_le hsub (by have := hlow z hz; omega)
      refine ⟨by rw [← he, hc], Or.inr fun w hw => ?_⟩
      have := mem_nb.mpr hw
      rw [← he] at this
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl | rfl
      exacts [Or.inl rfl, Or.inr huC, Or.inr hvC]
    · exact ⟨h, Or.inl hi⟩
  -- an edge in `S` is in no triangle
  have htri : ∀ z ∈ S, ∀ z' ∈ S, G.Adj z z' → ∀ t, G.Adj z t → ¬ G.Adj z' t := by
    intro z hz z' hz' hzz t hzt hz't
    have h1 := ((hdeg z hz z' hz' hzz).2).resolve_left fun hi => hi z' t hzz hzt hz't
    have h2 := ((hdeg z' hz' z hz hzz.symm).2).resolve_left fun hi => hi z t hzz.symm hz't hzt
    have hSe : S ⊆ {z, z'} := by
      intro y hy
      have := h.full.cS.induct (P := fun y => y = z ∨ y = z') hz (Or.inl rfl) (fun a ha b hb hab hP => by
        rcases hP with rfl | rfl
        · exact Or.inr ((h1 b hab).resolve_right fun h' => hCS b h' b hb rfl)
        · exact Or.inl ((h2 b hab).resolve_right fun h' => hCS b h' b hb rfl)) y hy
      simpa using this
    obtain ⟨W, hW, cW, bW⟩ := h.big
    have hWS : ∀ w ∈ W, w = z ∨ w = z' := fun w hw => by simpa using hSe (hW hw)
    by_cases hz1 : z ∈ W
    · by_cases hz2 : z' ∈ W
      · have : W = S := subset_antisymm hW (hSe.trans (insert_subset hz1 (singleton_subset_iff.mpr hz2)))
        rw [this] at bW
        omega
      · have : W = {z} := eq_singleton_iff_unique_mem.mpr ⟨hz1, fun w hw =>
          (hWS w hw).resolve_right fun e => hz2 (e ▸ hw)⟩
        rw [this] at bW
        have := hlow z hz
        omega
    · obtain ⟨w, hw⟩ := cW.1
      have hz2 : z' ∈ W := ((hWS w hw).resolve_left fun e => hz1 (e ▸ hw)) ▸ hw
      have : W = {z'} := eq_singleton_iff_unique_mem.mpr ⟨hz2, fun w hw =>
          (hWS w hw).resolve_left fun e => hz1 (e ▸ hw)⟩
      rw [this] at bW
      have := hlow z' hz'
      omega
  -- an edge in `S` sees the whole separator
  have hU : ∀ z ∈ S, ∀ z' ∈ S, G.Adj z z' →
      Disjoint ((nbd G {z}).erase z') ((nbd G {z'}).erase z) ∧
      ((nbd G {z}).erase z').card = 2 ∧ ((nbd G {z'}).erase z).card = 2 ∧
      nbd G S ⊆ (nbd G {z}).erase z' ∪ (nbd G {z'}).erase z := by
    intro z hz z' hz' hzz
    have hdis : Disjoint ((nbd G {z}).erase z') ((nbd G {z'}).erase z) := by
      rw [disjoint_left]
      intro w hw hw'
      exact htri z hz z' hz' hzz w (mem_nb.mp (mem_of_mem_erase hw)) (mem_nb.mp (mem_of_mem_erase hw'))
    have e1 : ((nbd G {z}).erase z').card = 2 := by
      rw [card_erase_of_mem (mem_nb.mpr hzz), (hdeg z hz z' hz' hzz).1]
    have e2 : ((nbd G {z'}).erase z).card = 2 := by
      rw [card_erase_of_mem (mem_nb.mpr hzz.symm), (hdeg z' hz' z hz hzz.symm).1]
    have he : nbd G {z, z'} = (nbd G {z}).erase z' ∪ (nbd G {z'}).erase z := by
      ext w
      simp only [mem_nbd, mem_union, mem_erase, mem_insert, mem_singleton, not_or,
        exists_eq_or_imp, exists_eq_left]
      constructor
      · rintro ⟨⟨h1, h2⟩, h | h⟩
        exacts [Or.inl ⟨h2, h1, h⟩, Or.inr ⟨h1, h2, h⟩]
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        exacts [⟨⟨h2.1, h1⟩, Or.inl h2.2⟩, ⟨⟨h1, h2.1⟩, Or.inr h2.2⟩]
    refine ⟨hdis, e1, e2, he ▸ h.min {z, z'} (insert_subset hz (singleton_subset_iff.mpr hz'))
      ⟨conn_pair hzz, ?_⟩⟩
    rw [he, card_union_of_disjoint hdis]
    omega
  -- an edge
  have hS2 : ∃ z ∈ S, ∃ z' ∈ S, G.Adj z z' := by
    obtain ⟨W, hW, cW, bW⟩ := h.big
    obtain ⟨z, hz⟩ := cW.1
    by_contra hno
    push Not at hno
    have : W = {z} := eq_singleton_iff_unique_mem.mpr ⟨hz, fun w hw => by
      by_contra hne
      obtain ⟨y, hy, hzy⟩ := cW.exists_adj hz hw hne
      exact hno z (hW hz) y (hW hy) hzy⟩
    rw [this] at bW
    have := hlow z (hW hz)
    omega
  -- the final configuration
  have hfin : ∀ z ∈ S, ∀ z' ∈ S, G.Adj z z' → ∀ t ∈ (nbd G {z'}).erase z, t ∉ nbd G S →
      ∀ a ∈ nbd G S, ∀ b ∈ nbd G S, a ≠ b → DP G S a b := by
    intro z hz z' hz' hzz t ht htC
    obtain ⟨hdis, h1, h2, hC⟩ := hU z hz z' hz' hzz
    obtain ⟨htz, hz't⟩ := mem_erase.mp ht
    have hz't := mem_nb.mp hz't
    have htS : t ∈ S := (h.cases hz' hz't).resolve_right htC
    obtain ⟨-, -, -, hC'⟩ := hU z' hz' t htS hz't
    have hc : (((nbd G {z'}).erase z).erase t).card = 1 := by
      rw [card_erase_of_mem ht]; omega
    obtain ⟨c, hc⟩ := card_eq_one.mp hc
    have hcm : c ∈ ((nbd G {z'}).erase z).erase t := by rw [hc]; simp
    have hz'c : G.Adj z' c := mem_nb.mp (mem_of_mem_erase (mem_of_mem_erase hcm))
    have key : ∀ e ∈ nbd G S, e ≠ c → G.Adj z e ∧ G.Adj t e := by
      intro e he hec
      have hne : e ∉ (nbd G {z'}).erase z := fun h' => by
        have : e ∈ ((nbd G {z'}).erase z).erase t := mem_erase.mpr ⟨hCS e he t htS, h'⟩
        rw [hc] at this
        exact hec (mem_singleton.mp this)
      refine ⟨mem_nb.mp (mem_of_mem_erase ((mem_union.mp (hC he)).resolve_right hne)), ?_⟩
      rcases mem_union.mp (hC' he) with h' | h'
      · exact absurd (mem_erase.mpr ⟨hCS e he z hz, mem_of_mem_erase h'⟩) hne
      · exact mem_nb.mp (mem_of_mem_erase h')
    have hac : ∀ a ∈ nbd G S, c ∈ nbd G S → a ≠ c → DP G S a c := by
      intro a ha hcC hne
      obtain ⟨h1, h2⟩ := key a ha hne
      have hzz' : z ≠ z' := hzz.ne
      refine ⟨{a}, {c, z'}, {z}, {t}, ⟨conn_singleton G a, conn_pair hz'c.symm, conn_singleton G z,
        conn_singleton G t, ?_, disjoint_singleton.mpr h1.ne', disjoint_singleton.mpr h2.ne', ?_, ?_,
        disjoint_singleton.mpr htz.symm, ⟨a, by simp, z, by simp, h1.symm⟩,
        ⟨a, by simp, t, by simp, h2.symm⟩, ⟨z', by simp, z, by simp, hzz.symm⟩,
        ⟨z', by simp, t, by simp, hz't⟩⟩, by simp, by simp, by simp, ?_,
        singleton_subset_iff.mpr hz, singleton_subset_iff.mpr htS⟩
      · simp [hne, hCS a ha z' hz']
      · simp [(hCS c hcC z hz).symm, hzz']
      · simp [(hCS c hcC t htS).symm, hz't.ne']
      · intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem hz'
    intro a ha b hb hab
    by_cases hbc : b = c
    · subst hbc; exact hac a ha hb hab
    by_cases hac' : a = c
    · subst hac'; exact (hac b hb ha hbc).symm
    obtain ⟨h1, h2⟩ := key a ha hac'
    obtain ⟨h3, h4⟩ := key b hb hbc
    exact ⟨{a}, {b}, {z}, {t}, dbl_single hab htz.symm h1.symm h2.symm h3.symm h4.symm, by simp,
      by simp, by simp, by simp, singleton_subset_iff.mpr hz, singleton_subset_iff.mpr htS⟩
  obtain ⟨z, hz, z', hz', hzz⟩ := hS2
  obtain ⟨hdis, h1, h2, hC⟩ := hU z hz z' hz' hzz
  have : ∃ t ∈ (nbd G {z}).erase z' ∪ (nbd G {z'}).erase z, t ∉ nbd G S := by
    by_contra hno
    push Not at hno
    have := card_le_card hno
    rw [card_union_of_disjoint hdis] at this
    omega
  obtain ⟨t, ht, htC⟩ := this
  rcases mem_union.mp ht with ht | ht
  · exact hfin z' hz' z hz hzz.symm t ht htC
  · exact hfin z hz z' hz' hzz t ht htC

/-- **Minimal sides link every pair of the separator twice.** -/
theorem MinSide.dp (hs : Stuck G) (hG : Free G) :
    ∀ a ∈ nbd G S, ∀ b ∈ nbd G S, a ≠ b → DP G S a b := by
  intro a ha b hb hab
  have hsub : ({a, b} : Finset V) ⊆ nbd G S := insert_subset ha (singleton_subset_iff.mpr hb)
  have h2 : 2 ≤ (nbd G S).card := by rw [← card_pair hab]; exact card_le_card hsub
  by_cases h3 : (nbd G S).card = 3
  · by_cases hlow : ∀ z ∈ S, (nbd G {z}).card ≤ 3
    · exact h.low hs h3 hlow a ha b hb hab
    push Not at hlow
    obtain ⟨x, hx, hx4⟩ := hlow
    by_cases hlow : ∀ z ∈ S, z ≠ x → (nbd G {z}).card ≤ 3
    · exact (h.lone_false hs hG h3 hx hx4 hlow).elim
    push Not at hlow
    obtain ⟨z, hz, hzx, hz4⟩ := hlow
    have hx' := h.big_adj hx hx4
    have hz' := h.big_adj hz hz4
    exact ⟨{a}, {b}, {x}, {z}, dbl_single hab hzx.symm (hx' a ha).symm (hz' a ha).symm (hx' b hb).symm
      (hz' b hb).symm, by simp, by simp, by simp, by simp, singleton_subset_iff.mpr hx,
      singleton_subset_iff.mpr hz⟩
  · have hle := h.full.le
    have he : nbd G S = {a, b} :=
      (eq_of_subset_of_card_le hsub (by rw [card_pair hab]; omega)).symm
    refine (strip hs S a b h.full.cS hab he).resolve_right ?_
    rintro ⟨z, rfl⟩
    obtain ⟨W, hW, cW, bW⟩ := h.big
    rw [cW.1.subset_singleton_iff.mp hW] at bW
    omega

end End

/-- **Two big sides do not exist** in a stuck graph without a `K₂,₄` minor. -/
theorem no_two (hs : Stuck G) (hG : Free G) {S₀ F₀ : Finset V} (h₀ : Two G S₀ F₀) : False := by
  obtain ⟨S, F, hSF, -, hmin⟩ := exists_minimal hG h₀
  obtain ⟨S', F', hSF', hS'F, hmin'⟩ := exists_minimal hG hSF.symm
  have h : MinSide G S F := ⟨hSF.1, hSF.2.1, hmin⟩
  have h' : MinSide G S' F' := ⟨hSF'.1, hSF'.2.1, hmin'⟩
  have hd : Disjoint S S' := disjoint_of_subset_right hS'F h.full.disj
  have hCS' : ∀ c ∈ nbd G S, c ∉ S' := fun c hc hc' =>
    notMem_of_mem_nbd (h.full.eq ▸ hc : c ∈ nbd G F) (hS'F hc')
  have hC'S : ∀ c ∈ nbd G S', c ∉ S := fun c hc hc' => by
    obtain ⟨h1, y, hy, hyc⟩ := mem_nbd.mp hc
    exact hCS' y (mem_nbd.mpr ⟨fun hyS => disjoint_left.mp hd hyS hy, c, hc', hyc.symm⟩) hy
  let H := restrict G {z | z ∉ S ∧ z ∉ S'}
  by_cases hcut : ∀ X, Cut H (nbd G S) (nbd G S') X → 2 ≤ X.card
  · obtain ⟨C, dC, hC⟩ := menger 2 H _ _ hcut
    have hin : ∀ i, ∀ z ∈ fs (C i), z ∉ S ∧ z ∉ S' := fun i z hz => by
      obtain ⟨cc, ⟨a, ha, haC⟩, -⟩ := hC i
      exact conn_subset cc haC (P := fun z => z ∉ S ∧ z ∉ S') ⟨notMem_of_mem_nbd ha, hCS' a ha⟩
        (fun p q hpq _ => hpq.2.2) z (mem_fs.mp hz)
    have cc : ∀ i, Conn G (fs (C i)) := fun i =>
      conn_fs (isConn_mono (restrict_le _ _) (hC i).1) ⟨_, (hC i).2.1.choose_spec.2⟩
    have dC' : Disjoint (fs (C 0)) (fs (C 1)) := by
      rw [disjoint_left]
      exact fun z hz hz' =>
        Set.disjoint_left.mp (dC 0 1 (by decide)) (mem_fs.mp hz) (mem_fs.mp hz')
    obtain ⟨a, ha, haC⟩ := (hC 0).2.1
    obtain ⟨a', ha', haC'⟩ := (hC 0).2.2
    obtain ⟨b, hb, hbC⟩ := (hC 1).2.1
    obtain ⟨b', hb', hbC'⟩ := (hC 1).2.2
    have hne : ∀ {x y}, x ∈ C 0 → y ∈ C 1 → x ≠ y := fun hx hy e =>
      disjoint_left.mp dC' (mem_fs.mpr hx) (mem_fs.mpr (e ▸ hy))
    obtain ⟨A, P, L, M, hd1, haA, hbP, hA, hP, hL, hM⟩ := h.dp hs hG a ha b hb (hne haC hbC)
    obtain ⟨A', P', L', M', hd2, haA', hbP', hA', hP', hL', hM'⟩ :=
      h'.dp hs hG a' ha' b' hb' (hne haC' hbC')
    -- pieces in `S`, in `S'` and outside of both are disjoint
    have dCS : ∀ i, ∀ T ⊆ S, Disjoint (fs (C i)) T := fun i T hT => by
      rw [disjoint_left]; exact fun z hz hz' => (hin i z hz).1 (hT hz')
    have dCS' : ∀ i, ∀ T ⊆ S', Disjoint (fs (C i)) T := fun i T hT => by
      rw [disjoint_left]; exact fun z hz hz' => (hin i z hz).2 (hT hz')
    have hAC : ∀ {i a A T}, a ∈ fs (C i) → A ⊆ insert a T → A ⊆ fs (C i) ∪ T := fun ha hA z hz => by
      rcases mem_insert.mp (hA hz) with rfl | h
      exacts [mem_union_left _ ha, mem_union_right _ h]
    have hA1 := hAC (mem_fs.mpr haC) hA
    have hP1 := hAC (mem_fs.mpr hbC) hP
    have hA2 := hAC (mem_fs.mpr haC') hA'
    have hP2 := hAC (mem_fs.mpr hbC') hP'
    have cA : Conn G (A ∪ fs (C 0) ∪ A') :=
      (hd1.cA.union_of_mem (cc 0) haA (mem_fs.mpr haC)).union_of_mem hd2.cA
        (mem_union_right _ (mem_fs.mpr haC')) haA'
    have cP : Conn G (P ∪ fs (C 1) ∪ P') :=
      (hd1.cP.union_of_mem (cc 1) hbP (mem_fs.mpr hbC)).union_of_mem hd2.cP
        (mem_union_right _ (mem_fs.mpr hbC')) hbP'
    have dAP' : Disjoint A P' := by
      rw [disjoint_left]
      intro z hz hz'
      rcases mem_union.mp (hA1 hz) with h1 | h1 <;> rcases mem_union.mp (hP2 hz') with h2 | h2
      · exact disjoint_left.mp dC' h1 h2
      · exact (hin 0 z h1).2 h2
      · exact (hin 1 z h2).1 h1
      · exact disjoint_left.mp hd h1 h2
    have dA'P : Disjoint A' P := by
      rw [disjoint_left]
      intro z hz hz'
      rcases mem_union.mp (hA2 hz) with h1 | h1 <;> rcases mem_union.mp (hP1 hz') with h2 | h2
      · exact disjoint_left.mp dC' h1 h2
      · exact (hin 0 z h1).1 h2
      · exact (hin 1 z h2).2 h1
      · exact disjoint_left.mp hd h2 h1
    have mixC : ∀ {i j : Fin 2} {A : Finset V}, Disjoint (fs (C i)) (fs (C j)) → ∀ {T},
        A ⊆ fs (C j) ∪ T → Disjoint (fs (C i)) T → Disjoint (fs (C i)) A := fun hij _ hA hT =>
      disjoint_of_subset_right hA (disjoint_union_right.mpr ⟨hij, hT⟩)
    have dAPall : Disjoint (A ∪ fs (C 0) ∪ A') (P ∪ fs (C 1) ∪ P') := by
      simp only [disjoint_union_left, disjoint_union_right]
      exact ⟨⟨⟨⟨hd1.dAP, mixC dC' hP1 (dCS 0 S subset_rfl)⟩, dA'P⟩,
        ⟨(mixC dC'.symm hA1 (dCS 1 S subset_rfl)).symm, dC'⟩,
        (mixC dC'.symm hA2 (dCS' 1 S' subset_rfl)).symm⟩,
        ⟨dAP', mixC dC' hP2 (dCS' 0 S' subset_rfl)⟩, hd2.dAP⟩
    -- leaves in one side miss the pole part of the other side
    have hAS' : ∀ {i : Fin 2} {A T}, A ⊆ fs (C i) ∪ S → T ⊆ S' → Disjoint A T := fun hA hT => by
      refine disjoint_of_subset_left hA (disjoint_union_left.mpr ⟨dCS' _ _ hT, ?_⟩)
      exact disjoint_of_subset_right hT hd
    have hA'S : ∀ {i : Fin 2} {A T}, A ⊆ fs (C i) ∪ S' → T ⊆ S → Disjoint A T := fun hA hT => by
      refine disjoint_of_subset_left hA (disjoint_union_left.mpr ⟨dCS _ _ hT, ?_⟩)
      exact disjoint_of_subset_right hT hd.symm
    have e1 : Dbl G (A ∪ fs (C 0) ∪ A') (P ∪ fs (C 1) ∪ P') L M := by
      refine hd1.mono (subset_union_left.trans subset_union_left)
        (subset_union_left.trans subset_union_left) cA cP dAPall ?_ ?_ ?_ ?_ <;>
        simp only [disjoint_union_left]
      · exact ⟨⟨hd1.dAL, dCS 0 L hL⟩, hA'S hA2 hL⟩
      · exact ⟨⟨hd1.dAM, dCS 0 M hM⟩, hA'S hA2 hM⟩
      · exact ⟨⟨hd1.dPL, dCS 1 L hL⟩, hA'S hP2 hL⟩
      · exact ⟨⟨hd1.dPM, dCS 1 M hM⟩, hA'S hP2 hM⟩
    have e2 : Dbl G (A ∪ fs (C 0) ∪ A') (P ∪ fs (C 1) ∪ P') L' M' := by
      refine hd2.mono subset_union_right subset_union_right cA cP dAPall ?_ ?_ ?_ ?_ <;>
        simp only [disjoint_union_left]
      · exact ⟨⟨hAS' hA1 hL', dCS' 0 L' hL'⟩, hd2.dAL⟩
      · exact ⟨⟨hAS' hA1 hM', dCS' 0 M' hM'⟩, hd2.dAM⟩
      · exact ⟨⟨hAS' hP1 hL', dCS' 1 L' hL'⟩, hd2.dPL⟩
      · exact ⟨⟨hAS' hP1 hM', dCS' 1 M' hM'⟩, hd2.dPM⟩
    exact e1.false hG e2 (disj_of_sub hd hL hL') (disj_of_sub hd hL hM') (disj_of_sub hd hM hL')
      (disj_of_sub hd hM hM')
  push Not at hcut
  obtain ⟨X, ⟨L, hLX, hA, hB, hL⟩, hX⟩ := hcut
  have hsub : nbd G (S ∪ L \ (S ∪ S')) ⊆ X \ S' := by
    intro w hw
    obtain ⟨h1, y, hy, hyw⟩ := mem_nbd.mp hw
    simp only [mem_union, mem_sdiff, not_or, not_and, not_not] at h1 hy
    obtain ⟨hwS, hwL⟩ := h1
    rcases hy with hy | ⟨hyL, hyS, hyS'⟩
    · have hwC : w ∈ nbd G S := mem_nbd.mpr ⟨hwS, y, hy, hyw⟩
      exact mem_sdiff.mpr ⟨(hA w hwC).resolve_left fun h => hCS' w hwC (hwL h hwS), hCS' w hwC⟩
    · have hwS' : w ∉ S' := fun hwS' => hB y hyL (mem_nbd.mpr ⟨hyS', w, hwS', hyw.symm⟩)
      refine mem_sdiff.mpr ⟨(hL y hyL w ⟨hyw, ⟨hyS, hyS'⟩, hwS, hwS'⟩).resolve_left fun h => ?_, hwS'⟩
      exact hwS' (hwL h hwS)
  obtain ⟨s', hs'⟩ := h'.full.cS.1
  have := hs.two (S ∪ L \ (S ∪ S')) (h.full.cS.1.mono subset_union_left)
    ⟨s', by simp [hs', disjoint_right.mp hd hs'], fun h => (mem_sdiff.mp (hsub h)).2 hs'⟩
  have h2 := (card_le_card hsub).trans (card_le_card sdiff_subset)
  omega

/-- In a stuck graph without a `K₂,₄` minor, two disjoint big sets are joined by an edge. -/
theorem big_tch (hs : Stuck G) (hG : Free G) {W Y : Finset V} (hW : Big G W) (hY : Big G Y)
    (hd : Disjoint W Y) : Tch G W Y := by
  by_contra hn
  obtain ⟨S, F, h, h1, h2⟩ := full_of_sep hG hW.1 hY.1 hd hn
  exact no_two hs hG ⟨h, ⟨W, h1, hW⟩, Y, h2, hY⟩

end Outerplanar.Wecc.VertexRemoval.K24
