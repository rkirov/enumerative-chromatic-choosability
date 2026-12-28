/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.VertexRemoval.K24.Strip

/-!
# A side with two vertices

* `pair_false`: in a stuck graph without a `K₂,₄` minor there is no side `{x, z}` with adjacent `x`,
  `z`, where `z` has two more neighbours `a`, `b`, and `x` has these two and a third vertex `c`, and
  `a`, `b` are not adjacent and have degree at least 4.

See `Outerplanar/Wecc/VertexRemoval.md`, §6. Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.VertexRemoval.K24

open Finset Relation Outerplanar.Wecc.Dichotomy

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableEq V]

theorem dbl_single {a b x z : V} (hab : a ≠ b) (hxz : x ≠ z) (hax : G.Adj a x) (haz : G.Adj a z)
    (hbx : G.Adj b x) (hbz : G.Adj b z) : Dbl G {a} {b} {x} {z} :=
  ⟨conn_singleton G a, conn_singleton G b, conn_singleton G x, conn_singleton G z,
    disjoint_singleton.mpr hab, disjoint_singleton.mpr hax.ne, disjoint_singleton.mpr haz.ne,
    disjoint_singleton.mpr hbx.ne, disjoint_singleton.mpr hbz.ne, disjoint_singleton.mpr hxz,
    ⟨a, by simp, x, by simp, hax⟩, ⟨a, by simp, z, by simp, haz⟩, ⟨b, by simp, x, by simp, hbx⟩,
    ⟨b, by simp, z, by simp, hbz⟩⟩

/-- The end of the case `S = {x, z}`: the piece `A₀` behind `a` gives the minor. -/
theorem tail_false (hs : Stuck G) (hG : Free G) {x z a b : V} {F A₀ X : Finset V}
    (hab : a ≠ b) (hxz : x ≠ z) (hxa : G.Adj x a) (hxb : G.Adj x b) (hza : G.Adj z a)
    (hzb : G.Adj z b) (h4 : 4 ≤ (nbd G {a}).card)
    (cF : Conn G F) (haF : a ∈ nbd G F) (hbF : b ∈ nbd G F) (hxF : x ∉ F) (hzF : z ∉ F)
    (hxA : x ∉ A₀) (hzA : z ∉ A₀) (haA : a ∉ A₀) (hbA : b ∉ A₀)
    (hxX : x ∉ X) (hzX : z ∉ X) (haX : a ∉ X) (hbX : b ∉ X) (hX : X.card ≤ 1)
    (hN : ∀ w, G.Adj a w → w = x ∨ w = z ∨ w ∈ A₀ ∨ w ∈ X) (hA : nbd G A₀ ⊆ insert a X) :
    False := by
  have haF' := notMem_of_mem_nbd haF
  -- `A₀` is not empty, and `X` is a single vertex
  have hne : A₀.Nonempty := by
    by_contra hno
    rw [not_nonempty_iff_eq_empty] at hno
    subst hno
    have : nbd G {a} ⊆ {x, z} ∪ X := by
      intro w hw
      rcases hN w (mem_nb.mp hw) with rfl | rfl | h | h
      · simp
      · simp
      · simp at h
      · exact mem_union_right _ h
    have h1 := (card_le_card this).trans (card_union_le _ _)
    have h2 : ({x, z} : Finset V).card ≤ 2 := card_le_two
    omega
  have hbN : b ∉ nbd G A₀ := fun h =>
    (mem_insert.mp (hA h)).elim (fun e => hab e.symm) hbX
  have h2 := hs.two _ hne ⟨b, hbA, hbN⟩
  have hNA : nbd G A₀ = insert a X :=
    eq_of_subset_of_card_le hA (by rw [card_insert_of_notMem haX]; omega)
  have hX1 : X.card = 1 := by
    rw [hNA, card_insert_of_notMem haX] at h2
    omega
  obtain ⟨p, rfl⟩ := card_eq_one.mp hX1
  simp only [mem_singleton] at hxX hzX haX hbX hN
  have hpA : p ∉ A₀ := notMem_of_mem_nbd (hNA ▸ by simp : p ∈ nbd G A₀)
  -- the double link between `a` and `p`
  have hcpt : ∀ k ∈ A₀, nbd G (cpt G A₀ k) = {a, p} := fun k hk => by
    have hsub := nbd_cpt_subset (G := G) hk
    rw [hNA] at hsub
    refine eq_of_subset_of_card_le hsub (card_le_two.trans (hs.two _ (conn_cpt _ _).1
      ⟨b, fun h => hbA (cpt_subset hk h), fun h => ?_⟩))
    have := hsub h
    simp only [mem_insert, mem_singleton] at this
    exact this.elim (fun e => hab e.symm) hbX
  have hDP : DP G A₀ a p := by
    obtain ⟨k, hk⟩ := hne
    by_cases hc : ∃ k' ∈ A₀, k' ∉ cpt G A₀ k
    · obtain ⟨k', hk', hkk⟩ := hc
      have t : ∀ k ∈ A₀, Tch G {a} (cpt G A₀ k) ∧ Tch G {p} (cpt G A₀ k) := fun k hk =>
        ⟨tch_of_mem_nbd (by rw [hcpt k hk]; simp), tch_of_mem_nbd (by rw [hcpt k hk]; simp)⟩
      refine ⟨{a}, {p}, cpt G A₀ k, cpt G A₀ k', ⟨conn_singleton G a, conn_singleton G p,
        conn_cpt _ _, conn_cpt _ _, disjoint_singleton.mpr haX,
        disjoint_singleton_left.mpr fun h => haA (cpt_subset hk h),
        disjoint_singleton_left.mpr fun h => haA (cpt_subset hk' h),
        disjoint_singleton_left.mpr fun h => hpA (cpt_subset hk h),
        disjoint_singleton_left.mpr fun h => hpA (cpt_subset hk' h), ?_, (t k hk).1, (t k' hk').1,
        (t k hk).2, (t k' hk').2⟩, mem_singleton_self a, mem_singleton_self p, by simp, by simp,
        cpt_subset hk, cpt_subset hk'⟩
      rw [disjoint_left]
      intro w hw hw'
      exact hkk (cpt_eq_of_mem hk hk' hw hw' ▸ mem_cpt_self A₀ k')
    · push Not at hc
      have he : cpt G A₀ k = A₀ := subset_antisymm (cpt_subset hk) hc
      have cA : Conn G A₀ := he ▸ conn_cpt A₀ k
      refine (strip hs A₀ a p cA haX hNA).resolve_right ?_
      rintro ⟨y, rfl⟩
      have hap : G.Adj a p := by
        by_contra hno
        have : nbd G {a} ⊆ {x, z, y} := by
          intro w hw
          have hw := mem_nb.mp hw
          simp only [mem_insert, mem_singleton]
          rcases hN w hw with h | h | h | rfl
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (mem_singleton.mp h))
          · exact absurd hw hno
        have := (card_le_card this).trans card_le_three
        omega
      have hyc : (nbd G {y}).card ≤ 2 := by rw [hNA]; exact card_le_two
      have hyN : ∀ u, G.Adj y u → u = a ∨ u = p := fun u hu => by
        have := mem_nb.mpr hu
        rw [hNA] at this
        simpa using this
      rcases hs.fact y (by omega) with ⟨u, v, hu, hv, huv, hna, -⟩ | ⟨h3, -⟩
      · rcases hyN u hu with rfl | rfl <;> rcases hyN v hv with rfl | rfl
        · exact huv rfl
        · exact hna hap
        · exact hna hap.symm
        · exact huv rfl
      · omega
  -- the connection from `p` to `b`
  set U := univ \ ({x, z, a} ∪ A₀) with hU
  have memU : ∀ w, w ∈ U ↔ w ≠ x ∧ w ≠ z ∧ w ≠ a ∧ w ∉ A₀ := fun w => by
    simp [hU, not_or]
  have hpU : p ∈ U := (memU p).mpr ⟨Ne.symm hxX, Ne.symm hzX, Ne.symm haX, hpA⟩
  have hbU : b ∈ U := (memU b).mpr ⟨hxb.ne', hzb.ne', hab.symm, hbA⟩
  have hbR : b ∈ cpt G U p := by
    by_contra hbR
    have hFN : ∀ w ∈ F, w ∉ nbd G (cpt G U p ∪ A₀) := by
      intro w hw hwN
      obtain ⟨h1, y, hy, hyw⟩ := mem_nbd.mp hwN
      rw [mem_union, not_or] at h1
      rcases mem_union.mp hy with hy | hy
      · have := notMem_of_mem_nbd_cpt (mem_nbd.mpr ⟨h1.1, y, hy, hyw⟩)
        rw [memU] at this
        push Not at this
        refine h1.2 (this ?_ ?_ ?_)
        · rintro rfl; exact hxF hw
        · rintro rfl; exact hzF hw
        · rintro rfl; exact haF' hw
      · have : w ∈ nbd G A₀ := mem_nbd.mpr ⟨h1.2, y, hy, hyw⟩
        rw [hNA] at this
        simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl
        · exact haF' hw
        · exact h1.1 (mem_cpt_self _ _)
    obtain ⟨-, f, hf, hfa⟩ := mem_nbd.mp haF
    obtain ⟨-, f', hf', hfb⟩ := mem_nbd.mp hbF
    have hfZ : f ∈ cpt G U p ∪ A₀ := by
      rcases hN f hfa.symm with rfl | rfl | h | rfl
      · exact absurd hf hxF
      · exact absurd hf hzF
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_cpt_self _ _)
    rcases mem_union.mp (subset_of_conn cF.2 hFN hf hfZ hf') with h | h
    · exact notMem_of_mem_nbd_cpt (mem_nbd.mpr ⟨hbR, f', h, hfb⟩) hbU
    · exact hbN (mem_nbd.mpr ⟨hbA, f', h, hfb⟩)
  obtain ⟨A, P, L, M, hd, haA', hpP, hAs, hPs, hLs, hMs⟩ := hDP
  have hRU := cpt_subset (G := G) hpU
  have hRA : Disjoint (cpt G U p) (insert a A₀) := by
    rw [disjoint_left]
    intro w hw hw'
    obtain ⟨-, -, h1, h2⟩ := (memU w).mp (hRU hw)
    exact (mem_insert.mp hw').elim h1 h2
  have dAR : Disjoint A (P ∪ cpt G U p) :=
    disjoint_union_right.mpr ⟨hd.dAP, (disj_of_sub hRA subset_rfl hAs).symm⟩
  have cPR := hd.cP.union_of_mem (conn_cpt U p) hpP (mem_cpt_self U p)
  have hd1 : Dbl G A (P ∪ cpt G U p) L M := hd.mono subset_rfl subset_union_left hd.cA cPR dAR
    hd.dAL hd.dAM
    (disjoint_union_left.mpr ⟨hd.dPL, disj_of_sub hRA subset_rfl (hLs.trans (subset_insert _ _))⟩)
    (disjoint_union_left.mpr ⟨hd.dPM, disj_of_sub hRA subset_rfl (hMs.trans (subset_insert _ _))⟩)
  have hout : ∀ y, (y = x ∨ y = z) → y ∉ A ∧ y ∉ P ∪ cpt G U p := by
    intro y hy
    have h1 : y ∉ A₀ ∧ y ≠ a ∧ y ≠ p ∧ y ∉ U := by
      rcases hy with rfl | rfl
      · exact ⟨hxA, hxa.ne, hxX, fun h => ((memU _).mp h).1 rfl⟩
      · exact ⟨hzA, hza.ne, hzX, fun h => ((memU _).mp h).2.1 rfl⟩
    refine ⟨fun h => (mem_insert.mp (hAs h)).elim h1.2.1 h1.1, fun h => ?_⟩
    rcases mem_union.mp h with h | h
    · exact (mem_insert.mp (hPs h)).elim h1.2.2.1 h1.1
    · exact h1.2.2.2 (hRU h)
  have hd2 : Dbl G A (P ∪ cpt G U p) {x} {z} :=
    (dbl_single hab hxz hxa.symm hza.symm hxb.symm hzb.symm).mono (singleton_subset_iff.mpr haA')
      (singleton_subset_iff.mpr (mem_union_right _ hbR)) hd.cA cPR dAR
      (disjoint_singleton_right.mpr (hout x (Or.inl rfl)).1)
      (disjoint_singleton_right.mpr (hout z (Or.inr rfl)).1)
      (disjoint_singleton_right.mpr (hout x (Or.inl rfl)).2)
      (disjoint_singleton_right.mpr (hout z (Or.inr rfl)).2)
  exact hd1.false hG hd2 (disjoint_singleton_right.mpr fun h => hxA (hLs h))
    (disjoint_singleton_right.mpr fun h => hzA (hLs h))
    (disjoint_singleton_right.mpr fun h => hxA (hMs h))
    (disjoint_singleton_right.mpr fun h => hzA (hMs h))

/-- The case `S = {x, z}` is impossible. -/
theorem pair_false (hs : Stuck G) (hG : Free G) {x z a b c : V} {F : Finset V}
    (hab : a ≠ b) (hxz : x ≠ z) (hna : ¬ G.Adj a b)
    (hx : ∀ w, G.Adj x w → w = a ∨ w = b ∨ w = c ∨ w = z)
    (hz : ∀ w, G.Adj z w → w = x ∨ w = a ∨ w = b) (hxa : G.Adj x a) (hxb : G.Adj x b)
    (hza : G.Adj z a) (hzb : G.Adj z b) (h4 : 4 ≤ (nbd G {a}).card) (h4' : 4 ≤ (nbd G {b}).card)
    (cF : Conn G F) (haF : a ∈ nbd G F) (hbF : b ∈ nbd G F) (hxF : x ∉ F) (hzF : z ∉ F) :
    False := by
  let H := restrict G {w | w ≠ x ∧ w ≠ z ∧ w ≠ a ∧ w ≠ b}
  by_cases h : ∀ X, Cut H (nbd G {a} \ {x, z}) (nbd G {b} \ {x, z}) X → 2 ≤ X.card
  · obtain ⟨C, dC, hC⟩ := menger 2 H _ _ h
    have hin : ∀ i, ∀ w ∈ fs (C i), w ≠ x ∧ w ≠ z ∧ w ≠ a ∧ w ≠ b := fun i w hw => by
      obtain ⟨cc, ⟨u, hu, huC⟩, -⟩ := hC i
      obtain ⟨h1, h2⟩ := mem_sdiff.mp hu
      simp only [mem_insert, mem_singleton, not_or] at h2
      exact conn_subset cc huC (P := fun w => w ≠ x ∧ w ≠ z ∧ w ≠ a ∧ w ≠ b)
        ⟨h2.1, h2.2, (mem_nb.mp h1).ne', fun e => hna (e ▸ mem_nb.mp h1)⟩
        (fun p q hpq _ => hpq.2.2) w (mem_fs.mp hw)
    have cc : ∀ i, Conn G (fs (C i)) := fun i =>
      conn_fs (isConn_mono (restrict_le _ _) (hC i).1) ⟨_, (hC i).2.1.choose_spec.2⟩
    have ta : ∀ i, Tch G {a} (fs (C i)) := fun i => by
      obtain ⟨-, ⟨u, hu, huC⟩, -⟩ := hC i
      exact ⟨a, mem_singleton_self a, u, mem_fs.mpr huC, mem_nb.mp (mem_sdiff.mp hu).1⟩
    have tb : ∀ i, Tch G {b} (fs (C i)) := fun i => by
      obtain ⟨-, -, ⟨u, hu, huC⟩⟩ := hC i
      exact ⟨b, mem_singleton_self b, u, mem_fs.mpr huC, mem_nb.mp (mem_sdiff.mp hu).1⟩
    refine (dbl_single hab hxz hxa.symm hza.symm hxb.symm hzb.symm).false hG
      (L' := fs (C 0)) (M' := fs (C 1)) ⟨conn_singleton G a, conn_singleton G b, cc 0, cc 1,
      disjoint_singleton.mpr hab, disjoint_singleton_left.mpr fun h => (hin 0 a h).2.2.1 rfl,
      disjoint_singleton_left.mpr fun h => (hin 1 a h).2.2.1 rfl,
      disjoint_singleton_left.mpr fun h => (hin 0 b h).2.2.2 rfl,
      disjoint_singleton_left.mpr fun h => (hin 1 b h).2.2.2 rfl, ?_, ta 0, ta 1, tb 0, tb 1⟩
      (disjoint_singleton_left.mpr fun h => (hin 0 x h).1 rfl)
      (disjoint_singleton_left.mpr fun h => (hin 1 x h).1 rfl)
      (disjoint_singleton_left.mpr fun h => (hin 0 z h).2.1 rfl)
      (disjoint_singleton_left.mpr fun h => (hin 1 z h).2.1 rfl)
    rw [disjoint_left]
    exact fun w hw hw' => Set.disjoint_left.mp (dC 0 1 (by decide)) (mem_fs.mp hw) (mem_fs.mp hw')
  push Not at h
  obtain ⟨X, ⟨L, hLX, hA, hB, hL⟩, hX⟩ := h
  set U : Finset V := univ \ {x, z, a, b} with hU
  have memU : ∀ w, w ∈ U ↔ w ≠ x ∧ w ≠ z ∧ w ≠ a ∧ w ≠ b := fun w => by simp [hU, not_or]
  have hXU : (X ∩ U).card ≤ 1 := (card_le_card inter_subset_left).trans (by omega)
  have ha' : ∀ w, G.Adj a w → w = x ∨ w = z ∨ w ∈ L ∩ U ∨ w ∈ X ∩ U := by
    intro w hw
    by_cases h1 : w = x
    · exact Or.inl h1
    by_cases h2 : w = z
    · exact Or.inr (Or.inl h2)
    have hwU : w ∈ U := (memU w).mpr ⟨h1, h2, hw.ne', fun e => hna (e ▸ hw)⟩
    refine Or.inr (Or.inr ((hA w (mem_sdiff.mpr ⟨mem_nb.mpr hw, ?_⟩)).imp
      (fun h => mem_inter.mpr ⟨h, hwU⟩) fun h => mem_inter.mpr ⟨h, hwU⟩))
    simp [h1, h2]
  have hb' : ∀ w, G.Adj b w → w ≠ x → w ≠ z → w ∈ U ∧ w ∉ L := by
    intro w hw h1 h2
    refine ⟨(memU w).mpr ⟨h1, h2, fun e => hna (e ▸ hw).symm, hw.ne'⟩, fun hwL => ?_⟩
    exact hB w hwL (mem_sdiff.mpr ⟨mem_nb.mpr hw, by simp [h1, h2]⟩)
  have notU : ∀ {T : Finset V} {w}, (w = x ∨ w = z ∨ w = a ∨ w = b) → w ∉ T ∩ U :=
    fun hw h => by
      obtain ⟨h1, h2, h3, h4⟩ := (memU _).mp (mem_inter.mp h).2
      rcases hw with hw | hw | hw | hw
      exacts [h1 hw, h2 hw, h3 hw, h4 hw]
  have notU' : ∀ {T : Finset V} {w}, (w = x ∨ w = z ∨ w = a ∨ w = b) → w ∉ U \ T :=
    fun hw h => by
      obtain ⟨h1, h2, h3, h4⟩ := (memU _).mp (mem_sdiff.mp h).1
      rcases hw with hw | hw | hw | hw
      exacts [h1 hw, h2 hw, h3 hw, h4 hw]
  by_cases hcL : c ∈ L ∩ U
  · refine tail_false hs hG (a := b) (b := a) (A₀ := U \ (L ∪ X)) (X := X ∩ U) hab.symm hxz hxb hxa hzb
      hza h4' cF hbF haF hxF hzF (notU' (by simp)) (notU' (by simp)) (notU' (by simp))
      (notU' (by simp)) (notU (by simp)) (notU (by simp)) (notU (by simp)) (notU (by simp)) hXU ?_ ?_
    · intro w hw
      by_cases h1 : w = x
      · exact Or.inl h1
      by_cases h2 : w = z
      · exact Or.inr (Or.inl h2)
      obtain ⟨h3, h5⟩ := hb' w hw h1 h2
      by_cases h6 : w ∈ X
      · exact Or.inr (Or.inr (Or.inr (mem_inter.mpr ⟨h6, h3⟩)))
      · refine Or.inr (Or.inr (Or.inl (mem_sdiff.mpr ⟨h3, ?_⟩)))
        rw [mem_union, not_or]
        exact ⟨h5, h6⟩
    · intro w hw
      obtain ⟨hw1, y, hy, hyw⟩ := mem_nbd.mp hw
      obtain ⟨hyU, hy2⟩ := mem_sdiff.mp hy
      rw [mem_union, not_or] at hy2
      have hyU' := (memU y).mp hyU
      by_cases e : w = b
      · exact mem_insert.mpr (Or.inl e)
      refine mem_insert_of_mem ?_
      by_cases e1 : w = x
      · subst e1
        rcases hx y hyw.symm with rfl | rfl | rfl | rfl
        · exact absurd rfl hyU'.2.2.1
        · exact absurd rfl hyU'.2.2.2
        · exact absurd (mem_inter.mp hcL).1 hy2.1
        · exact absurd rfl hyU'.2.1
      by_cases e2 : w = z
      · subst e2
        rcases hz y hyw.symm with rfl | rfl | rfl
        · exact absurd rfl hyU'.1
        · exact absurd rfl hyU'.2.2.1
        · exact absurd rfl hyU'.2.2.2
      by_cases e3 : w = a
      · subst e3
        rcases ha' y hyw.symm with h | h | h | h
        · exact absurd h hyU'.1
        · exact absurd h hyU'.2.1
        · exact absurd (mem_inter.mp h).1 hy2.1
        · exact absurd (mem_inter.mp h).1 hy2.2
      have hwU : w ∈ U := (memU w).mpr ⟨e1, e2, e3, e⟩
      refine mem_inter.mpr ⟨?_, hwU⟩
      by_contra hwX
      have hwL : w ∈ L := by
        by_contra hwL
        exact hw1 (mem_sdiff.mpr ⟨hwU, by rw [mem_union, not_or]; exact ⟨hwL, hwX⟩⟩)
      exact (hL w hwL y ⟨hyw.symm, (memU w).mp hwU, hyU'⟩).elim hy2.1 hy2.2
  · refine tail_false hs hG (a := a) (b := b) (A₀ := L ∩ U) (X := X ∩ U) hab hxz hxa hxb hza hzb h4 cF haF
      hbF hxF hzF (notU (by simp)) (notU (by simp)) (notU (by simp)) (notU (by simp)) (notU (by simp))
      (notU (by simp)) (notU (by simp)) (notU (by simp)) hXU ha' ?_
    intro w hw
    obtain ⟨hw1, y, hy, hyw⟩ := mem_nbd.mp hw
    obtain ⟨hyL, hyU⟩ := mem_inter.mp hy
    have hyU' := (memU y).mp hyU
    by_cases e : w = a
    · exact mem_insert.mpr (Or.inl e)
    refine mem_insert_of_mem ?_
    by_cases e1 : w = x
    · subst e1
      rcases hx y hyw.symm with rfl | rfl | rfl | rfl
      · exact absurd rfl hyU'.2.2.1
      · exact absurd rfl hyU'.2.2.2
      · exact absurd hy hcL
      · exact absurd rfl hyU'.2.1
    by_cases e2 : w = z
    · subst e2
      rcases hz y hyw.symm with rfl | rfl | rfl
      · exact absurd rfl hyU'.1
      · exact absurd rfl hyU'.2.2.1
      · exact absurd rfl hyU'.2.2.2
    by_cases e3 : w = b
    · subst e3
      exact absurd hyL (hb' y hyw.symm hyU'.1 hyU'.2.1).2
    have hwU : w ∈ U := (memU w).mpr ⟨e1, e2, e, e3⟩
    refine mem_inter.mpr ⟨(hL y hyL w ⟨hyw, hyU', (memU w).mp hwU⟩).resolve_left fun h => ?_, hwU⟩
    exact hw1 (mem_inter.mpr ⟨h, hwU⟩)

end Outerplanar.Wecc.VertexRemoval.K24
