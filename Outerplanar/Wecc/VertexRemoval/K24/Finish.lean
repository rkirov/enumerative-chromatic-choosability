/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.VertexRemoval.K24.Sides
import Outerplanar.Wecc.K33Crit

/-!
# The stuck graphs without a `K₂,₄` minor are `K₅` and `K₃,₃`

* `stuck_iso`: a nonempty stuck graph without a `K₂,₄` minor is `K₅` or `K₃,₃`.

By `big_tch` two disjoint connected sets with at least four neighbours each are joined by an edge.
We use this for vertices of degree at least 4 and for edges between two vertices of degree 3.

See `Outerplanar/Wecc/VertexRemoval.md`, §6. Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.VertexRemoval.K24

open Finset Relation Outerplanar.Wecc.Dichotomy

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableEq V]

theorem big_adj (hs : Stuck G) (hG : Free G) {u v : V} (hu : 4 ≤ (nbd G {u}).card)
    (hv : 4 ≤ (nbd G {v}).card) (huv : u ≠ v) : G.Adj u v := by
  obtain ⟨x, hx, y, hy, h⟩ := big_tch hs hG (big_single hu) (big_single hv)
    (disjoint_singleton.mpr huv)
  rwa [mem_singleton.mp hx, mem_singleton.mp hy] at h

/-- A vertex of degree at most 3 has three independent neighbours. -/
theorem low_vertex (hs : Stuck G) (hG : Free G) {z : V} (hz : ¬ 4 ≤ (nbd G {z}).card) :
    (nbd G {z}).card = 3 ∧ ∀ u v, G.Adj z u → G.Adj z v → ¬ G.Adj u v := by
  rcases hs.fact z (by omega) with ⟨u, v, -, -, huv, hna, hu, hv⟩ | h
  · exact absurd (big_adj hs hG hu hv huv) hna
  · exact h

theorem big_edge (hs : Stuck G) (hG : Free G) {z y : V} (hz : ¬ 4 ≤ (nbd G {z}).card)
    (hy : ¬ 4 ≤ (nbd G {y}).card) (h : G.Adj z y) : Big G {z, y} := by
  refine ⟨conn_pair h, ?_⟩
  have h1 := low_vertex hs hG hz
  have h2 := low_vertex hs hG hy
  have hdis : Disjoint ((nbd G {z}).erase y) ((nbd G {y}).erase z) := by
    rw [disjoint_left]
    intro w hw hw'
    exact h1.2 y w h (mem_nb.mp (mem_of_mem_erase hw)) (mem_nb.mp (mem_of_mem_erase hw'))
  have hsub : (nbd G {z}).erase y ∪ (nbd G {y}).erase z ⊆ nbd G {z, y} := by
    intro w hw
    rw [mem_nbd]
    rcases mem_union.mp hw with hw | hw
    · obtain ⟨h1, h2⟩ := mem_erase.mp hw
      have h2 := mem_nb.mp h2
      exact ⟨by simp [h1, h2.ne'], z, by simp, h2⟩
    · obtain ⟨h1, h2⟩ := mem_erase.mp hw
      have h2 := mem_nb.mp h2
      exact ⟨by simp [h1, h2.ne'], y, by simp, h2⟩
  have := card_le_card hsub
  rw [card_union_of_disjoint hdis, card_erase_of_mem (mem_nb.mpr h),
    card_erase_of_mem (mem_nb.mpr h.symm)] at this
  omega

/-- Two edges between vertices of degree 3 are at distance at most 1. -/
theorem edges_adj (hs : Stuck G) (hG : Free G) {z y r s : V} (hz : ¬ 4 ≤ (nbd G {z}).card)
    (hy : ¬ 4 ≤ (nbd G {y}).card) (hzy : G.Adj z y) (hr : ¬ 4 ≤ (nbd G {r}).card)
    (h's : ¬ 4 ≤ (nbd G {s}).card) (hrs : G.Adj r s) (h1 : z ≠ r) (h2 : z ≠ s) (h3 : y ≠ r)
    (h4 : y ≠ s) : G.Adj z r ∨ G.Adj z s ∨ G.Adj y r ∨ G.Adj y s := by
  obtain ⟨x, hx, w, hw, h⟩ := big_tch hs hG (big_edge hs hG hz hy hzy) (big_edge hs hG hr h's hrs)
    (by simp [Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4])
  simp only [mem_insert, mem_singleton] at hx hw
  rcases hx with rfl | rfl <;> rcases hw with rfl | rfl <;> simp [h]

theorem vertex_edge (hs : Stuck G) (hG : Free G) {q r s : V} (hq : 4 ≤ (nbd G {q}).card)
    (hr : ¬ 4 ≤ (nbd G {r}).card) (h's : ¬ 4 ≤ (nbd G {s}).card) (hrs : G.Adj r s) (h1 : q ≠ r)
    (h2 : q ≠ s) : G.Adj q r ∨ G.Adj q s := by
  obtain ⟨x, hx, w, hw, h⟩ := big_tch hs hG (big_single hq) (big_edge hs hG hr h's hrs)
    (by simp [h1, h2])
  simp only [mem_insert, mem_singleton] at hx hw
  subst hx
  rcases hw with rfl | rfl <;> simp [h]

theorem not_big_of_subset {z a b c : V} (h : ∀ w, G.Adj z w → w = a ∨ w = b ∨ w = c) :
    ¬ 4 ≤ (nbd G {z}).card := by
  have : nbd G {z} ⊆ {a, b, c} := fun w hw => by simpa using h w (mem_nb.mp hw)
  have := (card_le_card this).trans card_le_three
  omega

/-- Three known neighbours of a vertex of degree 3 are all of them. -/
theorem all_three {z a b c : V} (hz : (nbd G {z}).card = 3) (ha : G.Adj z a) (hb : G.Adj z b)
    (hc : G.Adj z c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ w, G.Adj z w → w = a ∨ w = b ∨ w = c := by
  have hsub : ({a, b, c} : Finset V) ⊆ nbd G {z} := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    exacts [mem_nb.mpr ha, mem_nb.mpr hb, mem_nb.mpr hc]
  have he := eq_of_subset_of_card_le hsub (by
    rw [hz, card_insert_of_notMem (by simp [hab, hac]), card_pair hbc])
  intro w hw
  have := mem_nb.mpr hw
  rw [← he] at this
  simpa using this

/-- If at most three vertices may be neighbours, one of them is not, then the degree is at most 2. -/
theorem card_two_of {z a b : V} (h : ∀ w, G.Adj z w → w = a ∨ w = b) : (nbd G {z}).card ≤ 2 := by
  have : nbd G {z} ⊆ {a, b} := fun w hw => by simpa using h w (mem_nb.mp hw)
  exact (card_le_card this).trans card_le_two

/-- The vertices far from the edge `zy` of vertices of degree 3. -/
theorem far_vertex (hs : Stuck G) (hG : Free G) {z y a b p q r : V}
    (hzl : ¬ 4 ≤ (nbd G {z}).card) (hyl : ¬ 4 ≤ (nbd G {y}).card) (hzy : G.Adj z y)
    (hz : ∀ w, G.Adj z w → w = y ∨ w = a ∨ w = b) (hy : ∀ w, G.Adj y w → w = z ∨ w = p ∨ w = q)
    (h1 : ¬ G.Adj z r) (h2 : ¬ G.Adj y r) :
    ¬ 4 ≤ (nbd G {r}).card ∧ ∀ w, G.Adj r w → w = a ∨ w = b ∨ w = p ∨ w = q := by
  have hrz : r ≠ z := fun e => h2 (e ▸ hzy.symm)
  have hry : r ≠ y := fun e => h1 (e ▸ hzy)
  have hl : ∀ r, ¬ G.Adj z r → ¬ G.Adj y r → ¬ 4 ≤ (nbd G {r}).card := by
    intro r h1 h2 hb
    have hrz : r ≠ z := fun e => h2 (e ▸ hzy.symm)
    have hry : r ≠ y := fun e => h1 (e ▸ hzy)
    rcases vertex_edge hs hG hb hzl hyl hzy hrz hry with h | h
    exacts [h1 h.symm, h2 h.symm]
  refine ⟨hl r h1 h2, fun w hw => ?_⟩
  have hwz : w ≠ z := fun e => h1 (e ▸ hw).symm
  have hwy : w ≠ y := fun e => h2 (e ▸ hw).symm
  by_cases h3 : G.Adj z w
  · rcases hz w h3 with h | h | h
    exacts [absurd h hwy, Or.inl h, Or.inr (Or.inl h)]
  by_cases h4 : G.Adj y w
  · rcases hy w h4 with h | h | h
    exacts [absurd h hwz, Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h))]
  rcases edges_adj hs hG hzl hyl hzy (hl r h1 h2) (hl w h3 h4) hw hrz.symm hwz.symm hry.symm
    hwy.symm with h | h | h | h
  exacts [absurd h h1, absurd h h3, absurd h h2, absurd h h4]

/-- There is no far vertex, first with one known vertex of degree 3 among `a`, `b`. -/
theorem no_far_aux (hs : Stuck G) (hG : Free G) {z y a b p q r : V}
    (hzl : ¬ 4 ≤ (nbd G {z}).card) (hyl : ¬ 4 ≤ (nbd G {y}).card) (hzy : G.Adj z y)
    (hza : G.Adj z a) (hzb : G.Adj z b) (hyp : G.Adj y p) (hyq : G.Adj y q)
    (hz : ∀ w, G.Adj z w → w = y ∨ w = a ∨ w = b) (hy : ∀ w, G.Adj y w → w = z ∨ w = p ∨ w = q)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b) (hzp : z ≠ p) (hzq : z ≠ q) (hpq : p ≠ q)
    (h1 : ¬ G.Adj z r) (h2 : ¬ G.Adj y r) (hra : G.Adj r a) (hrb : G.Adj r b) (hrp : G.Adj r p)
    (hal : ¬ 4 ≤ (nbd G {a}).card) : False := by
  have iz := (low_vertex hs hG hzl).2
  have iy := (low_vertex hs hG hyl).2
  have hrl := (far_vertex hs hG hzl hyl hzy hz hy h1 h2).1
  have ir := (low_vertex hs hG hrl).2
  have hr := all_three (low_vertex hs hG hrl).1 hra hrb hrp hab
    (fun e => iz y a hzy hza (e ▸ hyp)) (fun e => iz y b hzy hzb (e ▸ hyp))
  have hqa : q ≠ a := fun e => iz y a hzy hza (e ▸ hyq)
  have hqb : q ≠ b := fun e => iz y b hzy hzb (e ▸ hyq)
  have hpa : p ≠ a := fun e => iz y a hzy hza (e ▸ hyp)
  have hpb : p ≠ b := fun e => iz y b hzy hzb (e ▸ hyp)
  have hrq : ¬ G.Adj r q := fun h => by
    rcases hr q h with h | h | h
    exacts [hqa h, hqb h, hpq h.symm]
  have hry : r ≠ y := fun e => h1 (e ▸ hzy)
  have hrz : r ≠ z := fun e => h2 (e ▸ hzy.symm)
  have hqr : q ≠ r := fun e => h2 (e ▸ hyq)
  have hpr : p ≠ r := fun e => h2 (e ▸ hyp)
  have hpqn := iy p q hyp hyq
  have hql : ¬ 4 ≤ (nbd G {q}).card := by
    intro hq
    have hpl : ¬ 4 ≤ (nbd G {p}).card := fun hp => hpqn (big_adj hs hG hp hq hpq)
    rcases vertex_edge hs hG hq hrl hpl hrp hqr hpq.symm with h | h
    exacts [hrq h.symm, hpqn h.symm]
  have hqv : ∀ v, G.Adj z v → v ≠ y → G.Adj r v → ¬ 4 ≤ (nbd G {v}).card → G.Adj q v := by
    intro v hv hvy hrv hvl
    have hqv : q ≠ v := fun e => iz y v hzy hv (e ▸ hyq)
    rcases edges_adj hs hG hyl hql hyq hrl hvl hrv hry.symm hvy.symm hqr hqv with h | h | h | h
    exacts [absurd h h2, absurd h (iz y v hzy hv), absurd h.symm hrq, h]
  have hqa' := hqv a hza hya.symm hra hal
  have ha := all_three (low_vertex hs hG hal).1 hza.symm hra.symm hqa'.symm hrz.symm hzq hqr.symm
  have hd : ∀ v, 3 ≤ (nbd G {v}).card := fun v => by
    by_cases hv : 4 ≤ (nbd G {v}).card
    · omega
    · exact (low_vertex hs hG hv).1.ge
  -- the third neighbour of `p`
  have : ∃ s, G.Adj p s ∧ s ≠ y ∧ s ≠ r := by
    by_contra hno
    push Not at hno
    have := card_two_of (z := p) (a := y) (b := r) fun w hw => by
      by_cases h : w = y
      · exact Or.inl h
      · exact Or.inr (hno w hw h)
    have := hd p
    omega
  obtain ⟨s, hps, hsy, hsr⟩ := this
  have hs1 : ¬ G.Adj z s := fun h => by
    rcases hz s h with rfl | rfl | rfl
    · exact hsy rfl
    · exact ir p s hrp hra hps
    · exact ir p s hrp hrb hps
  have hs2 : ¬ G.Adj y s := fun h => by
    rcases hy s h with rfl | rfl | rfl
    · exact iz y p hzy hps.symm hyp
    · exact hps.ne rfl
    · exact hpqn hps
  have hsz : s ≠ z := fun e => hs2 (e ▸ hzy.symm)
  have hsq : s ≠ q := fun e => hs2 (e ▸ hyq)
  have hfar : ∀ s, ¬ G.Adj z s → ¬ G.Adj y s → s ≠ r → ∀ w, G.Adj s w → w = b ∨ w = p ∨ w = q := by
    intro s hs1 hs2 hsr w hw
    rcases (far_vertex hs hG hzl hyl hzy hz hy hs1 hs2).2 w hw with rfl | h | h | h
    · rcases ha s hw.symm with h | h | h
      · exact absurd (h ▸ hzy.symm) hs2
      · exact absurd h hsr
      · exact absurd (h ▸ hyq) hs2
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]
  have hsN := hfar s hs1 hs2 hsr
  have hsb : G.Adj s b := by
    by_contra hno
    have := card_two_of (z := s) (a := p) (b := q) fun w hw =>
      (hsN w hw).resolve_left fun e => hno (e ▸ hw)
    have := hd s
    omega
  have hsq' : G.Adj s q := by
    by_contra hno
    have := card_two_of (z := s) (a := b) (b := p) fun w hw => by
      rcases hsN w hw with h | h | h
      exacts [Or.inl h, Or.inr h, absurd (h ▸ hw) hno]
    have := hd s
    omega
  by_cases hbl : 4 ≤ (nbd G {b}).card
  · -- a fourth neighbour of `b`
    have : ∃ t, G.Adj b t ∧ t ≠ z ∧ t ≠ r ∧ t ≠ s := by
      by_contra hno
      push Not at hno
      refine not_big_of_subset (z := b) (a := z) (b := r) (c := s) (fun w hw => ?_) hbl
      by_cases h : w = z
      · exact Or.inl h
      by_cases h' : w = r
      · exact Or.inr (Or.inl h')
      exact Or.inr (Or.inr (hno w hw h h'))
    obtain ⟨t, hbt, htz, htr, hts⟩ := this
    have hpl : ¬ 4 ≤ (nbd G {p}).card := fun hp =>
      ir p b hrp hrb (big_adj hs hG hp hbl hpb)
    have hpN := all_three (low_vertex hs hG hpl).1 hyp.symm hrp.symm hps hry.symm hsy.symm hsr.symm
    have hqN := all_three (low_vertex hs hG hql).1 hyq.symm hqa' hsq'.symm hya hsy.symm
      fun e => hs1 (e ▸ hza)
    have hty : t ≠ y := fun e => iz y b hzy hzb (e ▸ hbt).symm
    have ht1 : ¬ G.Adj z t := fun h => iz b t hzb h hbt
    have ht2 : ¬ G.Adj y t := fun h => by
      rcases hy t h with rfl | rfl | rfl
      · exact htz rfl
      · exact ir _ _ hrb hrp hbt
      · rcases hqN b hbt.symm with h | h | h
        exacts [hyb h.symm, hab h.symm, hsb.ne' h]
    have := card_two_of (z := t) (a := b) (b := q) fun w hw => by
      rcases hfar t ht1 ht2 htr w hw with h | h | h
      · exact Or.inl h
      · subst h
        rcases hpN t hw.symm with h | h | h
        exacts [absurd h hty, absurd h htr, absurd h hts]
      · exact Or.inr h
    have := hd t
    omega
  · have hqb' := hqv b hzb hyb.symm hrb hbl
    rcases all_three (low_vertex hs hG hbl).1 hzb.symm hrb.symm hsb.symm hrz.symm hsz.symm hsr.symm q
      hqb'.symm with h | h | h
    exacts [hzq h.symm, hqr h, hsq h.symm]

theorem no_far (hs : Stuck G) (hG : Free G) {z y a b p q r : V}
    (hzl : ¬ 4 ≤ (nbd G {z}).card) (hyl : ¬ 4 ≤ (nbd G {y}).card) (hzy : G.Adj z y)
    (hza : G.Adj z a) (hzb : G.Adj z b) (hyp : G.Adj y p) (hyq : G.Adj y q)
    (hz : ∀ w, G.Adj z w → w = y ∨ w = a ∨ w = b) (hy : ∀ w, G.Adj y w → w = z ∨ w = p ∨ w = q)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b) (hzp : z ≠ p) (hzq : z ≠ q) (hpq : p ≠ q)
    (h1 : ¬ G.Adj z r) (h2 : ¬ G.Adj y r) (hra : G.Adj r a) (hrb : G.Adj r b) (hrp : G.Adj r p) :
    False := by
  by_cases hal : 4 ≤ (nbd G {a}).card
  · have hbl : ¬ 4 ≤ (nbd G {b}).card := fun hb =>
      (low_vertex hs hG hzl).2 a b hza hzb (big_adj hs hG hal hb hab)
    exact no_far_aux hs hG hzl hyl hzy hzb hza hyp hyq (fun w hw => (hz w hw).imp id Or.symm) hy hyb
      hya hab.symm hzp hzq hpq h1 h2 hrb hra hrp hbl
  · exact no_far_aux hs hG hzl hyl hzy hza hzb hyp hyq hz hy hya hyb hab hzp hzq hpq h1 h2 hra hrb hrp
      hal

/-- **The stuck graphs.** -/
theorem stuck_iso [Nonempty V] (hs : Stuck G) (hG : Free G) :
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin 5))) ∨ Nonempty (G ≃g K33) := by
  by_cases hall : ∀ v, 4 ≤ (nbd G {v}).card
  · left
    have hadj : ∀ u v, u ≠ v → G.Adj u v := fun u v => big_adj hs hG (hall u) (hall v)
    have hcard : Fintype.card V = 5 := by
      obtain ⟨v⟩ := ‹Nonempty V›
      have h5 : 5 ≤ Fintype.card V := by
        have h1 : insert v (nbd G {v}) ⊆ univ := subset_univ _
        have h2 := card_le_card h1
        rw [card_insert_of_notMem (fun h => (mem_nb.mp h).ne rfl), card_univ] at h2
        have := hall v
        omega
      by_contra hne
      have h6 : 6 ≤ Fintype.card V := by omega
      let f : Fin 6 → V := fun i => (Fintype.equivFin V).symm (Fin.castLE h6 i)
      have hf : Function.Injective f :=
        (Fintype.equivFin V).symm.injective.comp (Fin.castLE_injective h6)
      have hn : ∀ i j, i ≠ j → f i ≠ f j := fun i j h e => h (hf e)
      have h0 : ∀ i : Fin 4, (0 : Fin 6) ≠ i.natAdd 2 := by decide
      have h1 : ∀ i : Fin 4, (1 : Fin 6) ≠ i.natAdd 2 := by decide
      have h2 : ∀ i j : Fin 4, i ≠ j → (i.natAdd 2 : Fin 6) ≠ j.natAdd 2 := by decide
      exact four hG (P := {f 0}) (Q := {f 1}) (fun i => {f (i.natAdd 2)}) (conn_singleton G _)
        (conn_singleton G _) (disjoint_singleton.mpr (hn _ _ (by decide)))
        (fun i => conn_singleton G _) (fun i j h => disjoint_singleton.mpr (hn _ _ (h2 i j h)))
        (fun i => disjoint_singleton.mpr (hn _ _ (h0 i)))
        (fun i => disjoint_singleton.mpr (hn _ _ (h1 i)))
        (fun i => ⟨_, mem_singleton_self _, _, mem_singleton_self _, hadj _ _ (hn _ _ (h0 i))⟩)
        (fun i => ⟨_, mem_singleton_self _, _, mem_singleton_self _, hadj _ _ (hn _ _ (h1 i))⟩)
    refine ⟨⟨Fintype.equivFinOfCardEq hcard, ?_⟩⟩
    intro u v
    rw [SimpleGraph.top_adj, (Fintype.equivFinOfCardEq hcard).injective.ne_iff]
    exact ⟨hadj u v, fun h => h.ne⟩
  right
  push Not at hall
  obtain ⟨z, hz⟩ := hall
  have hzl : ¬ 4 ≤ (nbd G {z}).card := by omega
  obtain ⟨hz3, iz⟩ := low_vertex hs hG hzl
  -- a neighbour of `z` of degree 3
  have : ∃ y a b, G.Adj z y ∧ ¬ 4 ≤ (nbd G {y}).card ∧ G.Adj z a ∧ G.Adj z b ∧ y ≠ a ∧ y ≠ b ∧ a ≠ b := by
    obtain ⟨u, v, w, huv, huw, hvw, he⟩ := card_eq_three.mp hz3
    have hu : G.Adj z u := mem_nb.mp (by rw [he]; simp)
    have hv : G.Adj z v := mem_nb.mp (by rw [he]; simp)
    have hw : G.Adj z w := mem_nb.mp (by rw [he]; simp)
    by_cases h : 4 ≤ (nbd G {u}).card
    · exact ⟨v, u, w, hv, fun h' => iz u v hu hv (big_adj hs hG h h' huv), hu, hw, huv.symm, hvw, huw⟩
    · exact ⟨u, v, w, hu, h, hv, hw, huv, huw, hvw⟩
  obtain ⟨y, a, b, hzy, hyl, hza, hzb, hya, hyb, hab⟩ := this
  obtain ⟨hy3, iy⟩ := low_vertex hs hG hyl
  have hzN := all_three hz3 hzy hza hzb hya hyb hab
  have : ∃ p q, G.Adj y p ∧ G.Adj y q ∧ z ≠ p ∧ z ≠ q ∧ p ≠ q := by
    have : ((nbd G {y}).erase z).card = 2 := by
      rw [card_erase_of_mem (mem_nb.mpr hzy.symm), hy3]
    obtain ⟨p, q, hpq, he⟩ := card_eq_two.mp this
    have hp : p ∈ (nbd G {y}).erase z := by rw [he]; simp
    have hq : q ∈ (nbd G {y}).erase z := by rw [he]; simp
    obtain ⟨h1, h2⟩ := mem_erase.mp hp
    obtain ⟨h3, h4⟩ := mem_erase.mp hq
    exact ⟨p, q, mem_nb.mp h2, mem_nb.mp h4, h1.symm, h3.symm, hpq⟩
  obtain ⟨p, q, hyp, hyq, hzp, hzq, hpq⟩ := this
  have hyN := all_three hy3 hzy.symm hyp hyq hzp hzq hpq
  have hcov : ∀ r, G.Adj z r ∨ G.Adj y r := by
    intro r
    by_contra hno
    rw [not_or] at hno
    obtain ⟨h1, h2⟩ := hno
    obtain ⟨hrl, hrN⟩ := far_vertex hs hG hzl hyl hzy hzN hyN h1 h2
    have hr3 := (low_vertex hs hG hrl).1
    have two : ∀ u v, (∀ w, G.Adj r w → w = u ∨ w = v) → False := fun u v h => by
      have := card_two_of h; omega
    have hyN' : ∀ w, G.Adj y w → w = z ∨ w = q ∨ w = p := fun w hw => (hyN w hw).imp id Or.symm
    have hzN' : ∀ w, G.Adj z w → w = y ∨ w = b ∨ w = a := fun w hw => (hzN w hw).imp id Or.symm
    by_cases ha : G.Adj r a <;> by_cases hb : G.Adj r b <;> by_cases hp : G.Adj r p <;>
      by_cases hq : G.Adj r q
    all_goals first
      | exact no_far hs hG hzl hyl hzy hza hzb hyp hyq hzN hyN hya hyb hab hzp hzq hpq h1 h2 ha hb hp
      | exact no_far hs hG hzl hyl hzy hza hzb hyq hyp hzN hyN' hya hyb hab hzq hzp hpq.symm h1 h2 ha
          hb hq
      | exact no_far hs hG hyl hzl hzy.symm hyp hyq hza hzb hyN hzN hzp hzq hpq hya hyb hab h2 h1 hp hq
          ha
      | exact no_far hs hG hyl hzl hzy.symm hyp hyq hzb hza hyN hzN' hzp hzq hpq hyb hya hab.symm h2 h1
          hp hq hb
      | (refine two a b fun w hw => ?_
         rcases hrN w hw with rfl | rfl | rfl | rfl <;>
           first | exact Or.inl rfl | exact Or.inr rfl | contradiction)
      | (refine two a p fun w hw => ?_
         rcases hrN w hw with rfl | rfl | rfl | rfl <;>
           first | exact Or.inl rfl | exact Or.inr rfl | contradiction)
      | (refine two a q fun w hw => ?_
         rcases hrN w hw with rfl | rfl | rfl | rfl <;>
           first | exact Or.inl rfl | exact Or.inr rfl | contradiction)
      | (refine two b p fun w hw => ?_
         rcases hrN w hw with rfl | rfl | rfl | rfl <;>
           first | exact Or.inl rfl | exact Or.inr rfl | contradiction)
      | (refine two b q fun w hw => ?_
         rcases hrN w hw with rfl | rfl | rfl | rfl <;>
           first | exact Or.inl rfl | exact Or.inr rfl | contradiction)
      | (refine two p q fun w hw => ?_
         rcases hrN w hw with rfl | rfl | rfl | rfl <;>
           first | exact Or.inl rfl | exact Or.inr rfl | contradiction)
  have hd : ∀ v, 3 ≤ (nbd G {v}).card := fun v => by
    by_cases hv : 4 ≤ (nbd G {v}).card
    · omega
    · exact (low_vertex hs hG hv).1.ge
  have hcross : ∀ u v, G.Adj z u → G.Adj y v → G.Adj u v := by
    intro u v hu hv
    have hsub : nbd G {u} ⊆ nbd G {y} := fun w hw =>
      mem_nb.mpr ((hcov w).resolve_left fun h => iz u w hu h (mem_nb.mp hw))
    have he := eq_of_subset_of_card_le hsub (by rw [hy3]; exact hd u)
    exact mem_nb.mp (he ▸ mem_nb.mpr hv)
  let e₁ := (nbd G {z}).equivFinOfCardEq hz3
  let e₂ := (nbd G {y}).equivFinOfCardEq hy3
  let f : Fin 3 ⊕ Fin 3 → V := Sum.elim (fun i => (e₁.symm i : V)) (fun i => (e₂.symm i : V))
  have f1 : ∀ i, G.Adj z (f (.inl i)) := fun i => mem_nb.mp (e₁.symm i).2
  have f2 : ∀ i, G.Adj y (f (.inr i)) := fun i => mem_nb.mp (e₂.symm i).2
  have hf : Function.Bijective f := by
    constructor
    · rintro (i | i) (j | j) h
      · exact congrArg Sum.inl (e₁.symm.injective (Subtype.ext h))
      · exact absurd (hcross _ _ (f1 i) (f2 j)) (by rw [h]; exact G.loopless.irrefl _)
      · exact absurd (hcross _ _ (f1 j) (f2 i)) (by rw [h]; exact G.loopless.irrefl _)
      · exact congrArg Sum.inr (e₂.symm.injective (Subtype.ext h))
    · intro v
      rcases hcov v with h | h
      · exact ⟨.inl (e₁ ⟨v, mem_nb.mpr h⟩), by simp [f]⟩
      · exact ⟨.inr (e₂ ⟨v, mem_nb.mpr h⟩), by simp [f]⟩
  refine ⟨(⟨Equiv.ofBijective f hf, ?_⟩ : K33 ≃g G).symm⟩
  rintro (i | i) (j | j)
  · simpa using iz _ _ (f1 i) (f1 j)
  · simpa using hcross _ _ (f1 i) (f2 j)
  · simpa using (hcross _ _ (f1 j) (f2 i)).symm
  · simpa using iy _ _ (f2 i) (f2 j)

end Outerplanar.Wecc.VertexRemoval.K24
