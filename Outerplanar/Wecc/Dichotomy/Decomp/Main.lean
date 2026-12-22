/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Decomp.Step
import Outerplanar.Wecc.Dichotomy.Decomp.Glue
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Graphs without a `K₂,ₜ` minor have bounded tree decompositions

`exists_treeDec`: a finite graph without a `K₂,ₜ` minor has a tree decomposition with bags of at most
`decB t = (2 t + 4)² t² + 2 t + 5` vertices, in which every pair of distinct vertices lies in at most
`decP t = t ((2 t + 4)² t² + 2)` bags.

The recursion runs over connected sets `Y` with at most `decM t` neighbours (`Good`). The bags
containing two neighbours `u, v` of `Y` are counted by a packing of connected subsets of `Y` touching
both, times the number of neighbours of `Y`: the subsets for different components of `Y \ X` are
disjoint, and in every component still touching both the number of neighbours has dropped. As a
packing has fewer than `t` members, the count does not grow with the depth of the recursion.

## Provenance

Paper proof: `ai_research_notes/MINOR_DICHOTOMY_STAGE3_PROOF.md`, §5 (Claude, 2026-12-22). It
replaces §2 of `Outerplanar/Wecc/MinorDichotomy.md`, which has better bounds. Guoli Ding
(arXiv:1702.01355, Theorem 1.5) describes the structure of graphs without a large `K₂,ₙ` minor in more
detail; see `provenance.md` for this and other related literature.
Formalized by Claude.
-/

namespace Outerplanar.Wecc.Dichotomy

open Finset Relation

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t : ℕ}

/-- `𝒦` is a packing of connected subsets of `Y` touching both `u` and `v`. -/
structure Links (G : SimpleGraph V) (Y : Finset V) (u v : V) (𝒦 : Finset (Finset V)) : Prop where
  packing : Packing 𝒦
  sub : ∀ K ∈ 𝒦, K ⊆ Y
  conn : ∀ K ∈ 𝒦, IsConn G (K : Set V)
  left : ∀ K ∈ 𝒦, u ∈ nbd G K
  right : ∀ K ∈ 𝒦, v ∈ nbd G K

/-- The induction statement: an adapted decomposition with the two bounds, in which the multiplicity
of a pair of neighbours of `Y` is counted by a packing. -/
def Good (G : SimpleGraph V) (t : ℕ) (Y : Finset V) : Prop :=
  ∃ T : TreeDec (touch G Y), T.Adapted ∧ (∀ i, (T.bag i).card ≤ decB t) ∧
    (∀ u v, u ≠ v → T.mult u v ≤ decP t) ∧
    ∀ u ∈ nbd G Y, ∀ v ∈ nbd G Y, u ≠ v →
      ∃ 𝒦, Links G Y u v 𝒦 ∧ T.mult u v ≤ (nbd G Y).card * 𝒦.card

/-- The union of packings inside disjoint sets. -/
theorem exists_links_union {J : Type} [Fintype J] [DecidableEq J] {Y : Finset V}
    {Z : J → Finset V} (hdisj : ∀ j j' v, v ∈ Z j → v ∈ Z j' → j = j') (hZ : ∀ j, Z j ⊆ Y)
    {u v : V} {c : ℕ} {m : J → ℕ}
    (h : ∀ j, ∃ 𝒦, Links G (Z j) u v 𝒦 ∧ m j ≤ c * 𝒦.card) :
    ∃ 𝒦, Links G Y u v 𝒦 ∧ ∑ j, m j ≤ c * 𝒦.card := by
  choose 𝒦 h𝒦 hm using h
  have hne : ∀ j, ∀ K ∈ 𝒦 j, ∃ x ∈ K, x ∈ Z j := fun j K hK => by
    obtain ⟨_, x, hx, _⟩ := mem_nbd.mp ((h𝒦 j).left K hK)
    exact ⟨x, hx, (h𝒦 j).sub K hK hx⟩
  have hmem : ∀ K ∈ univ.biUnion 𝒦, ∃ j, K ∈ 𝒦 j := fun K hK => by
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hK
    exact ⟨j, hj⟩
  refine ⟨univ.biUnion 𝒦, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro K hK L hL x hx hx'
    obtain ⟨j, hj⟩ := hmem K hK
    obtain ⟨j', hj'⟩ := hmem L hL
    obtain rfl := hdisj j j' x ((h𝒦 j).sub K hj hx) ((h𝒦 j').sub L hj' hx')
    exact (h𝒦 j).packing K hj L hj' x hx hx'
  · intro K hK
    obtain ⟨j, hj⟩ := hmem K hK
    exact ((h𝒦 j).sub K hj).trans (hZ j)
  · intro K hK
    obtain ⟨j, hj⟩ := hmem K hK
    exact (h𝒦 j).conn K hj
  · intro K hK
    obtain ⟨j, hj⟩ := hmem K hK
    exact (h𝒦 j).left K hj
  · intro K hK
    obtain ⟨j, hj⟩ := hmem K hK
    exact (h𝒦 j).right K hj
  · rw [card_biUnion, mul_sum]
    · exact sum_le_sum fun j _ => hm j
    · intro j _ j' _ hjj'
      refine Finset.disjoint_left.mpr fun K hK hK' => hjj' ?_
      obtain ⟨x, hx, hxZ⟩ := hne j K hK
      exact hdisj j j' x hxZ ((h𝒦 j').sub K hK' hx)

/-- **The gluing step with the counts.** If the components of `Y \ X` are good, and have few
neighbours, then `Y` has an adapted decomposition with the two bounds, and the multiplicity of a
pair in the new bag is at most `1 + c |𝒦|`, where `c` bounds the neighbourhoods of the components
touching both. -/
theorem exists_glue (hG : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G) {Y X : Finset V}
    (hXY : X ⊆ Y) (hb : (nbd G Y).card + X.card ≤ decB t)
    (hgood : ∀ a ∈ Y \ X, Good G t (cpt G (Y \ X) a))
    (hM : ∀ a ∈ Y \ X, (nbd G (cpt G (Y \ X) a)).card ≤ decM t) :
    ∃ T : TreeDec (touch G Y), T.Adapted ∧ (∀ i, (T.bag i).card ≤ decB t) ∧
      (∀ u v, u ≠ v → T.mult u v ≤ decP t) ∧
      ∀ u ∈ nbd G Y ∪ X, ∀ v ∈ nbd G Y ∪ X, u ≠ v → ∀ c, (∀ a ∈ Y \ X,
        u ∈ nbd G (cpt G (Y \ X) a) → v ∈ nbd G (cpt G (Y \ X) a) →
          (nbd G (cpt G (Y \ X) a)).card ≤ c) →
        ∃ 𝒦, Links G Y u v 𝒦 ∧ T.mult u v ≤ 1 + c * 𝒦.card := by
  let J : Type := {Z // Z ∈ (Y \ X).image (cpt G (Y \ X))}
  have hJ : ∀ j : J, ∃ a ∈ Y \ X, cpt G (Y \ X) a = j.1 := fun j => mem_image.mp j.2
  have hsub : ∀ j : J, j.1 ⊆ Y \ X := fun j => by
    obtain ⟨a, ha, e⟩ := hJ j
    exact e ▸ cpt_subset ha
  have hgood' : ∀ j : J, Good G t j.1 := fun j => by
    obtain ⟨a, ha, e⟩ := hJ j
    exact e ▸ hgood a ha
  have hM' : ∀ j : J, (nbd G j.1).card ≤ decM t := fun j => by
    obtain ⟨a, ha, e⟩ := hJ j
    exact e ▸ hM a ha
  choose T hT hTb hTp hTl using hgood'
  have hang : Hang G Y (nbd G Y ∪ X) (fun j : J => j.1) T := by
    refine ⟨hT, ?_, ?_, ?_, ?_⟩
    · intro j j' v hv hv'
      obtain ⟨a, ha, e⟩ := hJ j
      obtain ⟨a', ha', e'⟩ := hJ j'
      refine Subtype.ext ?_
      rw [← e] at hv ⊢
      rw [← e'] at hv' ⊢
      exact cpt_eq_of_mem ha ha' hv hv'
    · intro j v hv hR
      obtain ⟨h1, h2⟩ := mem_sdiff.mp (hsub j hv)
      rcases mem_union.mp hR with h | h
      exacts [notMem_of_mem_nbd h h1, h2 h]
    · intro j z hz
      have h1 : z ∉ Y \ X := by
        obtain ⟨a, _, e⟩ := hJ j
        exact notMem_of_mem_nbd_cpt (e ▸ hz)
      obtain ⟨_, y, hy, hyz⟩ := mem_nbd.mp hz
      by_cases hzY : z ∈ Y
      · refine mem_union_right _ ?_
        by_contra hzX
        exact h1 (mem_sdiff.mpr ⟨hzY, hzX⟩)
      · exact mem_union_left _ (mem_nbd.mpr ⟨hzY, y, (mem_sdiff.mp (hsub j hy)).1, hyz⟩)
    · intro a b hab
      have key : ∀ c, c ∉ nbd G Y ∪ X → c ∈ Y → ∃ j : J, c ∈ j.1 := by
        intro c hc hcY
        have hcU : c ∈ Y \ X := mem_sdiff.mpr ⟨hcY, fun h => hc (mem_union_right _ h)⟩
        exact ⟨⟨_, mem_image_of_mem _ hcU⟩, mem_cpt_self _ _⟩
      have key2 : ∀ c d, G.Adj c d → (c ∈ Y ∨ d ∈ Y) → c ∉ nbd G Y ∪ X → c ∈ Y := by
        intro c d hcd hY hc
        by_contra hcY
        exact hc (mem_union_left _ (mem_nbd.mpr ⟨hcY, d, hY.resolve_left hcY, hcd.symm⟩))
      by_cases ha : a ∈ nbd G Y ∪ X
      · by_cases hb : b ∈ nbd G Y ∪ X
        · exact Or.inl ⟨ha, hb⟩
        · obtain ⟨j, hj⟩ := key b hb (key2 b a hab.1.symm hab.2.symm hb)
          exact Or.inr ⟨j, Or.inr hj⟩
      · obtain ⟨j, hj⟩ := key a ha (key2 a b hab.1 hab.2 ha)
        exact Or.inr ⟨j, Or.inl hj⟩
  have hZY : ∀ j : J, j.1 ⊆ Y := fun j => (hsub j).trans sdiff_subset
  -- pairs in the new bag
  have hpair : ∀ u ∈ nbd G Y ∪ X, ∀ v ∈ nbd G Y ∪ X, u ≠ v → ∀ c, (∀ j : J,
      u ∈ nbd G j.1 → v ∈ nbd G j.1 → (nbd G j.1).card ≤ c) →
      ∃ 𝒦, Links G Y u v 𝒦 ∧ (glue hang).mult u v ≤ 1 + c * 𝒦.card := by
    intro u hu v hv huv c hc
    obtain ⟨𝒦, h1, h2⟩ := exists_links_union (G := G) (u := u) (v := v) (c := c)
      (m := fun j => (T j).mult u v) hang.disj hZY (by
      intro j
      by_cases huj : u ∈ nbd G j.1
      · by_cases hvj : v ∈ nbd G j.1
        · obtain ⟨𝒦, h1, h2⟩ := hTl j u huj v hvj huv
          exact ⟨𝒦, h1, h2.trans (Nat.mul_le_mul_right _ (hc j huj hvj))⟩
        · refine ⟨∅, by constructor <;> simp [Packing], ?_⟩
          rw [TreeDec.mult_eq_zero fun i _ hvi => hvj (hang.mem_nbd_of_mem hvi hv)]
          exact Nat.zero_le _
      · refine ⟨∅, by constructor <;> simp [Packing], ?_⟩
        rw [TreeDec.mult_eq_zero fun i hui _ => huj (hang.mem_nbd_of_mem hui hu)]
        exact Nat.zero_le _)
    refine ⟨𝒦, h1, ?_⟩
    rw [mult_glue, ite_eq_left ⟨hu, hv⟩]
    exact Nat.add_le_add_left h2 1
  -- pairs not in the new bag
  have hout : ∀ u v, u ≠ v → u ∉ nbd G Y ∪ X → (glue hang).mult u v ≤ decP t := by
    intro u v huv hu
    rw [mult_glue, ite_eq_right (fun h => hu h.1), zero_add]
    have hz : ∀ j : J, u ∉ j.1 → (T j).mult u v = 0 := fun j hj =>
      TreeDec.mult_eq_zero fun i hui _ => hj (hang.mem_of_notMem hui hu)
    by_cases hex : ∃ j : J, u ∈ j.1
    · obtain ⟨j, hj⟩ := hex
      rw [sum_eq_single j (fun j' _ hne => hz j' fun h => hne (hang.disj j' j u h hj))
        (fun h => absurd (mem_univ j) h)]
      exact hTp j u v huv
    · push Not at hex
      rw [sum_eq_zero fun j _ => hz j (hex j)]
      exact Nat.zero_le _
  refine ⟨glue hang, glue_adapted hang subset_union_left ?_ hZY,
    card_bag_glue hang ((card_union_le _ _).trans hb) hTb, ?_, ?_⟩
  · exact union_subset subset_union_right (hXY.trans subset_union_left)
  · intro u v huv
    by_cases hu : u ∈ nbd G Y ∪ X
    · by_cases hv : v ∈ nbd G Y ∪ X
      · obtain ⟨𝒦, h1, h2⟩ := hpair u hu v hv huv (decM t) fun j _ _ => hM' j
        have h3 : 𝒦.card + 1 ≤ t := card_packing_lt hG huv h1.packing
          fun K hK => ⟨h1.conn K hK, h1.left K hK, h1.right K hK⟩
        have h4 := Nat.mul_le_mul_left (decM t) h3
        have h5 : 1 ≤ decM t := by rw [decM]; omega
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm _ t] at h4
        rw [decP]
        omega
      · rw [TreeDec.mult_comm]
        exact hout v u huv.symm hv
    · exact hout u v huv hu
  · intro u hu v hv huv c hc
    refine hpair u hu v hv huv c fun j => ?_
    obtain ⟨a, ha, e⟩ := hJ j
    exact e ▸ hc a ha

/-- **The recursion** (Proposition of §5). -/
theorem good_of_conn (hG : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G) :
    ∀ (n : ℕ) (Y : Finset V), Y.card = n → Y.Nonempty → IsConn G (Y : Set V) →
      (nbd G Y).card ≤ decM t → Good G t Y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Y hn hY cY hS
    obtain ⟨X, hXY, hXne, hb, hsplit⟩ := exists_step hG hY hS
    have hcomp : ∀ a ∈ Y \ X, (nbd G (cpt G (Y \ X) a)).card ≤ decM t ∧
        ((nbd G (cpt G (Y \ X) a)).card < (nbd G Y).card ∨ ∀ u ∈ nbd G Y, ∀ v ∈ nbd G Y,
          u ∈ nbd G (cpt G (Y \ X) a) → v ∈ nbd G (cpt G (Y \ X) a) → u = v) := by
      intro a ha
      refine hsplit _ ⟨a, mem_cpt_self _ _⟩ (isConn_cpt _ _) (cpt_subset ha) fun z hz => ?_
      have h1 := notMem_of_mem_nbd_cpt hz
      obtain ⟨_, y, hy, hyz⟩ := mem_nbd.mp hz
      by_cases hzX : z ∈ X
      · exact mem_union_right _ hzX
      · exact mem_union_left _ (mem_nbd.mpr ⟨fun h => h1 (mem_sdiff.mpr ⟨h, hzX⟩), y,
          (mem_sdiff.mp (cpt_subset ha hy)).1, hyz⟩)
    obtain ⟨T, h1, h2, h3, h4⟩ := exists_glue hG hXY hb (fun a ha => by
      refine ih _ ?_ _ rfl ⟨a, mem_cpt_self _ _⟩ (isConn_cpt _ _) (hcomp a ha).1
      rw [← hn]
      exact (card_le_card (cpt_subset ha)).trans_lt
        (card_lt_card (sdiff_ssubset hXY hXne))) fun a ha => (hcomp a ha).1
    refine ⟨T, h1, h2, h3, fun u hu v hv huv => ?_⟩
    have hpos : 1 ≤ (nbd G Y).card := card_pos.mpr ⟨u, hu⟩
    obtain ⟨𝒦, h5, h6⟩ := h4 u (mem_union_left _ hu) v (mem_union_left _ hv) huv
      ((nbd G Y).card - 1) fun a ha hua hva => by
        rcases (hcomp a ha).2 with h | h
        · exact Nat.le_sub_one_of_lt h
        · exact absurd (h u hu v hv hua hva) huv
    rcases 𝒦.eq_empty_or_nonempty with h0 | hne
    · refine ⟨{Y}, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro K hK L hL _ _ _
        exact (mem_singleton.mp hK).trans (mem_singleton.mp hL).symm
      · exact fun K hK => (mem_singleton.mp hK).subset
      · exact fun K hK => (mem_singleton.mp hK) ▸ cY
      · exact fun K hK => (mem_singleton.mp hK) ▸ hu
      · exact fun K hK => (mem_singleton.mp hK) ▸ hv
      · rw [h0, card_empty] at h6
        rw [card_singleton]
        omega
    · refine ⟨𝒦, h5, h6.trans ?_⟩
      have h7 : 1 ≤ 𝒦.card := card_pos.mpr hne
      obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le' hpos
      rw [hs, Nat.add_sub_cancel, Nat.add_mul, one_mul]
      omega

/-- **Bounded tree decompositions**, for every `t`. -/
theorem exists_treeDec_all (G : SimpleGraph V)
    (h : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G) :
    ∃ T : TreeDec G, T.Bounded (decB t) (decP t) := by
  have h0 : nbd G (univ : Finset V) = ∅ :=
    eq_empty_of_forall_notMem fun z hz => notMem_of_mem_nbd hz (mem_univ z)
  have hN : ∀ a ∈ (univ : Finset V) \ ∅, (nbd G (cpt G (univ \ ∅) a)).card ≤ decM t := by
    intro a _
    rw [eq_empty_of_forall_notMem (s := nbd G (cpt G (univ \ ∅) a)) fun z hz =>
      notMem_of_mem_nbd_cpt hz (by simp), card_empty]
    exact Nat.zero_le _
  obtain ⟨T, -, h2, h3, -⟩ := exists_glue (Y := univ) (X := ∅) h (empty_subset _)
    (by rw [h0, card_empty]; exact Nat.zero_le _)
    (fun a ha => good_of_conn h _ _ rfl ⟨a, mem_cpt_self _ _⟩ (isConn_cpt _ _) (hN a ha)) hN
  have key : ∃ T : TreeDec (touch G univ), T.Bounded (decB t) (decP t) := ⟨T, h2, h3⟩
  rwa [touch_univ] at key

/-- **The structure theorem.** For `t ≥ 3`, a finite graph without a `K₂,ₜ` minor has a tree
decomposition with bags of at most `(2 t + 4)² t² + 2 t + 5` vertices, in which every pair of
distinct vertices lies in at most `t ((2 t + 4)² t² + 2)` bags. The hypothesis `3 ≤ t` is not used;
see `exists_treeDec_all`. -/
theorem exists_treeDec {t : ℕ} (_ht : 3 ≤ t) (G : SimpleGraph V)
    (h : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G) :
    ∃ T : TreeDec G, T.Bounded ((2 * t + 4) ^ 2 * t ^ 2 + 2 * t + 5)
      (t * ((2 * t + 4) ^ 2 * t ^ 2 + 2)) :=
  exists_treeDec_all G h

end Outerplanar.Wecc.Dichotomy
