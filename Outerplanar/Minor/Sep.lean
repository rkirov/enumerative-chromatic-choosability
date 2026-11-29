/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Minor.Walk
import Mathlib.Data.Set.Card

/-!
# Minimum separations by a clique of size at most two, and Lemma T

`Sep H Z A S`: `A` is a set of at most two pairwise adjacent vertices, `S ⊆ Z` is nonempty and
disjoint from `A`, and every neighbour of a vertex of `S` lies in `S ∪ A`.

* `exists_minSep` (Step 1 and (1a)): in a lobe `(Z, C)` whose vertices all have degree at least
  two, a `Sep` with `|S|` minimum is separated by two distinct adjacent vertices `u`, `v`, both
  attached to `S` (`MinSep`);
* `MinSep.isConn` (1b): `S` is connected;
* `MinSep.lemmaT` (**Lemma T**): for an injective walk `c` through `S` from `u` to `v` and a
  vertex `z ∈ S` off the walk, the closure `Y` of `z` in `S` minus the walk forces `m = 1`, and
  `u`, `c 1`, `v` are all attached to `Y` (otherwise there is a Theta certificate or a smaller
  `Sep`).

## Provenance

Paper proof: `ai_research_notes/k23free/FABLE_EXISTENCE_IDEAS.md`, §2, Steps 1 and 3 (Fable
subagent, refereed by Claude, 2026-11-29).

Formalized by Claude.
-/

namespace Outerplanar

open Relation

variable {V : Type} {H : SimpleGraph V}

/-- A separation of `S ⊆ Z` from the rest of the graph by a clique `A` of size at most two. -/
structure Sep (H : SimpleGraph V) (Z A S : Set V) : Prop where
  pair : ∃ a b, A ⊆ {a, b}
  clique : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → H.Adj x y
  sub : S ⊆ Z
  ne : S.Nonempty
  disj : Disjoint A S
  closed : ∀ s ∈ S, ∀ y, H.Adj s y → y ∈ S ∨ y ∈ A

/-- A minimum separation, separated by two distinct adjacent vertices `u`, `v` both attached
to `S`. -/
structure MinSep (H : SimpleGraph V) (Z : Set V) (u v : V) (S : Set V) : Prop where
  sub : S ⊆ Z
  ne : S.Nonempty
  huS : u ∉ S
  hvS : v ∉ S
  huv : u ≠ v
  adj : H.Adj u v
  hu : Attached H u S
  hv : Attached H v S
  closed : ∀ s ∈ S, ∀ y, H.Adj s y → y ∈ S ∨ y = u ∨ y = v
  min : ∀ A S', Sep H Z A S' → S' ⊂ S → False

theorem pair_clique {a b : V} (h : a ≠ b → H.Adj a b) :
    ∀ x ∈ ({a, b} : Set V), ∀ y ∈ ({a, b} : Set V), x ≠ y → H.Adj x y := by
  intro x hx y hy hxy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact absurd rfl hxy
  · rw [Set.mem_singleton_iff] at hy; subst hy; exact h hxy
  · rw [Set.mem_singleton_iff] at hx; subst hx; exact (h hxy.symm).symm
  · rw [Set.mem_singleton_iff] at hx hy; subst hx hy; exact absurd rfl hxy

/-- Removing one vertex `x` of `S` and adding it to the separating clique. -/
theorem Sep.erase {Z A S A' : Set V} (h : Sep H Z A S) {x : V}
    (hne : (S \ {x}).Nonempty) (hpair : ∃ a b, A' ⊆ {a, b})
    (hcl : ∀ p ∈ A', ∀ q ∈ A', p ≠ q → H.Adj p q) (hdisj : Disjoint A' (S \ {x}))
    (hout : ∀ s ∈ S, ∀ y, H.Adj s y → y ∈ A → y ∈ A') (hxA : x ∈ A') :
    Sep H Z A' (S \ {x}) := by
  refine ⟨hpair, hcl, fun y hy => h.sub hy.1, hne, hdisj, ?_⟩
  intro s hs y hy
  rcases h.closed s hs.1 y hy with hyS | hyA
  · by_cases e : y = x
    · exact Or.inr (e ▸ hxA)
    · exact Or.inl ⟨hyS, e⟩
  · exact Or.inr (hout s hs.1 y hy hyA)

/-- **Step 1, (1a).** A minimum `Sep` in a lobe is a `MinSep`. -/
theorem exists_minSep [Finite V] {Z C : Set V} (hZ : Z.Nonempty) (hC : ∃ c, C ⊆ {c})
    (hZC : Disjoint Z C) (hcl : ∀ z ∈ Z, ∀ y, H.Adj z y → y ∈ Z ∨ y ∈ C)
    (hdeg : ∀ z ∈ Z, ∃ y y', y ≠ y' ∧ H.Adj z y ∧ H.Adj z y') :
    ∃ u v S, MinSep H Z u v S := by
  classical
  obtain ⟨c₀, hc₀⟩ := hC
  have h0 : Sep H Z C Z := by
    refine ⟨⟨c₀, c₀, fun y hy => Or.inl (hc₀ hy)⟩, ?_, subset_rfl, hZ, hZC.symm, hcl⟩
    intro x hx y hy hxy
    exact absurd ((hc₀ hx).trans (hc₀ hy).symm) hxy
  have hex : ∃ n, ∃ A S, Sep H Z A S ∧ S.ncard = n := ⟨_, C, Z, h0, rfl⟩
  obtain ⟨A, S, hS, hn⟩ := Nat.find_spec hex
  have hmin : ∀ A' S', Sep H Z A' S' → S' ⊂ S → False := by
    intro A' S' h' hlt
    have h1 := Nat.find_min' hex ⟨A', S', h', rfl⟩
    have h2 := Set.ncard_lt_ncard hlt
    omega
  obtain ⟨a, b, hab⟩ := hS.pair
  -- the vertices of `A` attached to `S`
  let out : V → Prop := fun y => y ∈ A ∧ Attached H y S
  have hout : ∀ s ∈ S, ∀ y, H.Adj s y → y ∉ S → out y :=
    fun s hs y hy hyS => ⟨(hS.closed s hs y hy).resolve_left hyS, s, hs, hy.symm⟩
  by_cases h2 : out a ∧ out b ∧ a ≠ b
  · obtain ⟨⟨haA, ha⟩, ⟨hbA, hb⟩, hne⟩ := h2
    refine ⟨a, b, S, ⟨hS.sub, hS.ne, Set.disjoint_left.mp hS.disj haA,
      Set.disjoint_left.mp hS.disj hbA, hne, hS.clique a haA b hbA hne, ha, hb, ?_, hmin⟩⟩
    intro s hs y hy
    rcases hS.closed s hs y hy with h | h
    · exact Or.inl h
    · exact Or.inr (hab h)
  -- at most one vertex `e` of `A` is attached to `S`
  exfalso
  obtain ⟨e, he⟩ : ∃ e, ∀ y, out y → y = e := by
    by_cases ha : out a
    · refine ⟨a, fun y hy => ?_⟩
      rcases hab hy.1 with rfl | hyb
      · rfl
      · rw [Set.mem_singleton_iff] at hyb
        subst hyb
        by_contra hne
        exact h2 ⟨ha, hy, Ne.symm hne⟩
    · refine ⟨b, fun y hy => ?_⟩
      rcases hab hy.1 with rfl | hyb
      · exact absurd hy ha
      · exact hyb
  -- a singleton `S` contradicts degree at least two
  have hsing : ∀ x ∈ S, (S \ {x}).Nonempty := by
    intro x hx
    by_contra hemp
    obtain ⟨y, y', hyy, hxy, hxy'⟩ := hdeg x (hS.sub hx)
    have hSx : ∀ w, w ∈ S → w = x := by
      intro w hw
      by_contra hwx
      exact hemp ⟨w, hw, hwx⟩
    have hy1 : y ∉ S := fun hyS => H.loopless.irrefl x (by rwa [hSx y hyS] at hxy)
    have hy2 : y' ∉ S := fun hyS => H.loopless.irrefl x (by rwa [hSx y' hyS] at hxy')
    exact hyy ((he y (hout x hx y hxy hy1)).trans (he y' (hout x hx y' hxy' hy2)).symm)
  by_cases hea : out e
  · obtain ⟨heA, x, hx, hex'⟩ := hea
    have heS : e ∉ S := Set.disjoint_left.mp hS.disj heA
    refine hmin {e, x} (S \ {x}) (hS.erase (hsing x hx) ⟨e, x, subset_rfl⟩
      (pair_clique (fun _ => hex')) ?_ ?_ (Or.inr rfl)) ⟨Set.sdiff_subset, ?_⟩
    · rw [Set.disjoint_left]
      rintro y (rfl | hy) hy'
      · exact heS hy'.1
      · exact hy'.2 hy
    · intro s hs y hy hyA
      exact Or.inl (he y ⟨hyA, s, hs, hy.symm⟩)
    · intro hsub
      exact (hsub hx).2 rfl
  · obtain ⟨x, hx⟩ := hS.ne
    refine hmin {x} (S \ {x}) (hS.erase (hsing x hx) ⟨x, x, by simp⟩ ?_ ?_ ?_ rfl)
      ⟨Set.sdiff_subset, ?_⟩
    · intro p hp q hq hpq
      rw [Set.mem_singleton_iff] at hp hq
      exact absurd (hp.trans hq.symm) hpq
    · rw [Set.disjoint_left]
      rintro y hy hy'
      exact hy'.2 hy
    · intro s hs y hy hyA
      have := he y ⟨hyA, s, hs, hy.symm⟩
      subst this
      exact absurd ⟨hyA, s, hs, hy.symm⟩ hea
    · intro hsub
      exact (hsub hx).2 rfl

namespace MinSep

variable {Z : Set V} {u v : V} {S : Set V}

/-- A smaller separation of a part `Y` of `S` by `{a, b}` contradicts minimality. -/
theorem no_smaller (h : MinSep H Z u v S) {Y : Set V} {a b : V} (hab : a ≠ b → H.Adj a b)
    (hYS : Y ⊆ S) (hne : Y.Nonempty) (ha : a ∉ Y) (hb : b ∉ Y)
    (hclosed : ∀ y ∈ Y, ∀ w, H.Adj y w → w ∈ Y ∨ w = a ∨ w = b) {s : V} (hs : s ∈ S)
    (hsY : s ∉ Y) : False := by
  refine h.min {a, b} Y ⟨⟨a, b, subset_rfl⟩, pair_clique hab, hYS.trans h.sub, hne, ?_, ?_⟩
    ⟨hYS, fun hsub => hsY (hsub hs)⟩
  · rw [Set.disjoint_left]
    rintro y (rfl | hy) hy'
    · exact ha hy'
    · rw [Set.mem_singleton_iff] at hy; subst hy; exact hb hy'
  · intro y hy w hw
    rcases hclosed y hy w hw with h | rfl | rfl
    · exact Or.inl h
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

/-- **(1b)** `S` is connected. -/
theorem isConn (h : MinSep H Z u v S) : IsConn H S := by
  intro x hx y hy
  by_contra hxy
  refine h.no_smaller (Y := comp H S x) (fun _ => h.adj) (comp_subset hx)
    ⟨x, mem_comp_self S x⟩ (fun hu => h.huS (comp_subset hx hu))
    (fun hv => h.hvS (comp_subset hx hv)) ?_ hy hxy
  intro a ha w hw
  rcases h.closed a (comp_subset hx ha) w hw with hwS | hw'
  · exact Or.inl (comp_closed ha hwS hw)
  · exact Or.inr hw'

/-- **Lemma T.** Let `c` be an injective walk through `S` from `u` to `v` and `z ∈ S` off the
walk. Without a Theta certificate, `m = 1` and `u`, `c 1`, `v` are all attached to the closure
of `z` in `S` minus the walk. -/
theorem lemmaT (h : MinSep H Z u v S) (hT : ¬ Theta H) {m : ℕ} {c : ℕ → V}
    (hc : IsWalkThrough H S u v m c) (hinj : InjUpTo c (m + 1)) {z : V} (hzS : z ∈ S)
    (hzP : ∀ k, 1 ≤ k → k ≤ m → c k ≠ z) :
    m = 1 ∧ Attached H u (comp H (S \ c '' Set.Icc 1 m) z) ∧
      Attached H (c 1) (comp H (S \ c '' Set.Icc 1 m) z) ∧
      Attached H v (comp H (S \ c '' Set.Icc 1 m) z) := by
  classical
  set T := S \ c '' Set.Icc 1 m with hT'
  set Y := comp H T z with hY
  have hzT : z ∈ T := ⟨hzS, by rintro ⟨k, ⟨h1, h2⟩, e⟩; exact hzP k h1 h2 e⟩
  have hYT : Y ⊆ T := comp_subset hzT
  have hYS : Y ⊆ S := fun y hy => (hYT hy).1
  have hYc : ∀ k ≤ m + 1, c k ∉ Y := by
    intro k hk hkY
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact h.huS (hc.start ▸ hYS hkY)
    rcases Nat.lt_or_ge k (m + 1) with hkm | hkm
    · exact (hYT hkY).2 ⟨k, ⟨hk0, by omega⟩, rfl⟩
    · obtain rfl : k = m + 1 := by omega
      exact h.hvS (hc.stop ▸ hYS hkY)
  -- the attachment indices
  let att : ℕ → Prop := fun k => k ≤ m + 1 ∧ Attached H (c k) Y
  have hnb : ∀ y ∈ Y, ∀ w, H.Adj y w → w ∈ Y ∨ ∃ k, att k ∧ c k = w := by
    intro y hy w hw
    have hatt : Attached H w Y := ⟨y, hy, hw.symm⟩
    rcases h.closed y (hYS hy) w hw with hwS | rfl | rfl
    · by_cases hwP : w ∈ c '' Set.Icc 1 m
      · obtain ⟨k, ⟨h1, h2⟩, rfl⟩ := hwP
        exact Or.inr ⟨k, ⟨by omega, hatt⟩, rfl⟩
      · exact Or.inl (comp_closed hy ⟨hwS, hwP⟩ hw)
    · exact Or.inr ⟨0, ⟨by omega, hc.start ▸ hatt⟩, hc.start⟩
    · exact Or.inr ⟨m + 1, ⟨le_rfl, hc.stop ▸ hatt⟩, hc.stop⟩
  -- (T1): two attachments that are not consecutive on the cycle give a Theta
  have hQ : ∀ i j, att i → att j → i + 2 ≤ j → i = 0 ∧ j = m + 1 := by
    intro i j hi hj hij
    by_contra hne
    refine hT (theta_of_cycle c (m + 1) (fun k hk => hc.adj k (by omega)) ?_ hinj hij hj.1
      hne (isConn_comp T z) hYc hi.2 hj.2)
    rw [hc.start, hc.stop]
    exact h.adj.symm
  -- (T2): otherwise a smaller separation
  have hc1S : c 1 ∈ S := hc.mem 1 le_rfl hc.one_le
  have hc1Y : c 1 ∉ Y := hYc 1 (by omega)
  have hsmall : ∀ a b, (a ≠ b → H.Adj a b) → a ∉ Y → b ∉ Y →
      (∀ k, att k → c k = a ∨ c k = b) → False := by
    intro a b hab ha hb hk
    refine h.no_smaller hab hYS ⟨z, mem_comp_self T z⟩ ha hb ?_ hc1S hc1Y
    intro y hy w hw
    rcases hnb y hy w hw with h' | ⟨k, hk', rfl⟩
    · exact Or.inl h'
    · exact Or.inr (hk k hk')
  by_cases h0m : att 0 ∧ att (m + 1)
  · by_cases hl : ∃ l, att l ∧ l ≠ 0 ∧ l ≠ m + 1
    · obtain ⟨l, hl, hl0, hlm⟩ := hl
      have hl1 : l = 1 := by
        by_contra hne
        have := hQ 0 l h0m.1 hl (by omega)
        omega
      have hlm' : l = m := by
        by_contra hne
        have := hQ l (m + 1) hl h0m.2 (by have := hl.1; omega)
        omega
      subst hl1
      have hm : m = 1 := hlm'.symm
      subst hm
      refine ⟨rfl, hc.start ▸ h0m.1.2, hl.2, hc.stop ▸ h0m.2.2⟩
    · exfalso
      refine hsmall u v (fun _ => h.adj) (hc.start ▸ hYc 0 (by omega))
        (hc.stop ▸ hYc (m + 1) le_rfl) ?_
      intro k hk
      by_cases hk0 : k = 0
      · exact Or.inl (hk0 ▸ hc.start)
      by_cases hkm : k = m + 1
      · exact Or.inr (hkm ▸ hc.stop)
      exact absurd ⟨k, hk, hk0, hkm⟩ hl
  · exfalso
    by_cases hex : ∃ k, att k
    · have hi := Nat.find_spec hex
      set i := Nat.find hex with hi'
      have hall : ∀ k, att k → k = i ∨ k = i + 1 := by
        intro k hk
        have hik : i ≤ k := Nat.find_min' hex hk
        by_contra hne
        obtain ⟨e1, e2⟩ := hQ i k hi hk (by omega)
        rw [e1] at hi
        rw [e2] at hk
        exact h0m ⟨hi, hk⟩
      rcases Nat.lt_or_ge i (m + 1) with him | him
      · refine hsmall (c i) (c (i + 1)) (fun _ => hc.adj i (by omega)) (hYc i (by omega))
          (hYc (i + 1) (by omega)) ?_
        intro k hk
        rcases hall k hk with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · refine hsmall (c m) (c (m + 1)) (fun _ => hc.adj m le_rfl) (hYc m (by omega))
          (hYc (m + 1) le_rfl) ?_
        intro k hk
        have : k = m + 1 := by have := hk.1; rcases hall k hk with e | e <;> omega
        exact Or.inr (this ▸ rfl)
    · refine hsmall u u (fun e => absurd rfl e) (hc.start ▸ hYc 0 (by omega))
        (hc.start ▸ hYc 0 (by omega)) ?_
      intro k hk
      exact absurd ⟨k, hk⟩ hex

end MinSep

end Outerplanar
