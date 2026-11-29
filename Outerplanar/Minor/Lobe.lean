/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Minor.Sep

/-!
# Lemma LOBE: a removable piece inside a lobe

Let `H` have no Theta certificate. A *lobe* is a nonempty set `Z` with a set `C` of at most one
vertex, disjoint from `Z`, such that every neighbour of a vertex of `Z` lies in `Z ∪ C`. If every
vertex of `Z` has at least two neighbours, `Z` contains a *piece*:

* `EarPiece H Z` (i): an ear `x 0, …, x (m - 1)` inside `Z` on an edge `u v`; or
* `K4Piece H Z` (ii): a hanging triangle `x, y, t` inside `Z` with apex `w` (a `K₄`).

The proof (`lobe`) takes a minimum separation `S` by `{u, v}` (`exists_minSep`), a shortest walk
through `S` (Lemma SW) and applies Lemma T: either the walk covers `S` and is an ear (Step 4), or
it has one interior vertex `x`, a second path `u y v` exists (5b), `S = {x, y}` (5c),
`u, v, x, y` form a `K₄` (5d), and either `{x, y, u}` or `{x, y, v}` is a piece, or the graph
beyond `u` (or `v`) is a smaller lobe (5e), handled by strong induction on `|Z|`.

## Provenance

Paper proof: `ai_research_notes/k23free/FABLE_EXISTENCE_IDEAS.md`, §1 (statement of LOBE) and
§2, Steps 4 and 5 (Fable subagent, refereed by Claude, 2026-11-29).

Formalized by Claude.
-/

namespace Outerplanar

open Relation

variable {V : Type} {H : SimpleGraph V}

/-- **Piece (i)**: an ear `x 0, …, x (m - 1)` inside `Z` on the edge `u v`. -/
def EarPiece (H : SimpleGraph V) (Z : Set V) : Prop :=
  ∃ (m : ℕ) (x : Fin m → V) (u v : V), 1 ≤ m ∧ Function.Injective x ∧ (∀ j, x j ∈ Z) ∧
    H.Adj u v ∧ (∀ j, x j ≠ u) ∧ (∀ j, x j ≠ v) ∧
    (∀ j y, (∀ j', x j' ≠ y) →
      (H.Adj (x j) y ↔ (j.val = 0 ∧ y = u) ∨ (j.val + 1 = m ∧ y = v))) ∧
    ∀ j j', H.Adj (x j) (x j') ↔ j.val + 1 = j'.val ∨ j'.val + 1 = j.val

/-- **Piece (ii)**: a triangle `x, y, t` inside `Z`, all adjacent to an apex `w`, with no other
neighbours. -/
def K4Piece (H : SimpleGraph V) (Z : Set V) : Prop :=
  ∃ x y t w : V, x ∈ Z ∧ y ∈ Z ∧ t ∈ Z ∧ x ≠ y ∧ x ≠ t ∧ y ≠ t ∧
    H.Adj x y ∧ H.Adj x t ∧ H.Adj y t ∧ H.Adj x w ∧ H.Adj y w ∧ H.Adj t w ∧
    (∀ b, H.Adj x b → b = y ∨ b = t ∨ b = w) ∧ (∀ b, H.Adj y b → b = x ∨ b = t ∨ b = w) ∧
    (∀ b, H.Adj t b → b = x ∨ b = y ∨ b = w)

theorem EarPiece.mono {Z Z' : Set V} (h : EarPiece H Z) (hZ : Z ⊆ Z') : EarPiece H Z' := by
  obtain ⟨m, x, u, v, hm, hinj, hxZ, rest⟩ := h
  exact ⟨m, x, u, v, hm, hinj, fun j => hZ (hxZ j), rest⟩

theorem K4Piece.mono {Z Z' : Set V} (h : K4Piece H Z) (hZ : Z ⊆ Z') : K4Piece H Z' := by
  obtain ⟨x, y, t, w, hx, hy, ht, rest⟩ := h
  exact ⟨x, y, t, w, hZ hx, hZ hy, hZ ht, rest⟩

theorem IsWalkThrough.mono {W W' : Set V} {u v : V} {m : ℕ} {c : ℕ → V}
    (h : IsWalkThrough H W u v m c) (hW : W ⊆ W') : IsWalkThrough H W' u v m c :=
  ⟨h.one_le, h.start, h.stop, h.adj, fun k h1 h2 => hW (h.mem k h1 h2)⟩

/-- A Theta certificate with two singleton sets `{p}`, `{q}` and a third set `X`. -/
theorem theta_of_two {a b p q : V} {X : Set V} (hab : a ≠ b) (hpq : p ≠ q) (hpa : p ≠ a)
    (hpb : p ≠ b) (hqa : q ≠ a) (hqb : q ≠ b) (hap : H.Adj a p) (haq : H.Adj a q)
    (hbp : H.Adj b p) (hbq : H.Adj b q) (hX : IsConn H X) (hpX : p ∉ X) (hqX : q ∉ X)
    (haX : a ∉ X) (hbX : b ∉ X) (ha : Attached H a X) (hb : Attached H b X) : Theta H := by
  refine ⟨a, b, {p}, {q}, X, hab, ?_, ?_, ?_, fun e => hpa (Set.mem_singleton_iff.mp e).symm,
    fun e => hqa (Set.mem_singleton_iff.mp e).symm, haX,
    fun e => hpb (Set.mem_singleton_iff.mp e).symm,
    fun e => hqb (Set.mem_singleton_iff.mp e).symm, hbX, isConn_singleton H p,
    isConn_singleton H q, hX, ⟨p, rfl, hap⟩, ⟨q, rfl, haq⟩, ha, ⟨p, rfl, hbp⟩, ⟨q, rfl, hbq⟩,
    hb⟩
  · exact Set.disjoint_singleton.mpr hpq
  · exact Set.disjoint_singleton_left.mpr hpX
  · exact Set.disjoint_singleton_left.mpr hqX

/-- **Step 4 (and 5a).** A chordless injective walk through `S` covering `S` is an ear. -/
theorem MinSep.earPiece {Z S : Set V} {u v : V} (h : MinSep H Z u v S) {m : ℕ} {c : ℕ → V}
    (hc : IsWalkThrough H S u v m c) (hch : Chordless H c m) (hinj : InjUpTo c (m + 1))
    (hcov : S ⊆ c '' Set.Icc 1 m) : EarPiece H Z := by
  have hxS : ∀ j : Fin m, c (j.val + 1) ∈ S := fun j => hc.mem _ (by omega) (by omega)
  refine ⟨m, fun j => c (j.val + 1), u, v, hc.one_le, ?_, fun j => h.sub (hxS j), h.adj,
    fun j e => h.huS (e ▸ hxS j), fun j e => h.hvS (e ▸ hxS j), ?_, ?_⟩
  · intro j j' e
    have := hinj _ (by omega) _ (by omega) e
    exact Fin.ext (by omega)
  · intro j y hy
    constructor
    · intro hadj
      rcases h.closed _ (hxS j) y hadj with hyS | rfl | rfl
      · obtain ⟨k, ⟨h1, h2⟩, rfl⟩ := hcov hyS
        exact absurd (show c ((⟨k - 1, by omega⟩ : Fin m).val + 1) = c k by
          simp only [show k - 1 + 1 = k by omega]) (hy _)
      · have hadj' := hadj.symm
        rw [← hc.start] at hadj'
        rcases hch 0 (j.val + 1) (by omega) (by omega) hadj' with e | ⟨-, e⟩
        · exact Or.inl ⟨by omega, rfl⟩
        · omega
      · rw [← hc.stop] at hadj
        rcases hch (j.val + 1) (m + 1) (by omega) le_rfl hadj with e | ⟨e, -⟩
        · exact Or.inr ⟨by omega, rfl⟩
        · omega
    · rintro (⟨hj, rfl⟩ | ⟨hj, rfl⟩)
      · have := (hc.adj 0 (by omega)).symm
        rw [hc.start] at this
        simpa [hj] using this
      · have := hc.adj m le_rfl
        rw [hc.stop] at this
        simpa [hj] using this
  · intro j j'
    constructor
    · intro hadj
      rcases Nat.lt_trichotomy j.val j'.val with hlt | heq | hlt
      · rcases hch (j.val + 1) (j'.val + 1) (by omega) (by omega) hadj with e | ⟨e, -⟩
        · exact Or.inl (by omega)
        · omega
      · exact absurd (show (fun j : Fin m => c (j.val + 1)) j = (fun j : Fin m =>
          c (j.val + 1)) j' by simp [heq]) (H.ne_of_adj hadj)
      · rcases hch (j'.val + 1) (j.val + 1) (by omega) (by omega) hadj.symm with e | ⟨e, -⟩
        · exact Or.inr (by omega)
        · omega
    · rintro (e | e)
      · have := hc.adj (j.val + 1) (by omega)
        simpa [show j.val + 1 + 1 = j'.val + 1 by omega] using this
      · have := hc.adj (j'.val + 1) (by omega)
        simpa [show j'.val + 1 + 1 = j.val + 1 by omega] using this.symm

/-- **(5e), one side.** In the `K₄` `x, y, w, o` with `N(x) = {w, o, y}` and `N(y) = {w, o, x}`:
either `{x, y, w}` is a piece with apex `o`, or `w` has a neighbour `zw` outside the `K₄` whose
closure avoiding `w, o` is not attached to `o` (else a Theta certificate) and avoids `x`. -/
theorem arm (hT : ¬ Theta H) {Z : Set V} {w o x y : V} (hwZ : w ∈ Z) (hxZ : x ∈ Z)
    (hyZ : y ∈ Z) (hxy : x ≠ y) (hwo : w ≠ o) (hxy' : H.Adj x y) (hxw : H.Adj x w)
    (hxo : H.Adj x o) (hyw : H.Adj y w) (hyo : H.Adj y o) (hwo' : H.Adj w o)
    (hNx : ∀ b, H.Adj x b → b = w ∨ b = o ∨ b = y)
    (hNy : ∀ b, H.Adj y b → b = w ∨ b = o ∨ b = x) :
    K4Piece H Z ∨ ∃ zw, H.Adj w zw ∧ zw ≠ w ∧ zw ≠ o ∧
      ¬ Attached H o (comp H {w, o}ᶜ zw) ∧ x ∉ comp H {w, o}ᶜ zw := by
  by_cases hN : ∀ b, H.Adj w b → b = x ∨ b = y ∨ b = o
  · left
    refine ⟨x, y, w, o, hxZ, hyZ, hwZ, hxy, H.ne_of_adj hxw, H.ne_of_adj hyw, hxy', hxw, hyw,
      hxo, hyo, hwo', ?_, ?_, hN⟩
    · intro b hb
      rcases hNx b hb with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
    · intro b hb
      rcases hNy b hb with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
  right
  push Not at hN
  obtain ⟨zw, hwz, hzx, hzy, hzo⟩ := hN
  have hzw : zw ≠ w := (H.ne_of_adj hwz).symm
  set T : Set V := {w, o}ᶜ with hT'
  have hzT : zw ∈ T := by
    simp only [hT', Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hzw, hzo⟩
  have hLT : comp H T zw ⊆ T := comp_subset hzT
  -- the closure avoids `x` and `y`
  have hLxy : comp H T zw ⊆ {b | b ∈ T ∧ b ≠ x ∧ b ≠ y} := by
    refine comp_subset_of_closed ⟨hzT, hzx, hzy⟩ ?_
    rintro a ⟨haT, hax, hay⟩ b hab hbT -
    have hbT' := hbT
    simp only [hT', Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      not_or] at haT
    refine ⟨hbT, ?_, ?_⟩
    · rintro rfl
      rcases hNx a hab.symm with h | h | h
      · exact haT.1 h
      · exact haT.2 h
      · exact hay h
    · rintro rfl
      rcases hNy a hab.symm with h | h | h
      · exact haT.1 h
      · exact haT.2 h
      · exact hax h
  refine ⟨zw, hwz, hzw, hzo, ?_, fun hx => (hLxy hx).2.1 rfl⟩
  intro hatt
  have hwL : w ∉ comp H T zw := fun hw => by
    have := hLT hw
    simp [hT'] at this
  have hoL : o ∉ comp H T zw := fun ho => by
    have := hLT ho
    simp [hT'] at this
  exact hT (theta_of_two hwo hxy (H.ne_of_adj hxw) (H.ne_of_adj hxo) (H.ne_of_adj hyw)
    (H.ne_of_adj hyo) hxw.symm hyw.symm hxo.symm hyo.symm (isConn_comp T zw)
    (fun hx => (hLxy hx).2.1 rfl) (fun hy => (hLxy hy).2.2 rfl) hwL hoL
    ⟨zw, mem_comp_self T zw, hwz⟩ hatt)

/-- **(5e), the smaller lobe.** The closure `L` of `zw` avoiding `w, o` is a lobe with the
single attachment `w`, strictly inside `Z`. -/
theorem sublobe [Finite V] {Z C : Set V} (hcl : ∀ z ∈ Z, ∀ y, H.Adj z y → y ∈ Z ∨ y ∈ C)
    {w o zw x : V} (hwZ : w ∈ Z) (hwz : H.Adj w zw) (hzw : zw ≠ w) (hzo : zw ≠ o)
    (hatt : ¬ Attached H o (comp H {w, o}ᶜ zw)) (hxZ : x ∈ Z) (hxL : x ∉ comp H {w, o}ᶜ zw)
    (hLC : ∀ c ∈ C, c ∉ comp H {w, o}ᶜ zw) :
    comp H {w, o}ᶜ zw ⊆ Z ∧ (comp H {w, o}ᶜ zw).ncard < Z.ncard ∧
      (comp H {w, o}ᶜ zw).Nonempty ∧ Disjoint (comp H {w, o}ᶜ zw) {w} ∧
      ∀ a ∈ comp H {w, o}ᶜ zw, ∀ b, H.Adj a b → b ∈ comp H {w, o}ᶜ zw ∨ b ∈ ({w} : Set V) := by
  set T : Set V := {w, o}ᶜ with hT'
  have hzT : zw ∈ T := by
    simp only [hT', Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hzw, hzo⟩
  have hLT : comp H T zw ⊆ T := comp_subset hzT
  have hzZ : zw ∈ Z := (hcl w hwZ zw hwz).resolve_right (fun hc => hLC zw hc (mem_comp_self T zw))
  have hLZ : comp H T zw ⊆ Z := by
    refine comp_subset_of_closed hzZ ?_
    intro a ha b hab _ hbL
    exact (hcl a ha b hab).resolve_right (fun hc => hLC b hc hbL)
  refine ⟨hLZ, Set.ncard_lt_ncard ⟨hLZ, fun hsub => hxL (hsub hxZ)⟩, ⟨zw, mem_comp_self T zw⟩,
    ?_, ?_⟩
  · rw [Set.disjoint_singleton_right]
    intro hw
    have := hLT hw
    simp [hT'] at this
  · intro a ha b hab
    by_cases hbT : b ∈ T
    · exact Or.inl (comp_closed ha hbT hab)
    · simp only [hT', Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        not_or, not_and, not_not] at hbT
      by_cases hbw : b = w
      · exact Or.inr hbw
      · exact absurd ⟨a, ha, (hbT hbw) ▸ hab.symm⟩ hatt

/-- **Lemma LOBE**, by strong induction on `|Z|`. -/
theorem lobe_aux [Finite V] (hT : ¬ Theta H) (n : ℕ) : ∀ Z C : Set V, Z.ncard = n →
    Z.Nonempty → (∃ c, C ⊆ {c}) → Disjoint Z C →
    (∀ z ∈ Z, ∀ y, H.Adj z y → y ∈ Z ∨ y ∈ C) →
    (∀ z ∈ Z, ∃ y y', y ≠ y' ∧ H.Adj z y ∧ H.Adj z y') → EarPiece H Z ∨ K4Piece H Z := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Z C hn hZ hC hZC hcl hdeg
  -- Step 1: a minimum separation
  obtain ⟨u, v, S, h⟩ := exists_minSep hZ hC hZC hcl hdeg
  -- Step 2: a shortest walk through `S`
  obtain ⟨m, c, hc, hch, hinj⟩ :=
    exists_chordless_walkThrough h.isConn h.hu h.hv h.huS h.hvS h.huv
  -- Step 4: the walk covers `S`
  by_cases hcov : S ⊆ c '' Set.Icc 1 m
  · exact Or.inl (h.earPiece hc hch hinj hcov)
  -- Step 3: Lemma T gives `m = 1`
  obtain ⟨z, hzS, hzP⟩ := Set.not_subset.mp hcov
  obtain ⟨rfl, hYu, -, hYv⟩ := h.lemmaT hT hc hinj hzS
    (fun k h1 h2 e => hzP ⟨k, ⟨h1, h2⟩, e⟩)
  set Y := comp H (S \ c '' Set.Icc 1 1) z with hY
  set x := c 1 with hx
  have hxS : x ∈ S := hc.mem 1 le_rfl le_rfl
  have hYS : Y ⊆ S := fun y hy => (comp_subset (show z ∈ S \ c '' Set.Icc 1 1 from
    ⟨hzS, hzP⟩) hy).1
  have hxY : x ∉ Y := fun hxY' => (comp_subset (show z ∈ S \ c '' Set.Icc 1 1 from
    ⟨hzS, hzP⟩) hxY').2 ⟨1, ⟨le_rfl, le_rfl⟩, rfl⟩
  have hux : H.Adj u x := by have := hc.adj 0 (by omega); rwa [hc.start] at this
  have hxv : H.Adj x v := by have := hc.adj 1 le_rfl; rwa [hc.stop] at this
  -- (5b): a second path `u y v`
  obtain ⟨r, q, hq, -, hqinj⟩ := exists_chordless_walkThrough (isConn_comp _ z) hYu hYv
    (fun hu => h.huS (hYS hu)) (fun hv => h.hvS (hYS hv)) h.huv
  obtain ⟨rfl, -, -, -⟩ := h.lemmaT hT (hq.mono hYS) hqinj hxS
    (fun k h1 h2 e => hxY (e ▸ hq.mem k h1 h2))
  set y := q 1 with hy
  have hyY : y ∈ Y := hq.mem 1 le_rfl le_rfl
  have hyS : y ∈ S := hYS hyY
  have hxy : x ≠ y := fun e => hxY (e ▸ hyY)
  have huy : H.Adj u y := by have := hq.adj 0 (by omega); rwa [hq.start] at this
  have hyv : H.Adj y v := by have := hq.adj 1 le_rfl; rwa [hq.stop] at this
  have hxu : x ≠ u := fun e => h.huS (e ▸ hxS)
  have hxv' : x ≠ v := fun e => h.hvS (e ▸ hxS)
  have hyu : y ≠ u := fun e => h.huS (e ▸ hyS)
  have hyv' : y ≠ v := fun e => h.hvS (e ▸ hyS)
  -- (5c): `S = {x, y}`
  have hSxy : ∀ s ∈ S, s = x ∨ s = y := by
    intro s hs
    by_contra hsxy
    push Not at hsxy
    set R : Set V := S \ {x, y} with hR
    have hsR : s ∈ R := ⟨hs, by simp [hsxy.1, hsxy.2]⟩
    have hZ'R : comp H R s ⊆ R := comp_subset hsR
    have hxZ' : x ∉ comp H R s := fun e => (hZ'R e).2 (by simp)
    have hyZ' : y ∉ comp H R s := fun e => (hZ'R e).2 (by simp)
    have huZ' : u ∉ comp H R s := fun e => h.huS (hZ'R e).1
    have hvZ' : v ∉ comp H R s := fun e => h.hvS (hZ'R e).1
    have hnb : ∀ a ∈ comp H R s, ∀ b, H.Adj a b →
        b ∈ comp H R s ∨ b = u ∨ b = v ∨ b = x ∨ b = y := by
      intro a ha b hab
      rcases h.closed a (hZ'R ha).1 b hab with hbS | hb | hb
      · by_cases hbx : b = x
        · exact Or.inr (Or.inr (Or.inr (Or.inl hbx)))
        by_cases hby : b = y
        · exact Or.inr (Or.inr (Or.inr (Or.inr hby)))
        exact Or.inl (comp_closed ha ⟨hbS, by simp [hbx, hby]⟩ hab)
      · exact Or.inr (Or.inl hb)
      · exact Or.inr (Or.inr (Or.inl hb))
    by_cases huv2 : Attached H u (comp H R s) ∧ Attached H v (comp H R s)
    · exact hT (theta_of_two h.huv hxy hxu.symm.symm hxv' hyu hyv' hux huy hxv.symm hyv.symm
        (isConn_comp R s) hxZ' hyZ' huZ' hvZ' huv2.1 huv2.2)
    by_cases hxy2 : Attached H x (comp H R s) ∧ Attached H y (comp H R s)
    · exact hT (theta_of_two hxy h.huv hxu.symm hyu.symm hxv'.symm hyv'.symm hux.symm hxv
        huy.symm hyv (isConn_comp R s) huZ' hvZ' hxZ' hyZ' hxy2.1 hxy2.2)
    obtain ⟨a, ha, haU⟩ : ∃ a, (a = u ∨ a = v) ∧
        ∀ b, (b = u ∨ b = v) → Attached H b (comp H R s) → b = a := by
      by_cases hu' : Attached H u (comp H R s)
      · refine ⟨u, Or.inl rfl, ?_⟩
        rintro b (rfl | rfl) hb
        · rfl
        · exact absurd ⟨hu', hb⟩ huv2
      · refine ⟨v, Or.inr rfl, ?_⟩
        rintro b (rfl | rfl) hb
        · exact absurd hb hu'
        · rfl
    obtain ⟨b, hb, hbU⟩ : ∃ b, (b = x ∨ b = y) ∧
        ∀ b', (b' = x ∨ b' = y) → Attached H b' (comp H R s) → b' = b := by
      by_cases hx' : Attached H x (comp H R s)
      · refine ⟨x, Or.inl rfl, ?_⟩
        rintro b' (rfl | rfl) hb'
        · rfl
        · exact absurd ⟨hx', hb'⟩ hxy2
      · refine ⟨y, Or.inr rfl, ?_⟩
        rintro b' (rfl | rfl) hb'
        · exact absurd hb' hx'
        · rfl
    have hab : H.Adj a b := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      exacts [hux, huy, hxv.symm, hyv.symm]
    have haZ' : a ∉ comp H R s := by rcases ha with rfl | rfl <;> assumption
    have hbZ' : b ∉ comp H R s := by rcases hb with rfl | rfl <;> assumption
    refine h.no_smaller (fun _ => hab) (fun t ht => (hZ'R ht).1) ⟨s, mem_comp_self R s⟩
      haZ' hbZ' ?_ hxS hxZ'
    intro t ht w hw
    have hatt : Attached H w (comp H R s) := ⟨t, ht, hw.symm⟩
    rcases hnb t ht w hw with h' | h' | h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl (haU w (Or.inl h') hatt))
    · exact Or.inr (Or.inl (haU w (Or.inr h') hatt))
    · exact Or.inr (Or.inr (hbU w (Or.inl h') hatt))
    · exact Or.inr (Or.inr (hbU w (Or.inr h') hatt))
  -- (5d): `x ~ y`, so `u, v, x, y` is a `K₄` with `N(x) = {u, v, y}`, `N(y) = {u, v, x}`
  have hxy' : H.Adj x y := by
    rcases (h.isConn x hxS y hyS).cases_head with e | ⟨b, hb, -⟩
    · exact absurd e hxy
    · rcases hSxy b hb.2 with rfl | rfl
      · exact absurd hb.1 (H.loopless.irrefl _)
      · exact hb.1
  have hNx : ∀ b, H.Adj x b → b = u ∨ b = v ∨ b = y := by
    intro b hb
    rcases h.closed x hxS b hb with hbS | hb' | hb'
    · rcases hSxy b hbS with rfl | rfl
      · exact absurd hb (H.loopless.irrefl _)
      · exact Or.inr (Or.inr rfl)
    · exact Or.inl hb'
    · exact Or.inr (Or.inl hb')
  have hNy : ∀ b, H.Adj y b → b = u ∨ b = v ∨ b = x := by
    intro b hb
    rcases h.closed y hyS b hb with hbS | hb' | hb'
    · rcases hSxy b hbS with rfl | rfl
      · exact Or.inr (Or.inr rfl)
      · exact absurd hb (H.loopless.irrefl _)
    · exact Or.inl hb'
    · exact Or.inr (Or.inl hb')
  have hNx' : ∀ b, H.Adj x b → b = v ∨ b = u ∨ b = y := by
    intro b hb; rcases hNx b hb with h' | h' | h' <;> simp [h']
  have hNy' : ∀ b, H.Adj y b → b = v ∨ b = u ∨ b = x := by
    intro b hb; rcases hNy b hb with h' | h' | h' <;> simp [h']
  have hxZ : x ∈ Z := h.sub hxS
  have hyZ : y ∈ Z := h.sub hyS
  -- (5e): the third vertex
  obtain ⟨c₀, hc₀⟩ := hC
  have hZu : u ∉ C → u ∈ Z := fun huC => (hcl x hxZ u hux.symm).resolve_right huC
  have hZv : v ∉ C → v ∈ Z := fun hvC => (hcl x hxZ v hxv).resolve_right hvC
  -- the recursion on the smaller lobe beyond `w`
  have recurse : ∀ w o zw, (w = u ∧ o = v ∨ w = v ∧ o = u) → w ∈ Z → H.Adj w zw → zw ≠ w →
      zw ≠ o → ¬ Attached H o (comp H {w, o}ᶜ zw) → x ∉ comp H {w, o}ᶜ zw →
      (∀ c ∈ C, c ∉ comp H {w, o}ᶜ zw) → EarPiece H Z ∨ K4Piece H Z := by
    intro w o zw _ hwZ hwz hzw hzo hatt hxL hLC
    obtain ⟨hLZ, hlt, hLne, hLw, hLcl⟩ := sublobe hcl hwZ hwz hzw hzo hatt hxZ hxL hLC
    rcases ih _ (hn ▸ hlt) _ {w} rfl hLne ⟨w, subset_rfl⟩ hLw hLcl
      (fun t ht => hdeg t (hLZ ht)) with hp | hp
    · exact Or.inl (hp.mono hLZ)
    · exact Or.inr (hp.mono hLZ)
  have armu := fun huC : u ∉ C => arm hT (hZu huC) hxZ hyZ hxy h.huv hxy' hux.symm hxv
    huy.symm hyv h.adj hNx hNy
  have armv := fun hvC : v ∉ C => arm hT (hZv hvC) hxZ hyZ hxy h.huv.symm hxy' hxv hux.symm
    hyv huy.symm h.adj.symm hNx' hNy'
  have hpair : ({v, u} : Set V)ᶜ = ({u, v} : Set V)ᶜ := by rw [Set.pair_comm]
  by_cases huC : u ∈ C
  · -- `C = {u}`: go beyond `v`
    have hc₀u : c₀ = u := (hc₀ huC).symm
    have hvC : v ∉ C := fun hv => h.huv ((hc₀ huC).trans (hc₀ hv).symm)
    rcases armv hvC with hp | ⟨zv, hvz, hzv, hzu, hatt, hxL⟩
    · exact Or.inr hp
    refine recurse v u zv (Or.inr ⟨rfl, rfl⟩) (hZv hvC) hvz hzv hzu hatt hxL ?_
    intro t ht htL
    have htu : t = u := (hc₀ ht).trans hc₀u
    subst htu
    have := comp_subset (show zv ∈ ({v, t} : Set V)ᶜ by simp [hzv, hzu]) htL
    simp at this
  by_cases hvC : v ∈ C
  · -- `C = {v}`: go beyond `u`
    have hc₀v : c₀ = v := (hc₀ hvC).symm
    rcases armu huC with hp | ⟨zu, huz, hzu, hzv, hatt, hxL⟩
    · exact Or.inr hp
    refine recurse u v zu (Or.inl ⟨rfl, rfl⟩) (hZu huC) huz hzu hzv hatt hxL ?_
    intro t ht htL
    have htv : t = v := (hc₀ ht).trans hc₀v
    subst htv
    have := comp_subset (show zu ∈ ({u, t} : Set V)ᶜ by simp [hzu, hzv]) htL
    simp at this
  -- neither `u` nor `v` is in `C`
  rcases armu huC with hp | ⟨zu, huz, hzu, hzv, hattu, hxLu⟩
  · exact Or.inr hp
  rcases armv hvC with hp | ⟨zv, hvz, hzv', hzu', hattv, hxLv⟩
  · exact Or.inr hp
  by_cases hLu : ∀ t ∈ C, t ∉ comp H {u, v}ᶜ zu
  · exact recurse u v zu (Or.inl ⟨rfl, rfl⟩) (hZu huC) huz hzu hzv hattu hxLu hLu
  by_cases hLv : ∀ t ∈ C, t ∉ comp H {v, u}ᶜ zv
  · exact recurse v u zv (Or.inr ⟨rfl, rfl⟩) (hZv hvC) hvz hzv' hzu' hattv hxLv hLv
  exfalso
  push Not at hLu hLv
  obtain ⟨t, htC, htu⟩ := hLu
  obtain ⟨t', htC', htv⟩ := hLv
  have htt : t' = t := (hc₀ htC').trans (hc₀ htC).symm
  subst htt
  rw [hpair] at htv
  have hzvu : zv ∈ comp H {u, v}ᶜ zu :=
    mem_comp_of_inter (by simp [hzv', hzu']) htu htv
  exact hattu ⟨zv, hzvu, hvz⟩

/-- **Lemma LOBE.** Without a Theta certificate, a lobe `(Z, C)` whose vertices all have degree
at least two contains a piece. -/
theorem lobe [Finite V] (hT : ¬ Theta H) {Z C : Set V} (hZ : Z.Nonempty) (hC : ∃ c, C ⊆ {c})
    (hZC : Disjoint Z C) (hcl : ∀ z ∈ Z, ∀ y, H.Adj z y → y ∈ Z ∨ y ∈ C)
    (hdeg : ∀ z ∈ Z, ∃ y y', y ≠ y' ∧ H.Adj z y ∧ H.Adj z y') :
    EarPiece H Z ∨ K4Piece H Z :=
  lobe_aux hT _ Z C rfl hZ hC hZC hcl hdeg

end Outerplanar
