/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Top.Walks

/-!
# Contracting the vertices which are still present

`ctr G T y` is the graph `G` with the set `T` contracted to its element `y`. It lives on the same
vertex type: the other vertices of `T` become isolated.

`Core G T S`: the set `S ⊆ T` is connected and carries all edges leaving `T`. Then a subdivision of
`K₂,ₜ` in `ctr G T y` gives a `K₂,ₜ` minor of `G` (`isMinor_of_ctr`). The set `T` itself need not be
connected, so that `G` need not be.

* `R_ctr`: outside `T` the pair recursion does not change;
* `CellList.ctr`: a cell list outside `T` remains one;
* `exists_cell_of_ctr`: a small separator in `ctr G T y` gives a cell in `G`.

## Provenance

`Outerplanar/Wecc/ConnectedBoundary.md`, §2 (Codex). The version for disconnected graphs is by Claude.
Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset Relation

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {T S : Finset V} {y : V}
  {t q : ℕ} {z : ℝ}

/-- The contraction of `T` to `y`. -/
def ctr (G : SimpleGraph V) (T : Finset V) (y : V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ ((a ∉ T ∧ b ∉ T ∧ G.Adj a b) ∨ (a = y ∧ b ∉ T ∧ ∃ s ∈ T, G.Adj s b) ∨
    (b = y ∧ a ∉ T ∧ ∃ s ∈ T, G.Adj s a))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim (fun h => Or.inl ⟨h.2.1, h.1, h.2.2.symm⟩)
    fun h => Or.inr h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem ctr_adj_iff (hy : y ∈ T) {a b : V} (ha : a ∉ T) (hb : b ∉ T) :
    (ctr G T y).Adj a b ↔ G.Adj a b := by
  constructor
  · rintro ⟨-, h | h | h⟩
    · exact h.2.2
    · exact absurd (h.1 ▸ hy) ha
    · exact absurd (h.1 ▸ hy) hb
  · exact fun h => ⟨h.ne, Or.inl ⟨ha, hb, h⟩⟩

theorem ctr_adj_of_mem (hy : y ∈ T) {a s : V} (ha : a ∉ T) (hs : s ∈ T) (h : G.Adj a s) :
    (ctr G T y).Adj a y :=
  ⟨fun e => ha (e ▸ hy), Or.inr (Or.inr ⟨rfl, ha, s, hs, h.symm⟩)⟩

/-- `S` is connected and carries all edges leaving `T`. -/
structure Core (G : SimpleGraph V) (T S : Finset V) : Prop where
  sub : S ⊆ T
  conn : IsConn G (S : Set V)
  out : ∀ s ∈ T, ∀ b, b ∉ T → G.Adj s b → s ∈ S

/-- The vertices of `G` over a vertex of the contraction. -/
def Over (T S : Finset V) (y u z : V) : Prop := (u ∉ T ∧ z = u) ∨ (u = y ∧ z ∈ S)

/-- The union of the fibres. -/
def lift (T S : Finset V) (y : V) (X : Set V) : Set V := {z | ∃ u ∈ X, Over T S y u z}

theorem Over.unique (hS : S ⊆ T) {u u' z : V} (h : Over T S y u z) (h' : Over T S y u' z) :
    u = u' := by
  rcases h with ⟨h1, rfl⟩ | ⟨rfl, h2⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact h4
  · exact absurd (hS h4) h1
  · exact absurd (hS (h4 ▸ h2)) h3
  · exact h3.symm

theorem ctr_adj_over (hc : Core G T S) {u v : V} (h : (ctr G T y).Adj u v) :
    ∃ u' v', Over T S y u u' ∧ Over T S y v v' ∧ G.Adj u' v' := by
  rcases h.2 with h | ⟨h1, h2, s, hs, h3⟩ | ⟨h1, h2, s, hs, h3⟩
  · exact ⟨u, v, Or.inl ⟨h.1, rfl⟩, Or.inl ⟨h.2.1, rfl⟩, h.2.2⟩
  · exact ⟨s, v, Or.inr ⟨h1, hc.out s hs v h2 h3⟩, Or.inl ⟨h2, rfl⟩, h3⟩
  · exact ⟨u, s, Or.inl ⟨h2, rfl⟩, Or.inr ⟨h1, hc.out s hs u h2 h3⟩, h3.symm⟩

/-- Fibres are connected. -/
theorem over_conn (hy : y ∈ T) (hc : Core G T S) {X : Set V} {u a b : V} (hu : u ∈ X)
    (ha : Over T S y u a) (hb : Over T S y u b) : ReflTransGen (Step G (lift T S y X)) a b := by
  rcases ha with ⟨h1, rfl⟩ | ⟨rfl, h2⟩ <;> rcases hb with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rw [h4]
  · exact absurd (h3 ▸ hy) h1
  · exact absurd hy h3
  · have hsub : (S : Set V) ⊆ lift T S u X := fun z hz => ⟨u, hu, Or.inr ⟨rfl, hz⟩⟩
    exact reflTransGen_mono hsub (hc.conn a h2 b h4)

theorem lift_conn (hy : y ∈ T) (hc : Core G T S) {X : Set V} (hX : IsConn (ctr G T y) X) :
    IsConn G (lift T S y X) := by
  rintro a ⟨u, hu, ha⟩ b ⟨v, hv, hb⟩
  have h := hX u hu v hv
  clear hv
  induction h generalizing b with
  | refl => exact over_conn hy hc hu ha hb
  | @tail v w _ hs ih =>
    obtain ⟨v', w', hv', hw', hadj⟩ := ctr_adj_over hc hs.1
    have hw : w ∈ X := hs.2
    refine (ih v' hv').trans (ReflTransGen.head ⟨hadj, w, hw, hw'⟩ (over_conn hy hc hw hw' hb))

/-- A `K₂,ₜ` minor from two poles and `t` further sets. -/
theorem isMinor_K2t_sets {P Q : Set V} {X : Fin t → Set V} (hP : P.Nonempty) (hQ : Q.Nonempty)
    (cP : IsConn G P) (cQ : IsConn G Q) (hPQ : Disjoint P Q) (hPX : ∀ i, Disjoint P (X i))
    (hQX : ∀ i, Disjoint Q (X i)) (hd : ∀ i j, i ≠ j → Disjoint (X i) (X j))
    (cX : ∀ i, IsConn G (X i)) (aP : ∀ i, ∃ x ∈ P, ∃ y ∈ X i, G.Adj x y)
    (aQ : ∀ i, ∃ x ∈ Q, ∃ y ∈ X i, G.Adj x y) :
    IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G := by
  let L : Fin 2 → Set V := ![P, Q]
  have hL (i : Fin 2) : (L i).Nonempty ∧ IsConn G (L i) := by
    fin_cases i
    · exact ⟨hP, cP⟩
    · exact ⟨hQ, cQ⟩
  have hLL (i j : Fin 2) (hne : i ≠ j) : Disjoint (L i) (L j) := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hne
    · exact hPQ
    · exact hPQ.symm
    · exact absurd rfl hne
  have hLR (i : Fin 2) (j : Fin t) : Disjoint (L i) (X j) := by
    fin_cases i
    · exact hPX j
    · exact hQX j
  have ha (i : Fin 2) (j : Fin t) : ∃ x ∈ L i, ∃ y ∈ X j, G.Adj x y := by
    fin_cases i
    · exact aP j
    · exact aQ j
  refine ⟨Sum.elim L X, ?_, ?_, ?_, ?_⟩
  · rintro (i | j)
    · exact (hL i).1
    · obtain ⟨_, _, y, hy, _⟩ := aP j
      exact ⟨y, hy⟩
  · rintro (i | i) (j | j) hne
    · exact Set.disjoint_left.mp (hLL i j (fun e => hne (e ▸ rfl)))
    · exact Set.disjoint_left.mp (hLR i j)
    · exact Set.disjoint_left.mp (hLR j i).symm
    · exact Set.disjoint_left.mp (hd i j (fun e => hne (e ▸ rfl)))
  · rintro (i | j) x hx' y hy
    · exact (hL i).2.walk hx' hy
    · exact (cX j).walk hx' hy
  · rintro (i | i) (j | j) hadj
    · simp at hadj
    · exact ha i j
    · obtain ⟨x, hx', y, hy, hxy⟩ := ha j i
      exact ⟨y, hy, x, hx', hxy.symm⟩
    · simp at hadj

/-- **A subdivision in the contraction gives a minor of `G`.** -/
theorem isMinor_of_ctr (hy : y ∈ T) (hc : Core G T S) (h : HasTopK2t (ctr G T y) t) :
    IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G := by
  obtain ⟨a, b, X, hab, hd, hx⟩ := h
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact HasTopK2t.isMinor ⟨a, b, fun i => i.elim0, hab, fun i => i.elim0, fun i => i.elim0⟩
  have dis : ∀ {X Y : Set V}, Disjoint X Y → Disjoint (lift T S y X) (lift T S y Y) := by
    intro X Y h
    rw [Set.disjoint_left] at h ⊢
    rintro z ⟨u, hu, h1⟩ ⟨u', hu', h2⟩
    exact h hu (h1.unique hc.sub h2 ▸ hu')
  have att : ∀ {a : V} {X : Set V}, Attached (ctr G T y) a X →
      ∃ x ∈ lift T S y {a}, ∃ w ∈ lift T S y X, G.Adj x w := by
    rintro a X ⟨x, hx, hax⟩
    obtain ⟨a', x', h1, h2, h3⟩ := ctr_adj_over hc hax
    exact ⟨a', ⟨a, rfl, h1⟩, x', ⟨x, hx, h2⟩, h3⟩
  have ne : ∀ {a : V} {X : Set V}, Attached (ctr G T y) a X → (lift T S y {a}).Nonempty :=
    fun h => (att h).elim fun x hx => ⟨x, hx.1⟩
  exact isMinor_K2t_sets (ne (hx ⟨0, ht⟩).2.2.2.1) (ne (hx ⟨0, ht⟩).2.2.2.2)
    (lift_conn hy hc (isConn_singleton _ a)) (lift_conn hy hc (isConn_singleton _ b))
    (dis (by simpa using hab)) (fun i => dis (by simpa using (hx i).1))
    (fun i => dis (by simpa using (hx i).2.1)) (fun i j hij => dis (hd i j hij))
    (fun i => lift_conn hy hc (hx i).2.2.1) (fun i => att (hx i).2.2.2.1)
    fun i => att (hx i).2.2.2.2

/-! ### The recursion and the cells -/

theorem adjR_ctr (hy : y ∈ T) {i j : V} (hi : i ∉ T) (hj : j ∉ T) :
    adjR (ctr G T y) i j = adjR G i j := by
  unfold adjR
  by_cases h : G.Adj i j
  · rw [ite_eq_left h, ite_eq_left ((ctr_adj_iff hy hi hj).mpr h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((ctr_adj_iff hy hi hj).mp h')]

theorem R_ctr (hy : y ∈ T) {m : List V} (hm : ∀ w ∈ m, w ∉ T) {i j : V} (hi : i ∉ T) (hj : j ∉ T) :
    R (ctr G T y) z univ m i j = R G z univ m i j := by
  induction m generalizing i j with
  | nil => exact adjR_ctr hy hi hj
  | cons u m ih =>
    have ih' := @ih fun w hw => hm w (List.mem_cons_of_mem _ hw)
    have hu := hm u List.mem_cons_self
    rw [R, R, ih' hi hj, ih' hi hu, ih' hu hj]

theorem CellList.ctr (hy : y ∈ T) {m : List V} (hm : ∀ w ∈ m, w ∉ T) (hc : CellList G q m) :
    CellList (ctr G T y) q m := by
  induction m with
  | nil => trivial
  | cons v m ih =>
    obtain ⟨h1, K, hvK, hK, hcard⟩ := hc
    refine ⟨ih (fun w hw => hm w (List.mem_cons_of_mem _ hw)) h1, K, hvK, hK, le_trans ?_ hcard⟩
    have hKT : ∀ w ∈ K, w ∉ T := fun w hw =>
      (hK w hw).elim (fun e => e ▸ hm v List.mem_cons_self) fun h => hm w (List.mem_cons_of_mem _ h)
    refine (card_le_card (t := (nbd G K).image fun z => if z ∈ T then y else z) ?_).trans
      card_image_le
    intro z hz
    obtain ⟨hzK, a, ha, haz⟩ := mem_nbd.mp hz
    rw [mem_image]
    rcases haz.2 with h | h | ⟨h1, h2, s, hs, h3⟩
    · exact ⟨z, mem_nbd.mpr ⟨hzK, a, ha, h.2.2⟩, by rw [ite_eq_right h.2.1]⟩
    · exact absurd (h.1 ▸ hy) (hKT a ha)
    · exact ⟨s, mem_nbd.mpr ⟨fun h => hKT s h hs, a, ha, h3.symm⟩, by rw [ite_eq_left hs, h1]⟩

open Classical in
/-- A small separator in the contraction gives a small cell. -/
theorem exists_cell_of_ctr (hy : y ∈ T) (hG : ¬ HasTopK2t (ctr G T y) t) {v : V} (hv : v ∉ T) :
    ∃ K : Finset V, v ∈ K ∧ (∀ w ∈ K, w ∉ T) ∧
      (nbd G K).card ≤ t + (T.filter fun s => G.Adj v s).card := by
  obtain ⟨X, C, hX, hvC, hyC, hvX, hyX, hCX, hC⟩ :=
    exists_pair_cut hG (show v ≠ y from fun e => hv (e ▸ hy))
  refine ⟨C \ T, mem_sdiff.mpr ⟨hvC, hv⟩, fun w hw => (mem_sdiff.mp hw).2, ?_⟩
  refine (card_le_card (t := X ∪ T.filter fun s => G.Adj v s) ?_).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right hX.le _))
  intro z hz
  obtain ⟨hz1, a, ha, haz⟩ := mem_nbd.mp hz
  obtain ⟨haC, haT⟩ := mem_sdiff.mp ha
  rw [mem_union, mem_filter]
  by_cases hzT : z ∈ T
  · rcases hC a haC y hyC (ctr_adj_of_mem hy haT hzT haz) with h | h
    · exact absurd h hyX
    · exact Or.inr ⟨hzT, h.1 ▸ haz⟩
  · have hzC : z ∉ C := fun h => hz1 (mem_sdiff.mpr ⟨h, hzT⟩)
    rcases hC a haC z hzC ((ctr_adj_iff hy haT hzT).mpr haz) with h | h
    · exact Or.inl h
    · exact absurd (h.2 ▸ hy) hzT

end Outerplanar.Wecc.Dichotomy
