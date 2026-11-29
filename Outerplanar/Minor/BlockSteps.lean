/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Minor.Glue
import Outerplanar.Minor.Induction

/-!
# Block decompositions of `K₂,₃`-minor-free graphs: the easy steps

`HasBD G U := ∃ ι, Nonempty (BlockDecompK (restrict G U) ι)` is the invariant of the induction
in `Outerplanar/Minor/BlockBuild.lean`. This file proves the steps that do not extend a block:

* `hasBD_empty`: the empty set has no blocks;
* `hasBD_star`: new vertices `x j`, pairwise adjacent and adjacent only to `w` among the old
  ones, form a new complete block glued at `w` (a pendant vertex with one neighbour: `⊤` on
  `Fin 2`; a hanging triangle: `⊤` on `Fin 4`);
* `hasBD_pendant`: a pendant vertex with no neighbour changes nothing, and one with one
  neighbour is `hasBD_star`.

It also proves the two Theta certificates of the ear step: an ear on an edge of a complete block
with at least four vertices (`theta_of_top`), and an ear on a chord of a polygon dissection
(`theta_of_chord`, via `theta_of_cycle`).

## Provenance

Paper proof: `ai_research_notes/k23free/FABLE_EXISTENCE_IDEAS.md`, §4 and §7 (Fable subagent,
refereed by Claude, 2026-11-29).

Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar

open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `G` restricted to `U` has a decomposition into blocks that are polygon dissections or
complete graphs. -/
def HasBD (G : SimpleGraph V) (U : Finset V) : Prop :=
  ∃ ι : Type, Nonempty (BlockDecompK (restrict G (U : Set V)) ι)

section Steps

variable {G : SimpleGraph V}

theorem restrict_sub_iff {S U : Finset V} (h : S ⊆ U) (a b : V) :
    (restrict G (S : Set V)).Adj a b ↔
      (restrict G (U : Set V)).Adj a b ∧ a ∈ (S : Set V) ∧ b ∈ (S : Set V) := by
  simp only [restrict_adj, Finset.mem_coe]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h h2, h h3⟩, h2, h3⟩, fun ⟨⟨h1, _, _⟩, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

theorem BlockDecompK.mem_restrict {S : Set V} {ι : Type} (D : BlockDecompK (restrict G S) ι)
    (i : ι) (a : Fin (D.n i)) : D.ψ i a ∈ S := by
  obtain ⟨b, hb⟩ := D.exists_adj i a
  exact hb.2.1

theorem BlockDecompK.adj_restrict {S : Set V} {ι : Type} (D : BlockDecompK (restrict G S) ι)
    {i : ι} {a b : Fin (D.n i)} : G.Adj (D.ψ i a) (D.ψ i b) ↔ (D.H i).Adj a b := by
  classical
  rw [← BlockDecompK.adj_block (D := D)]
  exact ⟨fun h => ⟨h, D.mem_restrict i a, D.mem_restrict i b⟩, fun h => h.1⟩

/-! ### The empty set and pendant vertices -/

theorem hasBD_empty : HasBD G ∅ :=
  ⟨Empty, ⟨⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim,
    fun i => i.elim, fun x _ => ⟨fun h => (Finset.notMem_empty x h.2.1).elim,
      fun ⟨i, _⟩ => i.elim⟩, fun i => i.elim, fun i => i.elim⟩⟩⟩

/-- The star labelling: `w`, then `x 0, …, x (m - 1)`. -/
def starψ (w : V) {m : ℕ} (x : Fin m → V) (a : Fin (m + 1)) : V :=
  if h : a.val = 0 then w else x ⟨a.val - 1, by omega⟩

theorem starψ_zero (w : V) {m : ℕ} (x : Fin m → V) {a : Fin (m + 1)} (h : a.val = 0) :
    starψ w x a = w := by
  simp only [starψ, h, ↓reduceDIte]

theorem starψ_pos (w : V) {m : ℕ} (x : Fin m → V) {a : Fin (m + 1)} (h : a.val ≠ 0) :
    starψ w x a = x ⟨a.val - 1, by omega⟩ := by
  simp only [starψ, h, ↓reduceDIte]

theorem starψ_succ (w : V) {m : ℕ} (x : Fin m → V) (j : Fin m) :
    starψ w x ⟨j.val + 1, by omega⟩ = x j := by
  rw [starψ_pos w x (by simp only; omega)]
  simp only [Nat.add_sub_cancel]

/-- **A complete block glued at one vertex `w`**: new vertices `x j`, pairwise adjacent, each
adjacent only to `w` among the old ones. -/
theorem hasBD_star (S : Finset V) (hS : HasBD G S) (w : V) (hw : w ∈ S) {m : ℕ} (hm : 1 ≤ m)
    (x : Fin m → V) (hinj : Function.Injective x) (hxS : ∀ j, x j ∉ S)
    (hold : ∀ j, ∀ y ∈ S, G.Adj (x j) y ↔ y = w)
    (hnew : ∀ j j', G.Adj (x j) (x j') ↔ j ≠ j') : HasBD G (S ∪ univ.image x) := by
  obtain ⟨ι, ⟨D⟩⟩ := hS
  have hsub : S ⊆ S ∪ univ.image x := subset_union_left
  have hxU : ∀ j, x j ∈ S ∪ univ.image x :=
    fun j => mem_union_right _ (mem_image_of_mem _ (mem_univ j))
  have hmemS : ∀ a, starψ w x a ∈ (S : Set V) → a.val = 0 := by
    intro a ha
    by_contra h
    rw [starψ_pos w x h] at ha
    exact hxS _ ha
  have hU : ∀ a, starψ w x a ∈ S ∪ univ.image x := by
    intro a
    by_cases h : a.val = 0
    · rw [starψ_zero w x h]; exact hsub hw
    · rw [starψ_pos w x h]; exact hxU _
  have hrange : ∀ z ∈ S ∪ univ.image x, z ∉ S → ∃ j, x j = z := by
    intro z hz hzS
    rcases mem_union.mp hz with h | h
    · exact absurd h hzS
    · obtain ⟨j, -, rfl⟩ := mem_image.mp h
      exact ⟨j, rfl⟩
  have hinj' : Function.Injective (starψ w x) := by
    intro a b e
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
    · exact Fin.ext (ha.trans hb.symm)
    · rw [starψ_zero w x ha, starψ_pos w x hb] at e
      exact absurd (by rw [← e]; exact hw) (hxS _)
    · rw [starψ_pos w x ha, starψ_zero w x hb] at e
      exact absurd (by rw [e]; exact hw) (hxS _)
    · rw [starψ_pos w x ha, starψ_pos w x hb] at e
      have := congrArg Fin.val (hinj e)
      simp only at this
      exact Fin.ext (by omega)
  have hH : ∀ a b, (⊤ : SimpleGraph (Fin (m + 1))).Adj a b ↔
      (restrict G ((S ∪ univ.image x : Finset V) : Set V)).Adj (starψ w x a)
        (starψ w x b) := by
    intro a b
    rw [top_adj]
    constructor
    · intro hab
      refine ⟨?_, hU a, hU b⟩
      by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
      · exact absurd (Fin.ext (ha.trans hb.symm)) hab
      · rw [starψ_zero w x ha, starψ_pos w x hb]
        exact ((hold _ w hw).mpr rfl).symm
      · rw [starψ_pos w x ha, starψ_zero w x hb]
        exact (hold _ w hw).mpr rfl
      · rw [starψ_pos w x ha, starψ_pos w x hb]
        refine (hnew _ _).mpr fun e => hab (Fin.ext ?_)
        have := congrArg Fin.val e
        simp only at this
        omega
    · intro h e
      subst e
      exact h.ne rfl
  have hout : ∀ v z, (restrict G ((S ∪ univ.image x : Finset V) : Set V)).Adj v z →
      v ∉ (S : Set V) → (∃ a, starψ w x a = v) ∧ ∃ b, starψ w x b = z := by
    rintro v z ⟨hvz, hv, hz⟩ hvS
    obtain ⟨j, rfl⟩ := hrange v hv hvS
    refine ⟨⟨_, starψ_succ w x j⟩, ?_⟩
    by_cases hzS : z ∈ S
    · exact ⟨⟨0, by omega⟩, by rw [starψ_zero w x rfl, (hold j z hzS).mp hvz]⟩
    · obtain ⟨j', rfl⟩ := hrange z hz hzS
      exact ⟨_, starψ_succ w x j'⟩
  refine ⟨Option ι, glue D id (fun _ _ h => h) ⊤ (starψ w x) (restrict_sub_iff hsub)
    (by omega) (Or.inr rfl) hinj' hH hout (fun i hi => absurd rfl (hi i)) ?_ ?_ ?_⟩
  · intro j a b a' b' ha hb
    have h1 := hmemS a' (by rw [ha]; exact D.mem_restrict j a)
    have h2 := hmemS b' (by rw [hb]; exact D.mem_restrict j b)
    rw [starψ_zero w x h1] at ha
    rw [starψ_zero w x h2] at hb
    exact D.inj j (ha.symm.trans hb)
  · intro j c d hc hd
    have : c = d := Fin.ext ((hmemS c hc).trans (hmemS d hd).symm)
    subst this
    exact Reachable.refl _
  · intro a b hab ha hb
    exact absurd (Fin.ext ((hmemS a ha).trans (hmemS b hb).symm)) hab

/-- **A pendant vertex.** -/
theorem hasBD_pendant [DecidableRel G.Adj] (S : Finset V) (x : V) (hx : x ∉ S)
    (hS : HasBD G S) (hdeg : (S.filter (G.Adj x)).card ≤ 1) : HasBD G (insert x S) := by
  rcases Nat.lt_or_ge (S.filter (G.Adj x)).card 1 with h0 | h1
  · have hno : ∀ z ∈ S, ¬ G.Adj x z := fun z hz hxz => by
      have := card_pos.mpr ⟨z, mem_filter.mpr ⟨hz, hxz⟩⟩
      omega
    have heq : restrict G ((insert x S : Finset V) : Set V) = restrict G (S : Set V) := by
      ext a b
      simp only [restrict_adj, coe_insert, Set.mem_insert_iff, mem_coe]
      constructor
      · rintro ⟨h, ha | ha, hb | hb⟩
        · subst ha hb
          exact (h.ne rfl).elim
        · subst ha
          exact absurd h (hno b hb)
        · subst hb
          exact absurd h.symm (hno a ha)
        · exact ⟨h, ha, hb⟩
      · rintro ⟨h, ha, hb⟩
        exact ⟨h, Or.inr ha, Or.inr hb⟩
    unfold HasBD
    rw [heq]
    exact hS
  · obtain ⟨y, hy⟩ := card_eq_one.mp (by omega : (S.filter (G.Adj x)).card = 1)
    have hyS : y ∈ S ∧ G.Adj x y := mem_filter.mp (by rw [hy]; exact mem_singleton_self y)
    have := hasBD_star S hS y hyS.1 le_rfl (fun _ : Fin 1 => x)
      (fun _ _ _ => Subsingleton.elim _ _) (fun _ => hx) (fun _ z hz => ⟨fun h => by
        have : z ∈ S.filter (G.Adj x) := mem_filter.mpr ⟨hz, h⟩
        rw [hy] at this
        exact mem_singleton.mp this, fun e => e ▸ hyS.2⟩)
      (fun j j' => ⟨fun h => (h.ne rfl).elim, fun h => absurd (Subsingleton.elim j j') h⟩)
    have himg : S ∪ univ.image (fun _ : Fin 1 => x) = insert x S := by
      ext z
      simp
    rwa [himg] at this

/-! ### Theta certificates from an ear -/

/-- The vertices of an ear form a connected set containing its two ends. -/
theorem ear_set {S : Finset V} {m : ℕ} (hm : 1 ≤ m) (x : Fin m → V) (hxS : ∀ j, x j ∉ S)
    (hnew : ∀ j j', G.Adj (x j) (x j') ↔ j.val + 1 = j'.val ∨ j'.val + 1 = j.val) :
    ∃ Y : Set V, IsConn G Y ∧ (∀ z ∈ Y, z ∉ S) ∧ x ⟨0, hm⟩ ∈ Y ∧
      x ⟨m - 1, by omega⟩ ∈ Y := by
  let c : ℕ → V := fun k => if h : k < m then x ⟨k, h⟩ else x ⟨0, hm⟩
  have hc : ∀ k (h : k < m), c k = x ⟨k, h⟩ := fun k h => by simp only [c, h, ↓reduceDIte]
  refine ⟨c '' Set.Icc 0 (m - 1), isConn_image_Icc c ?_, ?_,
    ⟨0, ⟨le_rfl, by omega⟩, hc 0 hm⟩, ⟨m - 1, ⟨by omega, le_rfl⟩, hc _ _⟩⟩
  · intro k _ hk
    rw [hc k (by omega), hc (k + 1) (by omega)]
    exact (hnew _ _).mpr (Or.inl rfl)
  · rintro _ ⟨k, ⟨-, hk⟩, rfl⟩
    rw [hc k (by omega)]
    exact hxS _

/-- **An ear on an edge of a complete block of at least four vertices gives a Theta.** -/
theorem theta_of_top {S : Finset V} {ι : Type} (D : BlockDecompK (restrict G (S : Set V)) ι)
    {i : ι} (ht : D.H i = ⊤) (h4 : 4 ≤ D.n i) {a b : Fin (D.n i)} (hab : a ≠ b) {Y : Set V}
    (hY : IsConn G Y) (hYS : ∀ z ∈ Y, z ∉ S) (ha : Attached G (D.ψ i a) Y)
    (hb : Attached G (D.ψ i b) Y) : Theta G := by
  have hcard : 1 < ((univ.erase a).erase b).card := by
    have h1 := pred_card_le_card_erase (s := univ.erase a) (a := b)
    have h2 := pred_card_le_card_erase (s := (univ : Finset (Fin (D.n i)))) (a := a)
    rw [card_univ, Fintype.card_fin] at h2
    omega
  obtain ⟨c, hc, d, hd, hcd⟩ := one_lt_card.mp hcard
  simp only [mem_erase, mem_univ, and_true] at hc hd
  have hadj : ∀ s t : Fin (D.n i), s ≠ t → G.Adj (D.ψ i s) (D.ψ i t) :=
    fun s t h => D.adj_restrict.mpr (by rw [ht]; exact h)
  have hne : ∀ s t, s ≠ t → D.ψ i s ≠ D.ψ i t := fun s t h e => h (D.inj i e)
  have hYv : ∀ s, D.ψ i s ∉ Y := fun s h => hYS _ h (D.mem_restrict i s)
  have hns : ∀ s t, s ≠ t → D.ψ i s ∉ ({D.ψ i t} : Set V) :=
    fun s t h h' => hne s t h (Set.mem_singleton_iff.mp h')
  exact ⟨D.ψ i a, D.ψ i b, {D.ψ i c}, {D.ψ i d}, Y, hne a b hab,
    Set.disjoint_singleton.mpr (hne c d hcd), Set.disjoint_singleton_left.mpr (hYv c),
    Set.disjoint_singleton_left.mpr (hYv d), hns a c (Ne.symm hc.2), hns a d (Ne.symm hd.2),
    hYv a, hns b c (Ne.symm hc.1), hns b d (Ne.symm hd.1), hYv b, isConn_singleton G _,
    isConn_singleton G _, hY, ⟨_, Set.mem_singleton _, hadj a c (Ne.symm hc.2)⟩,
    ⟨_, Set.mem_singleton _, hadj a d (Ne.symm hd.2)⟩, ha,
    ⟨_, Set.mem_singleton _, hadj b c (Ne.symm hc.1)⟩,
    ⟨_, Set.mem_singleton _, hadj b d (Ne.symm hd.1)⟩, hb⟩

/-- **An ear on a chord of a polygon dissection gives a Theta.** -/
theorem theta_of_chord {S : Finset V} {ι : Type} (D : BlockDecompK (restrict G (S : Set V)) ι)
    {i : ι} (hd : IsDissection (D.H i)) {a b : Fin (D.n i)} (hab : a.val + 2 ≤ b.val)
    (hne : ¬ (a.val = 0 ∧ b.val + 1 = D.n i)) {Y : Set V} (hY : IsConn G Y)
    (hYS : ∀ z ∈ Y, z ∉ S) (ha : Attached G (D.ψ i a) Y) (hb : Attached G (D.ψ i b) Y) :
    Theta G := by
  have h2 := D.two_le i
  have hbn := b.isLt
  let c : ℕ → V := fun k => if h : k < D.n i then D.ψ i ⟨k, h⟩ else D.ψ i ⟨0, by omega⟩
  have hc : ∀ k (h : k < D.n i), c k = D.ψ i ⟨k, h⟩ := fun k h => by
    simp only [c, h, ↓reduceDIte]
  refine theta_of_cycle c (D.n i - 1) ?_ ?_ ?_ hab (by omega) (by omega) hY ?_ ?_ ?_
  · intro k hk
    rw [hc k (by omega), hc (k + 1) (by omega)]
    exact D.adj_restrict.mpr (hd.1 _ _ rfl)
  · rw [hc _ (by omega), hc 0 (by omega)]
    refine (D.adj_restrict.mpr (hd.2.1 _ _ rfl (by show D.n i - 1 + 1 = D.n i; omega)
      fun e => ?_)).symm
    have := congrArg Fin.val e
    simp only at this
    omega
  · intro k hk l hl e
    rw [hc k (by omega), hc l (by omega)] at e
    have := congrArg Fin.val (D.inj i e)
    simpa using this
  · intro k hk h
    rw [hc k (by omega)] at h
    exact hYS _ h (D.mem_restrict i _)
  · rw [hc _ a.isLt]
    exact ha
  · rw [hc _ b.isLt]
    exact hb

end Steps

end Outerplanar
