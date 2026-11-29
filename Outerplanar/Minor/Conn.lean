/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Minor.Defs
import Mathlib.Order.Interval.Set.Basic

/-!
# Connected sets, closures and the cyclic Theta lemma

Facts (C1)–(C4) of the note:

* `isConn_singleton` (C1, in `Outerplanar/Minor/Defs.lean`);
* `comp H T z`, the vertices reachable from `z` by steps inside `T`: it is connected
  (`isConn_comp`), lies in `T` (`comp_subset`) and is closed under neighbours in `T`
  (`comp_closed`) (C2);
* `isConn_image_Icc`: the image of an interval under an indexed walk is connected (C3);
* `isConn_union`: two connected sets joined by an edge have a connected union (C4).

Then **the cyclic Theta lemma** `theta_of_cycle`: for an injective cyclic sequence
`c 0, …, c N` (consecutive terms adjacent, and `c N ~ c 0`), two terms `c i`, `c j` that are not
consecutive on the cycle, and a connected set `Y` off the cycle attached to both, there is a Theta
certificate with hubs `c i`, `c j`: the two arcs of the cycle between them and `Y`.

## Provenance

Paper proof: `ai_research_notes/k23free/FABLE_EXISTENCE_IDEAS.md`, §2, "Connectivity facts" and
Step 3 (T1) (Fable subagent, refereed by Claude, 2026-11-29).

Formalized by Claude.
-/

namespace Outerplanar

open Relation

variable {V : Type} {H : SimpleGraph V}

/-! ### Steps inside a set -/

theorem Step.mono {T T' : Set V} (h : T ⊆ T') {p q : V} (hs : Step H T p q) : Step H T' p q :=
  ⟨hs.1, h hs.2⟩

theorem reflTransGen_mono {T T' : Set V} (h : T ⊆ T') {x y : V}
    (hr : ReflTransGen (Step H T) x y) : ReflTransGen (Step H T') x y :=
  ReflTransGen.mono (fun _ _ => Step.mono h) _ _ hr

theorem mem_of_reflTransGen {T : Set V} {x y : V} (hr : ReflTransGen (Step H T) x y)
    (hx : x ∈ T) : y ∈ T := by
  induction hr with
  | refl => exact hx
  | tail _ hbc _ => exact hbc.2

theorem reflTransGen_symm {T : Set V} {x y : V} (hr : ReflTransGen (Step H T) x y)
    (hx : x ∈ T) : ReflTransGen (Step H T) y x := by
  induction hr with
  | refl => exact ReflTransGen.refl
  | @tail b c hab hbc ih =>
    exact ReflTransGen.head ⟨hbc.1.symm, mem_of_reflTransGen hab hx⟩ ih

/-- A set is connected if all its points are reachable from one of them. -/
theorem isConn_of_base {X : Set V} {x₀ : V} (hx₀ : x₀ ∈ X)
    (h : ∀ y ∈ X, ReflTransGen (Step H X) x₀ y) : IsConn H X :=
  fun x hx y hy => (reflTransGen_symm (h x hx) hx₀).trans (h y hy)

/-- Climbing an indexed walk inside `X`. -/
theorem reflTransGen_up {X : Set V} (c : ℕ → V) {a b : ℕ}
    (hadj : ∀ k, a ≤ k → k < b → H.Adj (c k) (c (k + 1)))
    (hmem : ∀ k, a ≤ k → k ≤ b → c k ∈ X) (hab : a ≤ b) :
    ReflTransGen (Step H X) (c a) (c b) := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact ReflTransGen.refl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with e | hlt
    · rw [e]
    · exact (ih (fun k h1 h2 => hadj k h1 (by omega)) (fun k h1 h2 => hmem k h1 (by omega))
        (by omega)).tail ⟨hadj b (by omega) (by omega), hmem (b + 1) (by omega) le_rfl⟩

/-- (C3) **The image of an interval under an indexed walk is connected.** -/
theorem isConn_image_Icc (c : ℕ → V) {a b : ℕ}
    (hadj : ∀ k, a ≤ k → k < b → H.Adj (c k) (c (k + 1))) :
    IsConn H (c '' Set.Icc a b) := by
  rcases Nat.lt_or_ge b a with hba | hab
  · rw [Set.Icc_eq_empty (by omega), Set.image_empty]
    intro x hx
    exact absurd hx (Set.notMem_empty x)
  refine isConn_of_base ⟨a, ⟨le_rfl, hab⟩, rfl⟩ ?_
  rintro _ ⟨k, ⟨hk1, hk2⟩, rfl⟩
  exact reflTransGen_up c (fun l h1 h2 => hadj l h1 (by omega))
    (fun l h1 h2 => ⟨l, ⟨h1, by omega⟩, rfl⟩) hk1

/-- (C4) **Two connected sets joined by an edge have a connected union.** -/
theorem isConn_union {X Y : Set V} (hX : IsConn H X) (hY : IsConn H Y) {x y : V} (hx : x ∈ X)
    (hy : y ∈ Y) (hxy : H.Adj x y) : IsConn H (X ∪ Y) := by
  refine isConn_of_base (Or.inl hx) ?_
  rintro z (hz | hz)
  · exact reflTransGen_mono Set.subset_union_left (hX x hx z hz)
  · exact ReflTransGen.head ⟨hxy, Or.inr hy⟩
      (reflTransGen_mono Set.subset_union_right (hY y hy z hz))

/-! ### The closure of a vertex inside a set -/

/-- `comp H T z`: the vertices reachable from `z` by steps inside `T`. -/
def comp (H : SimpleGraph V) (T : Set V) (z : V) : Set V := {y | ReflTransGen (Step H T) z y}

theorem mem_comp_self (T : Set V) (z : V) : z ∈ comp H T z := ReflTransGen.refl

theorem comp_subset {T : Set V} {z : V} (hz : z ∈ T) : comp H T z ⊆ T :=
  fun _ hy => mem_of_reflTransGen hy hz

/-- (C2) Any neighbour in `T` of a point of `comp T z` is in it. -/
theorem comp_closed {T : Set V} {z a b : V} (ha : a ∈ comp H T z) (hb : b ∈ T)
    (hab : H.Adj a b) : b ∈ comp H T z :=
  ReflTransGen.tail ha ⟨hab, hb⟩

/-- (C2) `comp T z` is connected. -/
theorem isConn_comp (T : Set V) (z : V) : IsConn H (comp H T z) := by
  refine isConn_of_base (mem_comp_self T z) ?_
  intro y hy
  change ReflTransGen (Step H T) z y at hy
  induction hy with
  | refl => exact ReflTransGen.refl
  | @tail b c hzb hbc ih => exact ih.tail ⟨hbc.1, ReflTransGen.tail hzb hbc⟩

/-- `comp T z` stays inside every set that contains `z` and is closed under steps into
`comp T z`. -/
theorem comp_subset_of_closed {T Y : Set V} {z : V} (hz : z ∈ Y)
    (h : ∀ a ∈ Y, ∀ b, H.Adj a b → b ∈ T → b ∈ comp H T z → b ∈ Y) : comp H T z ⊆ Y := by
  intro y hy
  change ReflTransGen (Step H T) z y at hy
  induction hy with
  | refl => exact hz
  | @tail b c hzb hbc ih => exact h b ih c hbc.1 hbc.2 (ReflTransGen.tail hzb hbc)

/-- If `comp T z` and `comp T z'` meet and `z' ∈ T`, then `z' ∈ comp T z`. -/
theorem mem_comp_of_inter {T : Set V} {z z' y : V} (hz' : z' ∈ T) (hy : y ∈ comp H T z)
    (hy' : y ∈ comp H T z') : z' ∈ comp H T z :=
  ReflTransGen.trans hy (reflTransGen_symm hy' hz')

/-! ### The cyclic Theta lemma -/

/-- **The cyclic Theta lemma.** Let `c 0, …, c N` be injective with consecutive terms adjacent
and `c N ~ c 0`. If `i + 2 ≤ j ≤ N`, `(i, j) ≠ (0, N)`, and a connected set `Y` avoiding the
cycle is attached to `c i` and to `c j`, there is a Theta certificate. -/
theorem theta_of_cycle (c : ℕ → V) (N : ℕ) (hadj : ∀ k < N, H.Adj (c k) (c (k + 1)))
    (hclose : H.Adj (c N) (c 0)) (hinj : ∀ a ≤ N, ∀ b ≤ N, c a = c b → a = b) {i j : ℕ}
    (hij : i + 2 ≤ j) (hjN : j ≤ N) (hne : ¬ (i = 0 ∧ j = N)) {Y : Set V} (hY : IsConn H Y)
    (hYc : ∀ k ≤ N, c k ∉ Y) (hi : Attached H (c i) Y) (hj : Attached H (c j) Y) :
    Theta H := by
  set X₁ : Set V := c '' Set.Icc (i + 1) (j - 1) with hX₁
  set X₂ : Set V := c '' {k | k ≤ N ∧ (k < i ∨ j < k)} with hX₂
  have mem1 : ∀ k, i + 1 ≤ k → k ≤ j - 1 → c k ∈ X₁ := fun k h1 h2 => ⟨k, ⟨h1, h2⟩, rfl⟩
  have mem2 : ∀ k, k ≤ N → (k < i ∨ j < k) → c k ∈ X₂ := fun k h1 h2 => ⟨k, ⟨h1, h2⟩, rfl⟩
  have hiX₁ : c i ∉ X₁ := by
    rintro ⟨k, ⟨h1, h2⟩, e⟩
    have := hinj k (by omega) i (by omega) e
    omega
  have hjX₁ : c j ∉ X₁ := by
    rintro ⟨k, ⟨h1, h2⟩, e⟩
    have := hinj k (by omega) j (by omega) e
    omega
  have hiX₂ : c i ∉ X₂ := by
    rintro ⟨k, ⟨h1, h2⟩, e⟩
    have := hinj k h1 i (by omega) e
    omega
  have hjX₂ : c j ∉ X₂ := by
    rintro ⟨k, ⟨h1, h2⟩, e⟩
    have := hinj k h1 j (by omega) e
    omega
  have d12 : Disjoint X₁ X₂ := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, ⟨h1, h2⟩, rfl⟩ ⟨k', ⟨h1', h2'⟩, e⟩
    have := hinj k' h1' k (by omega) e
    omega
  have d1Y : Disjoint X₁ Y := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, ⟨h1, h2⟩, rfl⟩
    exact hYc k (by omega)
  have d2Y : Disjoint X₂ Y := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, ⟨h1, h2⟩, rfl⟩
    exact hYc k h1
  have hadj' : ∀ k, i + 1 ≤ k → k < j - 1 → H.Adj (c k) (c (k + 1)) :=
    fun k _ h2 => hadj k (by omega)
  have c1 : IsConn H X₁ := isConn_image_Icc c hadj'
  have c2 : IsConn H X₂ := by
    rcases Nat.lt_or_ge j N with hjN' | hjN'
    · refine isConn_of_base (mem2 N le_rfl (Or.inr hjN')) ?_
      rintro _ ⟨k, ⟨h1, h2⟩, rfl⟩
      rcases h2 with h2 | h2
      · refine ReflTransGen.head ⟨hclose, mem2 0 (by omega) (Or.inl (by omega))⟩ ?_
        exact reflTransGen_up c (fun l _ h => hadj l (by omega))
          (fun l _ h => mem2 l (by omega) (Or.inl (by omega))) (Nat.zero_le k)
      · exact reflTransGen_symm (reflTransGen_up c (fun l _ h => hadj l h)
          (fun l h _ => mem2 l (by omega) (Or.inr (by omega))) h1)
          (mem2 k h1 (Or.inr h2))
    · have hi0 : 0 < i := by omega
      refine isConn_of_base (mem2 0 (by omega) (Or.inl hi0)) ?_
      rintro _ ⟨k, ⟨h1, h2⟩, rfl⟩
      have hk : k < i := by omega
      exact reflTransGen_up c (fun l _ h => hadj l (by omega))
        (fun l _ h => mem2 l (by omega) (Or.inl (by omega))) (Nat.zero_le k)
  have ti1 : Attached H (c i) X₁ := ⟨c (i + 1), mem1 _ le_rfl (by omega), hadj i (by omega)⟩
  have tj1 : Attached H (c j) X₁ := by
    refine ⟨c (j - 1), mem1 _ (by omega) le_rfl, ?_⟩
    have := hadj (j - 1) (by omega)
    rw [show j - 1 + 1 = j by omega] at this
    exact this.symm
  have ti2 : Attached H (c i) X₂ := by
    rcases Nat.eq_zero_or_pos i with hi0 | hi0
    · subst hi0
      exact ⟨c N, mem2 N le_rfl (Or.inr (by omega)), hclose.symm⟩
    · refine ⟨c (i - 1), mem2 _ (by omega) (Or.inl (by omega)), ?_⟩
      have := hadj (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at this
      exact this.symm
  have tj2 : Attached H (c j) X₂ := by
    rcases Nat.lt_or_ge j N with hjN' | hjN'
    · exact ⟨c (j + 1), mem2 _ (by omega) (Or.inr (by omega)), hadj j hjN'⟩
    · obtain rfl : j = N := by omega
      exact ⟨c 0, mem2 0 (by omega) (Or.inl (by omega)), hclose⟩
  have hij' : c i ≠ c j := fun e => by have := hinj i (by omega) j hjN e; omega
  exact ⟨c i, c j, X₁, X₂, Y, hij', d12, d1Y, d2Y, hiX₁, hiX₂, hYc i (by omega), hjX₁, hjX₂,
    hYc j hjN, c1, c2, hY, ti1, ti2, hi, tj1, tj2, hj⟩

end Outerplanar
