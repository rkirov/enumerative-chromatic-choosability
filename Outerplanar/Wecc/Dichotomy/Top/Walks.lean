/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Top.Order

/-!
# The pair recursion along an elimination order

`R G z A m i j` starts as the adjacency indicator and is updated, for every vertex `u` of the list
`m` lying in `A` (tail first), by `R i j + z * R i u * R u j`. It dominates the total weight of the
interactions containing the pair `i j` after the vertices of `m` have been averaged out.

For a cell list in a graph without a subdivision of `K₂,ₜ` and `16 z q ≤ 1`:

* `R_le`: `R i j ≤ [i ~ j] + 8 z t`;
* `fwd_le`: for the vertex `v` eliminated after `m`, the sum of `R v w - [v ~ w]` over all
  remaining `w` is at most `8 z q (t + q)`, and `v` has at most `q` remaining neighbours.

No bound depends on the number of vertices. The main step is `Removal`: dropping one vertex `x`
from the set `A` of eliminated vertices costs `z γ R i x * R x j` with `γ ≤ 2`. The factor `γ`
accounts for repeated visits to `x`. It is controlled because the total weight leaving `x`
decreases with every elimination, by at least half of the weight consumed.

## Provenance

The recursion is inequality (7) of `Outerplanar/Wecc/TopologicalDichotomy.md` (Codex) for one vertex
at a time. The proof of the bounds by removal is by Claude. Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t q : ℕ} {z : ℝ}

open Classical in
/-- The adjacency indicator. -/
noncomputable def adjR (G : SimpleGraph V) (i j : V) : ℝ := if G.Adj i j then 1 else 0

theorem adjR_nonneg (i j : V) : 0 ≤ adjR G i j := by unfold adjR; split_ifs <;> norm_num

theorem adjR_le_one (i j : V) : adjR G i j ≤ 1 := by unfold adjR; split_ifs <;> norm_num

theorem adjR_comm (i j : V) : adjR G i j = adjR G j i := by
  by_cases h : G.Adj i j
  · simp [adjR, h, h.symm]
  · have h' : ¬ G.Adj j i := fun e => h e.symm
    simp [adjR, h, h']

theorem adjR_eq_zero {i j : V} (h : ¬ G.Adj i j) : adjR G i j = 0 := by simp [adjR, h]

/-- The pair recursion. -/
noncomputable def R (G : SimpleGraph V) (z : ℝ) (A : Finset V) : List V → V → V → ℝ
  | [], i, j => adjR G i j
  | u :: m, i, j => R G z A m i j + if u ∈ A then z * R G z A m i u * R G z A m u j else 0

theorem R_nonneg (hz : 0 ≤ z) (A : Finset V) (m : List V) (i j : V) : 0 ≤ R G z A m i j := by
  induction m generalizing i j with
  | nil => exact adjR_nonneg i j
  | cons u m ih =>
    rw [R]
    refine add_nonneg (ih i j) ?_
    split_ifs
    · exact mul_nonneg (mul_nonneg hz (ih _ _)) (ih _ _)
    · exact le_rfl

theorem adjR_le_R (hz : 0 ≤ z) (A : Finset V) (m : List V) (i j : V) : adjR G i j ≤ R G z A m i j := by
  induction m generalizing i j with
  | nil => exact le_rfl
  | cons u m ih =>
    have h1 := R_nonneg (G := G) hz A m
    rw [R]
    refine (ih i j).trans (le_add_of_nonneg_right ?_)
    split_ifs
    · exact mul_nonneg (mul_nonneg hz (h1 _ _)) (h1 _ _)
    · exact le_rfl

theorem R_comm (A : Finset V) (m : List V) (i j : V) : R G z A m i j = R G z A m j i := by
  induction m generalizing i j with
  | nil => exact adjR_comm i j
  | cons u m ih => rw [R, R, ih i j, ih i u, ih u j]; congr 1; split_ifs <;> ring

theorem R_congr {A A' : Finset V} {m : List V} (h : ∀ u ∈ m, u ∈ A ↔ u ∈ A') (i j : V) :
    R G z A m i j = R G z A' m i j := by
  induction m generalizing i j with
  | nil => rfl
  | cons u m ih =>
    have ih' := ih fun w hw => h w (List.mem_cons_of_mem _ hw)
    simp only [R, ih', h u List.mem_cons_self]

/-- No interaction across a cut. -/
theorem R_eq_zero {A C : Finset V} (hC : ∀ a ∈ C, a ∈ A → ∀ b ∉ C, b ∈ A → ¬ G.Adj a b)
    (m : List V) {i j : V} (hi : i ∈ C) (hj : j ∉ C) (hij : ¬ G.Adj i j)
    (h₁ : ∀ b ∉ C, b ∈ A → ¬ G.Adj i b) (h₂ : ∀ a ∈ C, a ∈ A → ¬ G.Adj a j) :
    R G z A m i j = 0 := by
  induction m generalizing i j with
  | nil => exact adjR_eq_zero hij
  | cons u m ih =>
    rw [R, ih hi hj hij h₁ h₂, zero_add]
    split_ifs with hu
    · by_cases huC : u ∈ C
      · rw [ih huC hj (h₂ u huC hu) (hC u huC hu) h₂, mul_zero]
      · rw [ih hi huC (h₁ u huC hu) h₁ fun a ha haA => hC a ha haA u huC hu, mul_zero, zero_mul]
    · rfl

/-- Across a cut whose separator is not eliminated only the edge itself contributes. -/
theorem R_eq_adj {A C X : Finset V} {i j : V} (hi : i ∈ C) (hj : j ∉ C) (hiA : i ∉ A) (hjA : j ∉ A)
    (hjX : j ∉ X) (hX : ∀ x ∈ X, x ∉ A)
    (hC : ∀ a ∈ C, ∀ b, b ∉ C → G.Adj a b → b ∈ X ∨ (a = i ∧ b = j)) (m : List V) :
    R G z A m i j = adjR G i j := by
  have key : ∀ a ∈ C, a ∈ A → ∀ b ∉ C, b ∈ A → ¬ G.Adj a b := fun a ha haA b hb hbA hab =>
    (hC a ha b hb hab).elim (fun h => hX b h hbA) fun h => hiA (h.1 ▸ haA)
  induction m with
  | nil => rfl
  | cons u m ih =>
    rw [R, ih]
    split_ifs with hu
    · by_cases huC : u ∈ C
      · have h2 : ∀ a ∈ C, a ∈ A → ¬ G.Adj a j := fun a ha haA hab =>
          (hC a ha j hj hab).elim hjX fun h => hiA (h.1 ▸ haA)
        rw [R_eq_zero key m huC hj (h2 u huC hu) (key u huC hu) h2, mul_zero, add_zero]
      · have h1 : ∀ b ∉ C, b ∈ A → ¬ G.Adj i b := fun b hb hbA hab =>
          (hC i hi b hb hab).elim (fun h => hX b h hbA) fun h => hjA (h.2 ▸ hbA)
        rw [R_eq_zero key m hi huC (h1 u huC hu) h1 fun a ha haA => key a ha haA u huC hu,
          mul_zero, zero_mul, add_zero]
    · exact add_zero _

/-- The vertices not in the list. -/
def rest (m : List V) : Finset V := univ.filter fun w => w ∉ m

theorem mem_rest {m : List V} {w : V} : w ∈ rest m ↔ w ∉ m := by simp [rest]

theorem rest_cons {u : V} {m : List V} : rest (u :: m) = (rest m).erase u := by
  ext w; simp [mem_rest]

theorem sum_rest {u : V} {m : List V} (hu : u ∉ m) (f : V → ℝ) :
    ∑ w ∈ rest m, f w = f u + ∑ w ∈ rest (u :: m), f w := by
  rw [rest_cons, add_sum_erase _ _ (mem_rest.mpr hu)]

/-- The cost of removing one eliminated vertex, together with the bound for the total weight
leaving it. -/
def Removal (G : SimpleGraph V) (z : ℝ) (q : ℕ) (m : List V) : Prop :=
  ∀ x ∈ m, ∀ A : Finset V, x ∉ A → ∑ w ∈ rest m, R G z A m x w ≤ 2 * q ∧
    ∃ γ, 0 ≤ γ ∧ γ ≤ 1 + 16 * z ^ 2 * (2 * q - ∑ w ∈ rest m, R G z A m x w) ∧
      ∀ i j, R G z (insert x A) m i j ≤ R G z A m i j + z * γ * R G z A m i x * R G z A m x j

/-- The numerical hypotheses. -/
structure Small (z : ℝ) (t q : ℕ) : Prop where
  z_nonneg : 0 ≤ z
  z_le : 16 * z * q ≤ 1
  t_lt : t + 1 ≤ q

namespace Small

variable (hz : Small z t q)
include hz

theorem q_ge : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from by have := hz.t_lt; omega)

theorem t_le : (t : ℝ) ≤ q := by exact_mod_cast (show t ≤ q from by have := hz.t_lt; omega)

theorem zt : 16 * z * t ≤ 1 :=
  (mul_le_mul_of_nonneg_left hz.t_le (by linarith [hz.z_nonneg])).trans hz.z_le

theorem z_le' : 16 * z ≤ 1 := by
  have := mul_le_mul_of_nonneg_left hz.q_ge (show 0 ≤ 16 * z by linarith [hz.z_nonneg])
  linarith [hz.z_le]

end Small

theorem Removal.gamma_le (hz : Small z t q) {m : List V} (h : Removal G z q m) {x : V} (hx : x ∈ m)
    {A : Finset V} (hxA : x ∉ A) : ∃ γ, 0 ≤ γ ∧ γ ≤ 2 ∧
      ∀ i j, R G z (insert x A) m i j ≤ R G z A m i j + z * γ * R G z A m i x * R G z A m x j := by
  obtain ⟨-, γ, h0, h1, h2⟩ := h x hx A hxA
  refine ⟨γ, h0, h1.trans ?_, h2⟩
  have hs : 0 ≤ ∑ w ∈ rest m, R G z A m x w := sum_nonneg fun _ _ => R_nonneg hz.z_nonneg _ _ _ _
  have h3 : 16 * z ^ 2 * (2 * q - ∑ w ∈ rest m, R G z A m x w) ≤ 16 * z ^ 2 * (2 * q) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h4 : 16 * z ^ 2 * (2 * q) = 2 * z * (16 * z * q) := by ring
  have h5 : 2 * z * (16 * z * q) ≤ 2 * z * 1 :=
    mul_le_mul_of_nonneg_left hz.z_le (by linarith [hz.z_nonneg])
  linarith [hz.z_le']

/-- **Pairs.** -/
theorem R_le_of_removal (hG : ¬ HasTopK2t G t) (hz : Small z t q) {m : List V}
    (h : Removal G z q m) {A : Finset V} {i j : V} (hij : i ≠ j) (hi : i ∈ m → i ∉ A)
    (hj : j ∈ m → j ∉ A) : R G z A m i j ≤ adjR G i j + 8 * z * t := by
  have hz0 := hz.z_nonneg
  have main : ∀ n, ∀ A : Finset V, A.card = n → ∀ (i j : V) (X C : Finset V), i ∉ A → j ∉ A →
      X.card ≤ t → i ∈ C → j ∉ C → j ∉ X →
      (∀ a ∈ C, ∀ b, b ∉ C → G.Adj a b → b ∈ X ∨ (a = i ∧ b = j)) →
      R G z A m i j ≤ adjR G i j + 8 * z * (X ∩ A).card := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro A hA i j X C hiA hjA hXt hiC hjC hjX hC
    rcases (X ∩ A).eq_empty_or_nonempty with he | ⟨x, hx⟩
    · rw [R_eq_adj hiC hjC hiA hjA hjX (fun x hx hxA => by
        have := mem_inter.mpr ⟨hx, hxA⟩; rw [he] at this; exact notMem_empty _ this) hC m]
      have : (0 : ℝ) ≤ 8 * z * (X ∩ A).card := by positivity
      linarith
    obtain ⟨hxX, hxA⟩ := mem_inter.mp hx
    set A' := A.erase x with hA'
    have hxA' : x ∉ A' := notMem_erase _ _
    have hins : insert x A' = A := insert_erase hxA
    have hlt : A'.card < n := hA ▸ card_erase_lt_of_mem hxA
    have hiA' : i ∉ A' := fun h => hiA (mem_of_mem_erase h)
    have hjA' : j ∉ A' := fun h => hjA (mem_of_mem_erase h)
    have hcard : ((X ∩ A).card : ℝ) = (X ∩ A').card + 1 := by
      have : X ∩ A' = (X ∩ A).erase x := by ext w; simp [hA']; tauto
      rw [this, ← card_erase_add_one hx]; push_cast; ring
    have h1 := ih _ hlt A' rfl i j X C hiA' hjA' hXt hiC hjC hjX hC
    by_cases hxm : x ∈ m
    swap
    · rw [R_congr (A' := A') fun u hu => ?_, hcard]
      · nlinarith
      · rw [hA', mem_erase]
        exact ⟨fun h => ⟨fun e => hxm (e ▸ hu), h⟩, fun h => h.2⟩
    have two : ∀ a b : V, a ≠ b → a ∉ A' → b ∉ A' → R G z A' m a b ≤ 2 := by
      intro a b hab ha hb
      obtain ⟨Y, D, hY, haD, hbD, -, hbY, -, hD⟩ := exists_pair_cut hG hab
      have := ih _ hlt A' rfl a b Y D ha hb hY.le haD hbD hbY hD
      have hc : ((Y ∩ A').card : ℝ) ≤ t := by
        exact_mod_cast (card_le_card inter_subset_left).trans hY.le
      have h3 : 8 * z * (Y ∩ A').card ≤ 8 * z * t := mul_le_mul_of_nonneg_left hc (by positivity)
      linarith [adjR_le_one (G := G) a b, hz.zt]
    obtain ⟨γ, g0, g2, hγ⟩ := h.gamma_le hz hxm hxA'
    have h2 := hγ i j
    rw [hins] at h2
    have hix : R G z A' m i x ≤ 2 := two i x (fun e => hiA (e ▸ hxA)) hiA' hxA'
    have hxj : R G z A' m x j ≤ 2 := two x j (fun e => hjA (e ▸ hxA)) hxA' hjA'
    have h3 : z * γ * R G z A' m i x * R G z A' m x j ≤ z * 2 * 2 * 2 := by
      have p1 := R_nonneg (G := G) hz0 A' m i x
      have p2 := R_nonneg (G := G) hz0 A' m x j
      gcongr
    rw [hcard]
    linarith
  obtain ⟨X, C, hX, hiC, hjC, -, hjX, -, hC⟩ := exists_pair_cut hG hij
  have hm := main _ (A.filter (· ∈ m)) rfl i j X C (fun h => hi (mem_filter.mp h).2 (mem_filter.mp h).1)
    (fun h => hj (mem_filter.mp h).2 (mem_filter.mp h).1) hX.le hiC hjC hjX hC
  rw [R_congr (A' := A) fun u hu => by simp [hu]] at hm
  have hc : ((X ∩ A.filter (· ∈ m)).card : ℝ) ≤ t := by
    exact_mod_cast (card_le_card inter_subset_left).trans hX.le
  have h3 := mul_le_mul_of_nonneg_left hc (show 0 ≤ 8 * z by positivity)
  linarith

/-- **The outgoing weight** of the vertex `v` eliminated after `m`. -/
theorem fwd_of_removal (hG : ¬ HasTopK2t G t) (hz : Small z t q) {m : List V} (h : Removal G z q m)
    {v : V} (hv : v ∉ m) {K : Finset V} (hvK : v ∈ K) (hK : ∀ w ∈ K, w = v ∨ w ∈ m)
    (hN : (nbd G K).card ≤ q) (A : Finset V) :
    ∑ w ∈ rest (v :: m), (R G z A m v w - adjR G v w) ≤ 8 * z * q * (t + q) ∧
      ∑ w ∈ rest (v :: m), adjR G v w ≤ q := by
  have hz0 := hz.z_nonneg
  have hNq : ((nbd G K).card : ℝ) ≤ q := by exact_mod_cast hN
  have hout : ∀ w ∈ rest (v :: m), w ∉ K := fun w hw hwK =>
    mem_rest.mp hw (List.mem_cons.mpr (hK w hwK))
  constructor
  swap
  · calc ∑ w ∈ rest (v :: m), adjR G v w
        ≤ ∑ w ∈ rest (v :: m), if w ∈ nbd G K then (1 : ℝ) else 0 := by
          refine sum_le_sum fun w hw => ?_
          split_ifs with h
          · exact adjR_le_one _ _
          · exact (adjR_eq_zero fun hvw => h (mem_nbd.mpr ⟨hout w hw, v, hvK, hvw⟩)).le
      _ ≤ ∑ w : V, if w ∈ nbd G K then (1 : ℝ) else 0 :=
          sum_le_univ_sum_of_nonneg fun w => by split_ifs <;> norm_num
      _ = (nbd G K).card := by simp
      _ ≤ q := hNq
  have main : ∀ n, ∀ A : Finset V, A.card = n → v ∉ A →
      ∑ w ∈ rest (v :: m), (R G z A m v w - adjR G v w)
        ≤ 8 * z * t * q + 8 * z * q * (nbd G K ∩ A).card := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro A hA hvA
    rcases (nbd G K ∩ A).eq_empty_or_nonempty with he | ⟨x, hx⟩
    · have hNA : ∀ x ∈ nbd G K, x ∉ A := fun x hx hxA => by
        have := mem_inter.mpr ⟨hx, hxA⟩; rw [he] at this; exact notMem_empty _ this
      rw [he, card_empty, Nat.cast_zero, mul_zero, add_zero]
      calc ∑ w ∈ rest (v :: m), (R G z A m v w - adjR G v w)
          ≤ ∑ w ∈ rest (v :: m), if w ∈ nbd G K then 8 * z * t else 0 := by
            refine sum_le_sum fun w hw => ?_
            have hwm : w ≠ v ∧ w ∉ m := by simpa [not_or] using mem_rest.mp hw
            split_ifs with hwN
            · have := R_le_of_removal hG hz h (A := A) hwm.1.symm (fun h => absurd h hv)
                (fun h => absurd h hwm.2)
              linarith
            · have hwK := hout w hw
              rw [R_eq_zero (C := K) (fun a ha _ b hb hbA hab => hNA b (mem_nbd.mpr ⟨hb, a, ha, hab⟩) hbA)
                m hvK hwK (fun hab => hwN (mem_nbd.mpr ⟨hwK, v, hvK, hab⟩))
                (fun b hb hbA hab => hNA b (mem_nbd.mpr ⟨hb, v, hvK, hab⟩) hbA)
                (fun a ha _ hab => hwN (mem_nbd.mpr ⟨hwK, a, ha, hab⟩))]
              linarith [adjR_nonneg (G := G) v w]
        _ ≤ ∑ w : V, if w ∈ nbd G K then 8 * z * t else 0 :=
            sum_le_univ_sum_of_nonneg fun w => by split_ifs <;> positivity
        _ = (nbd G K).card * (8 * z * t) := by simp
        _ ≤ q * (8 * z * t) := mul_le_mul_of_nonneg_right hNq (by positivity)
        _ = 8 * z * t * q := by ring
    obtain ⟨hxN, hxA⟩ := mem_inter.mp hx
    set A' := A.erase x with hA'
    have hxA' : x ∉ A' := notMem_erase _ _
    have hins : insert x A' = A := insert_erase hxA
    have hvA' : v ∉ A' := fun h => hvA (mem_of_mem_erase h)
    have hcard : ((nbd G K ∩ A).card : ℝ) = (nbd G K ∩ A').card + 1 := by
      have : nbd G K ∩ A' = (nbd G K ∩ A).erase x := by ext w; simp [hA']; tauto
      rw [this, ← card_erase_add_one hx]; push_cast; ring
    have h1 := ih _ (hA ▸ card_erase_lt_of_mem hxA) A' rfl hvA'
    by_cases hxm : x ∈ m
    swap
    · have : ∀ w, R G z A m v w = R G z A' m v w := fun w => R_congr (fun u hu => by
        rw [hA', mem_erase]
        exact ⟨fun h => ⟨fun e => hxm (e ▸ hu), h⟩, fun h => h.2⟩) _ _
      simp only [this]
      have : 0 ≤ 8 * z * q := by positivity
      rw [hcard]; linarith
    obtain ⟨γ, g0, g2, hγ⟩ := h.gamma_le hz hxm hxA'
    have hvx : R G z A' m v x ≤ 2 := by
      have := R_le_of_removal hG hz h (A := A') (i := v) (j := x) (fun e => hvA (e ▸ hxA))
        (fun h => absurd h hv) (fun _ => hxA')
      linarith [adjR_le_one (G := G) v x, hz.zt]
    have hs0 : 0 ≤ ∑ w ∈ rest (v :: m), R G z A' m x w :=
      sum_nonneg fun _ _ => R_nonneg hz0 _ _ _ _
    have hs : ∑ w ∈ rest (v :: m), R G z A' m x w ≤ 2 * q := by
      have := (h x hxm A' hxA').1
      rw [sum_rest hv] at this
      linarith [R_nonneg (G := G) hz0 A' m x v]
    have hp := R_nonneg (G := G) hz0 A' m v x
    calc ∑ w ∈ rest (v :: m), (R G z A m v w - adjR G v w)
        ≤ ∑ w ∈ rest (v :: m), ((R G z A' m v w - adjR G v w)
            + z * γ * R G z A' m v x * R G z A' m x w) := by
          refine sum_le_sum fun w _ => ?_
          have := hγ v w
          rw [hins] at this
          linarith
      _ = ∑ w ∈ rest (v :: m), (R G z A' m v w - adjR G v w)
            + z * γ * R G z A' m v x * ∑ w ∈ rest (v :: m), R G z A' m x w := by
          rw [sum_add_distrib, mul_sum]
      _ ≤ (8 * z * t * q + 8 * z * q * (nbd G K ∩ A').card) + z * 2 * 2 * (2 * q) := by
          gcongr
      _ = 8 * z * t * q + 8 * z * q * (nbd G K ∩ A).card := by rw [hcard]; ring
  have hm := main _ (A.erase v) rfl (notMem_erase _ _)
  have hcong : ∀ w, R G z (A.erase v) m v w = R G z A m v w := fun w => R_congr (fun u hu => by
    rw [mem_erase]; exact ⟨fun h => h.2, fun h => ⟨fun e => hv (e ▸ hu), h⟩⟩) _ _
  simp only [hcong] at hm
  have hc : ((nbd G K ∩ A.erase v).card : ℝ) ≤ q :=
    (by exact_mod_cast card_le_card inter_subset_left : _ ≤ ((nbd G K).card : ℝ)).trans hNq
  have h3 := mul_le_mul_of_nonneg_left hc (show 0 ≤ 8 * z * q by positivity)
  linarith

/-- One more vertex. -/
theorem Removal.cons (hG : ¬ HasTopK2t G t) (hz : Small z t q) {m : List V} (h : Removal G z q m)
    {v : V} (hv : v ∉ m)
    (hF : ∀ A : Finset V, ∑ w ∈ rest (v :: m), R G z A m v w ≤ 2 * q) : Removal G z q (v :: m) := by
  have hz0 := hz.z_nonneg
  intro x hx A hxA
  rcases eq_or_ne x v with rfl | hxv
  · have e1 : ∀ i j, R G z A (x :: m) i j = R G z A m i j := fun i j => by
      rw [R, ite_eq_right hxA, add_zero]
    have e2 : ∀ i j, R G z (insert x A) m i j = R G z A m i j := R_congr fun u hu => by
      rw [mem_insert]; exact ⟨fun h => h.resolve_left fun e => hv (e ▸ hu), Or.inr⟩
    simp only [e1]
    refine ⟨hF A, 1, zero_le_one, ?_, fun i j => ?_⟩
    · have := hF A
      have : 0 ≤ 16 * z ^ 2 * (2 * q - ∑ w ∈ rest (x :: m), R G z A m x w) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    · rw [R, ite_eq_left (mem_insert_self _ _), e2, e2, e2, mul_one]
  have hxm : x ∈ m := (List.mem_cons.mp hx).resolve_left hxv
  obtain ⟨hT, γ, g0, g1, hγ⟩ := h x hxm A hxA
  have g2 : γ ≤ 2 := by
    have hs : 0 ≤ ∑ w ∈ rest m, R G z A m x w := sum_nonneg fun _ _ => R_nonneg hz0 _ _ _ _
    have h3 : 16 * z ^ 2 * (2 * q - ∑ w ∈ rest m, R G z A m x w) ≤ 16 * z ^ 2 * (2 * q) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h4 : 16 * z ^ 2 * (2 * q) = 2 * z * (16 * z * q) := by ring
    have h5 : 2 * z * (16 * z * q) ≤ 2 * z * 1 :=
      mul_le_mul_of_nonneg_left hz.z_le (by linarith)
    linarith [hz.z_le']
  set g := R G z A m x v with hg
  have hg0 : 0 ≤ g := R_nonneg hz0 _ _ _ _
  rw [sum_rest hv] at hT g1
  by_cases hvA : v ∈ A
  · have hvA' : v ∈ insert x A := mem_insert_of_mem hvA
    have hg2 : g ≤ 2 := by
      have := R_le_of_removal hG hz h (A := A) hxv (fun _ => hxA) (fun h => absurd h hv)
      linarith [adjR_le_one (G := G) x v, hz.zt]
    have hsum : ∑ w ∈ rest (v :: m), R G z A (v :: m) x w
        ≤ ∑ w ∈ rest (v :: m), R G z A m x w + g / 2 := by
      have : ∀ w, R G z A (v :: m) x w = R G z A m x w + z * g * R G z A m v w := fun w => by
        rw [R, ite_eq_left hvA]
      simp only [this, sum_add_distrib, ← mul_sum]
      have h1 := mul_le_mul_of_nonneg_left (hF A) (show 0 ≤ z * g by positivity)
      have h2 := mul_le_mul_of_nonneg_right hz.z_le hg0
      nlinarith
    refine ⟨by linarith, γ + z ^ 2 * γ ^ 2 * g ^ 2, by positivity, ?_, fun i j => ?_⟩
    · have a1 : γ ^ 2 * g ^ 2 ≤ 8 * g := by
        have b1 : γ ^ 2 ≤ 4 := by nlinarith
        have b2 : g ^ 2 ≤ 2 * g := by nlinarith
        calc γ ^ 2 * g ^ 2 ≤ 4 * (2 * g) := by gcongr
          _ = 8 * g := by ring
      have a2 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ z ^ 2 by positivity)
      have a3 := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 16 * z ^ 2 by positivity)
      nlinarith
    · rw [R, ite_eq_left hvA', R, ite_eq_left hvA, R, ite_eq_left hvA, R, ite_eq_left hvA]
      have h1 := hγ i j
      have h2 := hγ i v
      have h3 := hγ v j
      rw [R_comm A m v x] at h3 ⊢
      rw [← hg] at h2 h3 ⊢
      set a := R G z A m i j
      have hb0 : 0 ≤ R G z A m i x := R_nonneg hz0 _ _ _ _
      have hd0 : 0 ≤ R G z A m x j := R_nonneg hz0 _ _ _ _
      have he0 : 0 ≤ R G z A m i v := R_nonneg hz0 _ _ _ _
      have hf0 : 0 ≤ R G z A m v j := R_nonneg hz0 _ _ _ _
      have k1 : 0 ≤ R G z (insert x A) m v j := R_nonneg hz0 _ _ _ _
      set b := R G z A m i x
      set d := R G z A m x j
      set e := R G z A m i v
      set f := R G z A m v j
      have h4 : z * R G z (insert x A) m i v * R G z (insert x A) m v j
          ≤ z * (e + z * γ * b * g) * (f + z * γ * g * d) := by
        gcongr
      have h5 : 0 ≤ z ^ 2 * (z ^ 2 * γ ^ 2 * g ^ 2) * b * g * f
          + z ^ 2 * (z ^ 2 * γ ^ 2 * g ^ 2) * e * g * d
          + z ^ 3 * (γ + z ^ 2 * γ ^ 2 * g ^ 2) * e * g ^ 2 * f := by positivity
      nlinarith
  · have hvA' : v ∉ insert x A := by
      rw [mem_insert, not_or]; exact ⟨hxv.symm, hvA⟩
    have e1 : ∀ i j, R G z A (v :: m) i j = R G z A m i j := fun i j => by
      rw [R, ite_eq_right hvA, add_zero]
    have e2 : ∀ i j, R G z (insert x A) (v :: m) i j = R G z (insert x A) m i j := fun i j => by
      rw [R, ite_eq_right hvA', add_zero]
    simp only [e1, e2]
    refine ⟨by linarith, γ, g0, g1.trans ?_, hγ⟩
    have := mul_nonneg (show 0 ≤ 16 * z ^ 2 by positivity) hg0
    linarith

theorem removal_of_cellList (hG : ¬ HasTopK2t G t) (hz : Small z t q) :
    ∀ m : List V, m.Nodup → CellList G q m → Removal G z q m
  | [], _, _ => fun x hx => absurd hx List.not_mem_nil
  | v :: m, hn, ⟨hc, K, hvK, hK, hN⟩ => by
    obtain ⟨hv, hn⟩ := List.nodup_cons.mp hn
    have h := removal_of_cellList hG hz m hn hc
    refine h.cons hG hz hv fun A => ?_
    obtain ⟨h1, h2⟩ := fwd_of_removal hG hz h hv hvK hK hN A
    rw [sum_sub_distrib] at h1
    have h3 := mul_le_mul_of_nonneg_right hz.z_le (Nat.cast_nonneg (α := ℝ) q)
    have h4 := mul_le_mul_of_nonneg_right hz.zt (Nat.cast_nonneg (α := ℝ) q)
    linarith

/-- **The bound for a pair**, independent of the number of eliminated vertices. -/
theorem R_le (hG : ¬ HasTopK2t G t) (hz : Small z t q) {m : List V} (hn : m.Nodup)
    (hc : CellList G q m) {i j : V} (hij : i ≠ j) (hi : i ∉ m) (hj : j ∉ m) :
    R G z univ m i j ≤ adjR G i j + 8 * z * t :=
  R_le_of_removal hG hz (removal_of_cellList hG hz m hn hc) hij (fun h => absurd h hi)
    fun h => absurd h hj

/-- **The bound for the outgoing weight.** -/
theorem fwd_le (hG : ¬ HasTopK2t G t) (hz : Small z t q) {v : V} {m : List V} (hn : (v :: m).Nodup)
    (hc : CellList G q (v :: m)) :
    ∑ w ∈ rest (v :: m), (R G z univ m v w - adjR G v w) ≤ 8 * z * q * (t + q) ∧
      ∑ w ∈ rest (v :: m), adjR G v w ≤ q := by
  obtain ⟨hc, K, hvK, hK, hN⟩ := hc
  obtain ⟨hv, hn⟩ := List.nodup_cons.mp hn
  exact fwd_of_removal hG hz (removal_of_cellList hG hz m hn hc) hv hvK hK hN univ

end Outerplanar.Wecc.Dichotomy
