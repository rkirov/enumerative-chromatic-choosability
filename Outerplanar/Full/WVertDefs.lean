/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.Weak

/-!
# The vertex marginal `20/9` of W: the check (milestone M8)

`WSq.vert` (`Outerplanar/Full/Weak.lean`) gives the vertex marginal of W in `M_step`: the squared
product of the half row sums is at least `3`. The analytic tail of component C9 of
`ai_research_notes/OUTERPLANAR_FULL_3ECC_2026-11-28.md` needs the note's sharper bound (component
C7.1): the product of the half row sums is at least `20/9`, i.e. the squared product of the row sums
of a W-square output is at least `230400 · A₁⁶ = (6³ · 20/9)² · A₁⁶`.

* `VertCheck20` — the integer Gibbs certificate of `VertCheck` with the constant `230400`;
* `wsum_vert20_dom`, `wsum_vert20_cert` — what the bare bound `∏ vcnt ≥ 480` and a certificate give.

The automaton proof is agy's (2026-11-28 interactive session). Formal statements new to this
project; formalized by Claude.
-/

namespace Outerplanar.Full

open Finset

/-- **A certificate of the vertex marginal `20/9`** at the root end. -/
def VertCheck20 (c : SqCode) (r : ℕ) (L : List (List ℕ)) : Prop :=
  0 < r ∧ (∀ i : Fin 3, ∑ y : Fin 6, tbl L i y = 2 * r) ∧
    (∀ y : Fin 6, ∑ i : Fin 3, tbl L i y = r) ∧
    (∏ i : Fin 3, ∏ y : Fin 6, tbl L i y ^ tbl L i y) * 230400 ^ r
      ≤ (2 * r) ^ (2 * r * 3) * (∏ i : Fin 3, ∏ y : Fin 6, vertT c i y ^ tbl L i y) * 3 ^ r

instance (c : SqCode) (r : ℕ) (L : List (List ℕ)) : Decidable (VertCheck20 c r L) := by
  unfold VertCheck20; infer_instance

theorem wsum_vert20_dom {c : SqCode} (hd : 480 ≤ ∏ a, vcnt c a) {X : Fin 3 → Fin 3 → ℝ}
    {A1 : ℝ} (hA1 : 0 ≤ A1) (hX0 : ∀ s t, 0 ≤ X s t) (hX : DomIdx (diagP c.d1) X A1) :
    480 * A1 ^ 3 ≤ ∏ a, vsum c X a := by
  have hd' : (480 : ℝ) ≤ ∏ a, (vcnt c a : ℝ) := by exact_mod_cast hd
  have hle : ∏ a, A1 * (vcnt c a : ℝ) ≤ ∏ a, vsum c X a :=
    prod_le_prod₀ (fun a _ => mul_nonneg hA1 (Nat.cast_nonneg _)) fun a _ =>
      vsum_ge_dom hA1 hX0 hX a
  have e : ∏ a, A1 * (vcnt c a : ℝ) = A1 ^ 3 * ∏ a, (vcnt c a : ℝ) := by
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  calc 480 * A1 ^ 3 ≤ A1 ^ 3 * ∏ a, (vcnt c a : ℝ) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hd' (pow_nonneg hA1 3)
    _ = _ := e.symm
    _ ≤ _ := hle

/-- **A Gibbs certificate gives the vertex marginal `20/9`** for an S(3) middle side. -/
theorem wsum_vert20_cert {c : SqCode} {r : ℕ} {L : List (List ℕ)} (h : VertCheck20 c r L)
    {X : Fin 3 → Fin 3 → ℝ} {A1 : ℝ} (hA1 : 0 ≤ A1) (hX0 : ∀ s t, 0 ≤ X s t)
    (hX : HexBIdx (diagP c.d1) X A1 3) : 480 * A1 ^ 3 ≤ ∏ a, vsum c X a := by
  obtain ⟨hr, hrow, hcol, hnum⟩ := h
  set f : Fin 3 → Fin 6 → ℕ := fun i y => tbl L i y
  have key := gibbs_pow (fun a => vsum c X a) (fun y => X (offPair y).1 (offPair y).2)
    (fun y => hX0 _ _) (vertT c) f
    (fun a => by
      calc ∑ y, (vertT c a y : ℝ) * X (offPair y).1 (offPair y).2
          = ∑ y, ∑ b, (if c.E a b = true then 0 else (nbd c.d0 a (offPair y).1 : ℝ)
              * X (offPair y).1 (offPair y).2 * (nbd c.d2 (offPair y).2 b : ℝ)) := by
            refine sum_congr rfl fun y _ => ?_
            simp only [vertT, Nat.cast_mul, Nat.cast_sum, mul_sum, sum_mul]
            refine sum_congr rfl fun b _ => ?_
            split_ifs <;> push_cast <;> ring
        _ = ∑ b, ∑ y, (if c.E a b = true then 0 else (nbd c.d0 a (offPair y).1 : ℝ)
              * X (offPair y).1 (offPair y).2 * (nbd c.d2 (offPair y).2 b : ℝ)) := sum_comm
        _ ≤ vsum c X a := by
            refine sum_le_sum fun b _ => ?_
            split_ifs
            · simp
            · exact sum_off_le (fun s t => (nbd c.d0 a s : ℝ) * X s t * (nbd c.d2 t b : ℝ))
                fun s t => by have := hX0 s t; positivity)
    (2 * r) hrow ((3 * A1 ^ 6) ^ r) ((230400 * A1 ^ 6) ^ r)
    (by
      rw [prod_col f r hcol]
      exact pow_le_pow_left₀ (by positivity) (hexB_id hX) r)
    (by
      have hc := (Nat.cast_le (α := ℝ)).mpr hnum
      push_cast at hc
      have hA : (0 : ℝ) ≤ (A1 ^ 6) ^ r := by positivity
      have := mul_le_mul_of_nonneg_right hc hA
      rw [Fintype.card_fin]
      convert this using 1 <;> push_cast <;> ring)
  have key' : ((480 * A1 ^ 3) ^ 2) ^ r ≤ ((∏ a, vsum c X a) ^ 2) ^ r := by
    rw [show (480 * A1 ^ 3) ^ 2 = 230400 * A1 ^ 6 by ring, ← pow_mul]; exact key
  have h2 := (pow_le_pow_iff_left₀ (by positivity) (by positivity) hr.ne').mp key'
  exact (pow_le_pow_iff_left₀ (by positivity)
    (prod_nonneg fun a _ => vsum_nonneg hX0 a) (by norm_num : (2 : ℕ) ≠ 0)).mp h2

end Outerplanar.Full
