/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.WVertData

/-!
# The vertex marginal `20/9` of W (milestone M8)

**`WSq.vert20`** — for a profile `F` in W on the lists `S`, `T`, the product over `S` of the half
row sums `rowM T F A` is at least `20/9` (component C7.1 of
`ai_research_notes/OUTERPLANAR_FULL_3ECC_2026-11-28.md`; `WSq.vert` only records the weaker
`M_step` bound). **`WSq.colVert20`** — the same at the other end, by `WSq.swap`. Both ends are
what the analytic tail of component C9 uses.

The automaton proof is agy's (2026-11-28 interactive session). Formal statements new to this
project; formalized by Claude.
-/

namespace Outerplanar.Full

open Finset

variable {S T : Finset ℕ} {F : ℕ → ℕ → ℝ} {A : ℝ}

/-- **The vertex marginal of W is at least `20/9`.** -/
theorem WSq.vert20 (h : WSq S T F A) (hA : 0 < A) : 20 / 9 ≤ ∏ c ∈ S, rowM T F A c := by
  obtain ⟨c, L0, L1, α, γ0, γ1, β, E1, A1, hc, hS, hT, hα, hβ, hαm, hβm, hE, hγ0, hγ1, hm0, hm1,
    hp, hA1, hE10, hmid, hF⟩ := h
  set X : Fin 3 → Fin 3 → ℝ := fun s t => E1 (γ0 s) (γ1 t)
  have hX0 : ∀ s t, 0 ≤ X s t := fun s t => hE10 _ _
  obtain ⟨r, L, hd, hvc⟩ := v20_all c hc
  have hv : 480 * A1 ^ 3 ≤ ∏ a, vsum c X a := by
    rcases WSq.middle hγ0 hγ1 hm0 hm1 hp hmid with hX | hX
    · exact wsum_vert20_dom hd hA1.le hX0 hX
    · exact wsum_vert20_cert hvc hA1.le hX0 hX
  rw [← image_enum hS hα hαm, prod_image fun x _ y _ e => hα e]
  have hrow : ∀ a, vsum c X a / (6 * A1) ≤ rowM T F A (α a) := by
    intro a
    rw [rowM_enum hT hβ hβm, hE]
    have hle : A / (3 * A1) * vsum c X a
        ≤ ∑ b, if c.E a b = true then 0 else F (α a) (β b) := by
      unfold vsum
      rw [mul_sum]
      refine sum_le_sum fun b _ => ?_
      split_ifs with hb
      · simp
      · exact hF a b (by simpa using hb)
    rw [le_div_iff₀ (by positivity)]
    calc vsum c X a / (6 * A1) * (2 * A) = A / (3 * A1) * vsum c X a := by
          field_simp; ring
      _ ≤ _ := hle
  have h0 : ∀ a, 0 ≤ vsum c X a / (6 * A1) := fun a =>
    div_nonneg (vsum_nonneg hX0 a) (by positivity)
  have hprod : ∏ a, vsum c X a / (6 * A1) ≤ ∏ a, rowM T F A (α a) :=
    prod_le_prod₀ (fun a _ => h0 a) fun a _ => hrow a
  have e : ∏ a, vsum c X a / (6 * A1) = (∏ a, vsum c X a) / (6 * A1) ^ 3 := by
    rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
  refine le_trans ?_ hprod
  rw [e, le_div_iff₀ (by positivity)]
  calc 20 / 9 * (6 * A1) ^ 3 = 480 * A1 ^ 3 := by ring
    _ ≤ _ := hv

/-- **The vertex marginal of W at its second end.** -/
theorem WSq.colVert20 (h : WSq S T F A) (hA : 0 < A) :
    20 / 9 ≤ ∏ d ∈ T, rowM S (fun d c => F c d) A d :=
  h.swap.vert20 hA

end Outerplanar.Full
