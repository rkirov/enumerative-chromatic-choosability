/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.WeakData

/-!
# The transient state W (milestone M3)

**`WSq S T F A`** — the profile `F` on the lists `S`, `T` dominates the output of a W-square: a square
`u, x₀, x₁, v` in normal form whose code is one of the twenty-four codes of W (`wCodes`), with its
two outer sides at their D1 minimum and its middle side `x₀ x₁` dominant (W_bare of the research
note) or in S(3) (W_1L). Only the middle side is real: the lists of the middle edge, `L0` and `L1`,
and its profile `E1` with constant `A1`. The outer sides enter through their minima `nbd`.

**`wSq_spec : WeakSpec WSq`** — everything the automaton uses of W outside single faces:

* upward closure, scaling, and transposition (a W-square read backwards, `SqCode.rev`;
  `wCodes_rev`);
* the six-family bound `200/81` (`WSq.hex`), from `1800 = 3⁶ · 200/81` for the bare output and
  from integer Gibbs certificates for an S(3) middle side;
* the vertex marginal (`WSq.vert`): the squared product of the half row sums is at least `3`,
  from `139968 = 3 · 6⁶`, i.e. `∏ ½ row ≥ √3` (the note's C7.1 claims `20/9`).

The automaton proof and the state W are agy's (2026-11-28 interactive session,
`ai_research_notes/OUTERPLANAR_FULL_3ECC_2026-11-28.md`). The restriction of W to the squares that
really fail is the referee's (`coord/tasks/R10-ref-squares/REPORT.md`). Formal statements new to
this project; formalized by Claude.
-/

namespace Outerplanar.Full

open Finset

/-- **The state W**: domination of the output of a W-square. -/
def WSq (S T : Finset ℕ) (F : ℕ → ℕ → ℝ) (A : ℝ) : Prop :=
  ∃ (c : SqCode) (L0 L1 : Finset ℕ) (α γ0 γ1 β : Fin 3 → ℕ) (E1 : ℕ → ℕ → ℝ) (A1 : ℝ),
    c ∈ wCodes ∧ S.card = 3 ∧ T.card = 3 ∧ Function.Injective α ∧ Function.Injective β ∧
    (∀ a, α a ∈ S) ∧ (∀ b, β b ∈ T) ∧ eqPat α β = c.E ∧
    Function.Injective γ0 ∧ Function.Injective γ1 ∧ (∀ s, γ0 s ∈ L0) ∧ (∀ t, γ1 t ∈ L1) ∧
    eqPat γ0 γ1 = diagP c.d1 ∧ 0 < A1 ∧ (∀ x y, 0 ≤ E1 x y) ∧
    (Dominant L0 L1 E1 A1 ∨ HexB L0 L1 E1 A1 3) ∧
    ∀ a b, c.E a b = false →
      A / (3 * A1) * wsum c (fun s t => E1 (γ0 s) (γ1 t)) a b ≤ F (α a) (β b)

variable {S T : Finset ℕ} {F F' : ℕ → ℕ → ℝ} {A : ℝ}

theorem exists_entry {c : SqCode} (hc : c ∈ wCodes) : ∃ e ∈ wData, e.code = c := by
  rw [← wData_codes] at hc
  exact List.mem_map.mp hc

/-- The two bounds of a W code with its middle side in index form. -/
theorem wcode_bounds {c : SqCode} (hc : c ∈ wCodes) {X : Fin 3 → Fin 3 → ℝ} {A1 : ℝ}
    (hA1 : 0 ≤ A1) (hX0 : ∀ s t, 0 ≤ X s t)
    (hX : DomIdx (diagP c.d1) X A1 ∨ HexBIdx (diagP c.d1) X A1 3) :
    (∀ σ, Compat σ c.E → 1800 * A1 ^ 6 ≤ ∏ k, wsum c X (gp σ k).1 (gp σ k).2) ∧
      139968 * A1 ^ 6 ≤ (∏ a, vsum c X a) ^ 2 := by
  obtain ⟨e, he, rfl⟩ := exists_entry hc
  obtain ⟨hhex, hdv, hvc⟩ := wData_ok e he
  refine ⟨fun σ hσ => ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := exists_perms6 σ hσ.1
    obtain ⟨hd, hcert⟩ := hhex j hσ
    rcases hX with hX | hX
    · exact wsum_hex_dom hd hA1 hX0 hX
    · exact wsum_hex_cert hcert hA1 hX0 hX
  · rcases hX with hX | hX
    · exact wsum_vert_dom hdv hA1 hX0 hX
    · exact wsum_vert_cert hvc hA1 hX0 hX

theorem compat_cell {σ : Fin 3 → Fin 3} {E : BMat} (hσ : Compat σ E) (k : Fin 6) :
    E (gp σ k).1 (gp σ k).2 = false := by
  cases h : E (gp σ k).1 (gp σ k).2
  · rfl
  · exact absurd (hσ.1 (hσ.2 _ _ h)) (offPair_ne k)

/-- The middle side in index form. -/
theorem WSq.middle {c : SqCode} {L0 L1 : Finset ℕ} {γ0 γ1 : Fin 3 → ℕ} {E1 : ℕ → ℕ → ℝ}
    {A1 : ℝ} (hγ0 : Function.Injective γ0) (hγ1 : Function.Injective γ1)
    (hm0 : ∀ s, γ0 s ∈ L0) (hm1 : ∀ t, γ1 t ∈ L1) (hp : eqPat γ0 γ1 = diagP c.d1)
    (h : Dominant L0 L1 E1 A1 ∨ HexB L0 L1 E1 A1 3) :
    DomIdx (diagP c.d1) (fun s t => E1 (γ0 s) (γ1 t)) A1 ∨
      HexBIdx (diagP c.d1) (fun s t => E1 (γ0 s) (γ1 t)) A1 3 := by
  rcases h with h | h
  · left; rw [← hp]; exact Dominant.idx h hm0 hm1
  · right; rw [← hp]; exact HexB.idx h hγ0 hγ1 hm0 hm1

/-- **W has the six-family bound `200/81`.** -/
theorem WSq.hex (h : WSq S T F A) (hA : 0 ≤ A) : HexB S T F A (200 / 81) := by
  obtain ⟨c, L0, L1, α, γ0, γ1, β, E1, A1, hc, hS, hT, hα, hβ, hαm, hβm, hE, hγ0, hγ1, hm0, hm1,
    hp, hA1, hE10, hmid, hF⟩ := h
  have hX0 : ∀ s t, 0 ≤ E1 (γ0 s) (γ1 t) := fun s t => hE10 _ _
  obtain ⟨hhex, -⟩ := wcode_bounds hc hA1.le hX0 (WSq.middle hγ0 hγ1 hm0 hm1 hp hmid)
  refine hexB_of_idx hS hT hα hβ hαm hβm fun σ hσ => ?_
  rw [hE] at hσ
  have hcell : ∀ k, A / (3 * A1) * wsum c (fun s t => E1 (γ0 s) (γ1 t)) (gp σ k).1 (gp σ k).2
      ≤ F (α (gp σ k).1) (β (gp σ k).2) := fun k => hF _ _ (compat_cell hσ k)
  have hk0 : 0 ≤ A / (3 * A1) := div_nonneg hA (by positivity)
  have hw0 : ∀ k, 0 ≤ A / (3 * A1) * wsum c (fun s t => E1 (γ0 s) (γ1 t)) (gp σ k).1 (gp σ k).2 :=
    fun k => mul_nonneg hk0 (wsum_nonneg hX0 _ _)
  calc 200 / 81 * A ^ 6 = (A / (3 * A1)) ^ 6 * (1800 * A1 ^ 6) := by
        field_simp; ring
    _ ≤ (A / (3 * A1)) ^ 6 * ∏ k, wsum c (fun s t => E1 (γ0 s) (γ1 t)) (gp σ k).1 (gp σ k).2 :=
        mul_le_mul_of_nonneg_left (hhex σ hσ) (pow_nonneg hk0 6)
    _ = ∏ k, A / (3 * A1) * wsum c (fun s t => E1 (γ0 s) (γ1 t)) (gp σ k).1 (gp σ k).2 := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    _ ≤ _ := prod_le_prod₀ (fun k _ => hw0 k) fun k _ => hcell k

/-- **The vertex marginal of W is in `M_step`.** -/
theorem WSq.vert (h : WSq S T F A) (hA : 0 < A) : MStep S (rowM T F A) := by
  obtain ⟨c, L0, L1, α, γ0, γ1, β, E1, A1, hc, hS, hT, hα, hβ, hαm, hβm, hE, hγ0, hγ1, hm0, hm1,
    hp, hA1, hE10, hmid, hF⟩ := h
  set X : Fin 3 → Fin 3 → ℝ := fun s t => E1 (γ0 s) (γ1 t)
  have hX0 : ∀ s t, 0 ≤ X s t := fun s t => hE10 _ _
  obtain ⟨-, hv⟩ := wcode_bounds hc hA1.le hX0 (WSq.middle hγ0 hγ1 hm0 hm1 hp hmid)
  right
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
  have e : (∏ a, vsum c X a / (6 * A1)) ^ 2 = (∏ a, vsum c X a) ^ 2 / (6 * A1) ^ 6 := by
    rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, div_pow, ← pow_mul]
  have h3 : 3 ≤ (∏ a, vsum c X a / (6 * A1)) ^ 2 := by
    rw [e, le_div_iff₀ (by positivity)]
    calc 3 * (6 * A1) ^ 6 = 139968 * A1 ^ 6 := by ring
      _ ≤ _ := hv
  exact h3.trans (pow_le_pow_left₀ (prod_nonneg fun a _ => h0 a) hprod 2)

theorem WSq.mono (h : WSq S T F A) (hle : ∀ c ∈ S, ∀ d ∈ T, c ≠ d → F c d ≤ F' c d) :
    WSq S T F' A := by
  obtain ⟨c, L0, L1, α, γ0, γ1, β, E1, A1, hc, hS, hT, hα, hβ, hαm, hβm, hE, hγ0, hγ1, hm0, hm1,
    hp, hA1, hE10, hmid, hF⟩ := h
  refine ⟨c, L0, L1, α, γ0, γ1, β, E1, A1, hc, hS, hT, hα, hβ, hαm, hβm, hE, hγ0, hγ1, hm0, hm1,
    hp, hA1, hE10, hmid, fun a b hab => (hF a b hab).trans (hle _ (hαm a) _ (hβm b) ?_)⟩
  rw [← hE] at hab
  exact eqPat_false.mp hab

theorem WSq.smul {k : ℝ} (hk : 0 < k) (h : WSq S T F A) :
    WSq S T (fun c d => k * F c d) (k * A) := by
  obtain ⟨c, L0, L1, α, γ0, γ1, β, E1, A1, hc, hS, hT, hα, hβ, hαm, hβm, hE, hγ0, hγ1, hm0, hm1,
    hp, hA1, hE10, hmid, hF⟩ := h
  refine ⟨c, L0, L1, α, γ0, γ1, β, E1, A1, hc, hS, hT, hα, hβ, hαm, hβm, hE, hγ0, hγ1, hm0, hm1,
    hp, hA1, hE10, hmid, fun a b hab => ?_⟩
  have := mul_le_mul_of_nonneg_left (hF a b hab) hk.le
  calc k * A / (3 * A1) * wsum c (fun s t => E1 (γ0 s) (γ1 t)) a b
      = k * (A / (3 * A1) * wsum c (fun s t => E1 (γ0 s) (γ1 t)) a b) := by ring
    _ ≤ _ := this

/-- A W-square read backwards. -/
theorem wsum_rev (c : SqCode) (X : Fin 3 → Fin 3 → ℝ) (a b : Fin 3) :
    wsum c.rev (fun s t => X t s) a b = wsum c X b a := by
  unfold wsum SqCode.rev
  simp only
  rw [sum_comm]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  rw [nbd_comm c.d2 a t, nbd_comm c.d0 s b]
  ring

theorem WSq.swap (h : WSq S T F A) : WSq T S (fun d c => F c d) A := by
  obtain ⟨c, L0, L1, α, γ0, γ1, β, E1, A1, hc, hS, hT, hα, hβ, hαm, hβm, hE, hγ0, hγ1, hm0, hm1,
    hp, hA1, hE10, hmid, hF⟩ := h
  refine ⟨c.rev, L1, L0, β, γ1, γ0, α, fun x y => E1 y x, A1, wCodes_rev c hc, hT, hS, hβ, hα,
    hβm, hαm, ?_, hγ1, hγ0, hm1, hm0, ?_, hA1, fun x y => hE10 y x, ?_, fun a b hab => ?_⟩
  · funext a b
    show decide (β a = α b) = c.E b a
    rw [← hE]
    simp only [eqPat, eq_comm]
  · funext a b
    show decide (γ1 a = γ0 b) = diagP c.d1 a b
    rw [diagP_comm, ← hp]
    simp only [eqPat, eq_comm]
  · rcases hmid with h | h
    · exact Or.inl (Dominant.swap h)
    · exact Or.inr (HexB.swap h)
  · have := hF b a hab
    rw [wsum_rev c (fun s t => E1 (γ0 s) (γ1 t)) a b]
    exact this

/-- **The state W satisfies `WeakSpec`** (milestone M3). -/
theorem wSq_spec : WeakSpec WSq where
  mono _ _ _ _ _ h _ hle := h.mono hle
  smul _ _ _ _ _ hk h := h.smul hk
  swap _ _ _ _ h := h.swap
  hex _ _ _ _ hA h := h.hex hA
  vert _ _ _ _ _ _ hA _ h := h.vert hA

end Outerplanar.Full
