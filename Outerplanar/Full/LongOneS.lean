/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.LongOneSShape
import Outerplanar.Full.LongEven

/-!
# Even long faces with one S(3) side, and full outerplanar 3-ECC (milestone M10b, L10.13)

Component C8.3 of the automaton proof for an even face (`m ≥ 4` interior vertices) with one S(3)
side `k` and all other sides D1 or DX: the root lands in S(3) (`LongEvenOneSHyp`). Long-face
blueprint (`ai_research_notes/OUTERPLANAR_LONG_FACES_LEAN_BLUEPRINT_2026-11-28.md`, L10.13, round
R14; refereed correct in round R15).

Enumerate the S(3) side by `ζ, ζ'` (aligned), read the face through `path_w23` (the D1/DX sides
dominate `K + ⅔ · diag(changed)`), and take a matching `σ` compatible with the root pattern. Either

* **(A)** `σ` is compatible with the loaded side's pattern: use the six-family `σ` on the loaded side
  too; the 6 × 6 transfer matrix dominates `cm (K^k) (K^{m-k}) id`, whose line sums are all exactly
  `d_{m+1}` (`cmKK_row`, `cmKK_col`), so `cap6_ds` applies; or
* **(B)** some index `z` with `σ z ≠ z` is a common colour of the loaded side; it cannot keep its
  colour along both arcs (else `σ z = z`), so some mask is true at `z` and that arc is boosted
  (`m23_ge_single`): the shape induction `shape_cap` gives capacity `d_{m+1}⁶`.

With the six-family product `≥ 3` of the loaded side (`HexB.idx`), the face is in S(3).

* **`longEvenOneS : LongEvenOneSHyp`**;
* **`ecc_three_of_blocks_full`** — **every graph with a block decomposition (blocks polygon
  dissections or single edges, arranged in a tree) is 3-ECC**, unconditionally;
* **`ecc_three_of_isDissection_full`** — every polygon dissection (Hamiltonian outerplanar graph)
  is 3-ECC (a single block). `ecc_three_of_blocks_full` needs no connectedness hypothesis.

The automaton proof is agy's (2026-11-28 interactive session); the six-families are
Bradshaw–Masařík–Stacho (J. Graph Theory 2022, Theorem 3.2). The `⅔`-boost model, the (A)/(B) case
split and the capacity certificates are new in the R14 blueprint (refereed in R15). Formalized by
Claude.
-/

namespace Outerplanar.Full

open Finset

/-- **Six cells of a nonnegative path sum**: the off-diagonal terms of `M1 · V · M2` dominate the
six cells of `PA`, `PB` below `M1`, `M2`. -/
theorem sel_le {PA PB M1 M2 V : Fin 3 → Fin 3 → ℝ} (hPA0 : ∀ a b, 0 ≤ PA a b)
    (hPB0 : ∀ a b, 0 ≤ PB a b) (hV0 : ∀ x y, 0 ≤ V x y) (hM1 : ∀ a b, PA a b ≤ M1 a b)
    (hM2 : ∀ a b, PB a b ≤ M2 a b) (i b : Fin 3) :
    ∑ Q : Fin 6, PA i (offPair Q).1 * PB (offPair Q).2 b * V (offPair Q).1 (offPair Q).2
      ≤ ∑ x, ∑ y, M1 i x * V x y * M2 y b := by
  have hM10 : ∀ a b, 0 ≤ M1 a b := fun a b => (hPA0 a b).trans (hM1 a b)
  have hM20 : ∀ a b, 0 ≤ M2 a b := fun a b => (hPB0 a b).trans (hM2 a b)
  calc _ ≤ ∑ Q : Fin 6, M1 i (offPair Q).1 * V (offPair Q).1 (offPair Q).2 * M2 (offPair Q).2 b :=
        sum_le_sum fun Q _ => by
          have h := mul_le_mul (hM1 i (offPair Q).1) (hM2 (offPair Q).2 b) (hPB0 _ _) (hM10 _ _)
          calc PA i (offPair Q).1 * PB (offPair Q).2 b * V (offPair Q).1 (offPair Q).2
              ≤ M1 i (offPair Q).1 * M2 (offPair Q).2 b * V (offPair Q).1 (offPair Q).2 :=
                mul_le_mul_of_nonneg_right h (hV0 _ _)
            _ = _ := by ring
    _ ≤ _ := sumOff_le (fun x y => M1 i x * V x y * M2 y b) fun x y =>
        mul_nonneg (mul_nonneg (hM10 _ _) (hV0 _ _)) (hM20 _ _)

/-- **The last step**: a capacity bound and a loaded six-family product `≥ 3` give S(3). -/
theorem finish_hex {C : Fin 6 → Fin 6 → ℝ} {c PA : ℝ} {X Fv : Fin 6 → ℝ} (hC : Cap6 C c)
    (hC0 : ∀ P Q, 0 ≤ C P Q) (hX0 : ∀ Q, 0 ≤ X Q) (hX3 : 3 ≤ ∏ Q, X Q)
    (hPA : 0 ≤ PA) (hF : ∀ P, PA * ∑ Q, C P Q * X Q ≤ Fv P) : 3 * (c * PA) ^ 6 ≤ ∏ P, Fv P := by
  have h1 : ∏ P, (PA * ∑ Q, C P Q * X Q) ≤ ∏ P, Fv P :=
    prod_le_prod₀ (fun P _ => mul_nonneg hPA (sum_nonneg fun Q _ => mul_nonneg (hC0 P Q) (hX0 Q)))
      fun P _ => hF P
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at h1
  have h2 := hC X hX0
  have h3 : 0 ≤ PA ^ 6 := by positivity
  have h4 : 0 ≤ c ^ 6 := by positivity
  calc 3 * (c * PA) ^ 6 = PA ^ 6 * (c ^ 6 * 3) := by ring
    _ ≤ PA ^ 6 * (c ^ 6 * ∏ Q, X Q) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX3 h4) h3
    _ ≤ PA ^ 6 * ∏ P, ∑ Q, C P Q * X Q := mul_le_mul_of_nonneg_left h2 h3
    _ ≤ _ := h1

/-- **Milestone M10b, component C8.3 (L10.13)**: an even face with one S(3) side and all other sides
D1 or DX lands in S(3). -/
theorem longEvenOneS : LongEvenOneSHyp := by
  intro m hev h4 Lu Lv Li hLu hLv hLi E hE0 A hA k hk hrest
  have hcard := pathList_card3 hLu hLv hLi
  obtain ⟨ζ, hζ, hζm⟩ := exists_enum (hcard k.castSucc)
  obtain ⟨ζ', hζ', hζm', hal⟩ := exists_aligned (hcard k.succ) hζ
  have hAk := hA k
  set Wt : Fin 3 → Fin 3 → ℝ := fun x y => E k (ζ x) (ζ' y) / A k with hWt
  have hW0 : ∀ x y, 0 ≤ Wt x y := fun x y => div_nonneg (hE0 _ _ _) hAk.le
  have hWp : ∀ x y, A k * Wt x y ≤ E k (ζ x) (ζ' y) := fun x y => by
    rw [hWt, mul_div_cancel₀ _ hAk.ne']
  have hX : ∀ τ, Compat τ (eqPat ζ ζ') → 3 ≤ ∏ Q, Wt (gp τ Q).1 (gp τ Q).2 := fun τ hτ => by
    have h := HexB.idx hk hζ hζ' hζm hζm' τ hτ
    have e : ∏ Q, Wt (gp τ Q).1 (gp τ Q).2
        = (∏ Q, E k (ζ (gp τ Q).1) (ζ' (gp τ Q).2)) / A k ^ 6 := by
      rw [hWt, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
    rw [e, le_div_iff₀ (by positivity)]
    exact h
  -- the loaded side's pattern is diagonal
  have hdiag : ∀ c d, eqPat ζ ζ' c d = true → c = d := fun c d hcd =>
    hal d c (of_decide_eq_true hcd).symm
  have hK23 : ∀ j, j ≠ k →
      KDom23 (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j) := fun j hj =>
    (hrest j hj).elim (fun h => Dominant.kDom23 h (hE0 j) (hA j).le)
      (fun h => h.kDom23 (hcard _) (hcard _) (hE0 j) (hA j).le)
  obtain ⟨α, β, ds₁, ds₂, hα, hβ, hαm, hβm, hl1, hl2, hk1, hk2, hb⟩ :=
    path_w23 m Lu Lv Li hLu hLv hLi E hE0 A (fun j => (hA j).le) k Wt hW0 ζ ζ' hζ hζ' hζm hζm'
      hWp hK23
  have hP0 : 0 ≤ ∏ j, A j := prod_nonneg fun j _ => (hA j).le
  have hkm : k.val ≤ m := Nat.lt_succ_iff.mp k.isLt
  refine hexB_of_idx hLu hLv hα hβ hαm hβm fun σ hσ => ?_
  rw [faceConst3_eq_dN]
  have hσi := hσ.1
  have hbij : Function.Bijective σ := ⟨hσi, Finite.injective_iff_surjective.mp hσi⟩
  have hdN : (0 : ℝ) < dN (m + 1) := by exact_mod_cast dN_pos m
  by_cases hc : Compat σ (eqPat ζ ζ')
  · -- (A): the six-family `σ` on the loaded side too
    refine finish_hex (C := cm (kpow k.val) (kpow (m - k.val)) id)
      (X := fun Q => Wt (gp σ Q).1 (gp σ Q).2) ?_
      (cm_nonneg (kpow_nonneg _) (kpow_nonneg _) id) (fun Q => hW0 _ _) (hX σ hc) hP0
      fun P => ?_
    · have hs : dN (m + 1) = dN (k.val + (m - k.val) + 1) := by congr 1; omega
      rw [hs]
      exact cap6_ds _ _ (by rw [← hs]; exact hdN) (cm_nonneg (kpow_nonneg _) (kpow_nonneg _) id)
        (cmKK_row _ _) (cmKK_col _ _)
    · refine le_trans (mul_le_mul_of_nonneg_left ?_ hP0) (hb (gp σ P).1 (gp σ P).2)
      have hsel := sel_le (PA := kpow k.val) (PB := kpow (m - k.val)) (M1 := m23 ds₁)
        (M2 := fun y b => m23 ds₂ (σ y) (σ b)) (V := fun x y => Wt x (σ y)) (kpow_nonneg _)
        (kpow_nonneg _) (fun x y => hW0 _ _) (fun a b => by rw [← hl1]; exact m23_ge_kpow ds₁ a b)
        (fun a b => by rw [← kpow_perm hσi, ← hl2]; exact m23_ge_kpow ds₂ _ _)
        (offPair P).1 (offPair P).2
      have hre : ∑ x, ∑ y, m23 ds₁ (offPair P).1 x * Wt x (σ y) * m23 ds₂ (σ y) (σ (offPair P).2)
          = wm23 ds₁ ds₂ Wt (offPair P).1 (σ (offPair P).2) := by
        unfold wm23
        exact sum_congr rfl fun x _ =>
          hbij.sum_comp (fun y => m23 ds₁ (offPair P).1 x * Wt x y * m23 ds₂ y (σ (offPair P).2))
      simp only [cm, gp, id]
      exact hsel.trans hre.le
  · -- (B): a boost index
    obtain ⟨z, hzz, hσz⟩ : ∃ z, eqPat ζ ζ' z z = true ∧ σ z ≠ z := by
      by_contra hne
      push Not at hne
      exact hc ⟨hσi, fun c d hcd => by
        obtain rfl := hdiag c d hcd
        exact hne c hcd⟩
    have hzeq : ζ z = ζ' z := of_decide_eq_true hzz
    have hodd : Odd (m - 1) := by
      obtain ⟨r, hr⟩ := hev; exact ⟨r - 1, by omega⟩
    have hX1 : 3 ≤ ∏ Q, Wt (offPair Q).1 (offPair Q).2 := by
      have := hX id ⟨Function.injective_id, fun c d hcd => (hdiag c d hcd).symm ▸ rfl⟩
      simpa [gp] using this
    by_cases h1 : ∃ d ∈ ds₁, d z = true
    · obtain ⟨d, hd, hdz⟩ := h1
      obtain ⟨p, q, hpq, hle⟩ := m23_ge_single hd hdz
      refine finish_hex (C := shapeC true p q (m - k.val) z σ)
        (X := fun Q => Wt (offPair Q).1 (offPair Q).2) ?_
        (shapeC_nonneg _ _ _ _ _ _) (fun Q => hW0 _ _) hX1 hP0 fun P => ?_
      · have := shape_cap (m - 1) hodd (by omega) true p q (m - k.val) z σ (by omega) hσi hσz
        rwa [show m - 1 + 2 = m + 1 by omega] at this
      · refine le_trans (mul_le_mul_of_nonneg_left ?_ hP0) (hb (gp σ P).1 (gp σ P).2)
        have hsel := sel_le (PA := arcB p q z) (PB := kpow (m - k.val)) (M1 := m23 ds₁)
          (M2 := m23 ds₂) (V := Wt) (arcB_nonneg p q z) (kpow_nonneg _) hW0 hle
          (fun a b => by rw [← hl2]; exact m23_ge_kpow ds₂ a b) (offPair P).1 (σ (offPair P).2)
        simp only [shapeC, cm, gp]
        exact hsel
    · by_cases h2 : ∃ d ∈ ds₂, d z = true
      · obtain ⟨d, hd, hdz⟩ := h2
        obtain ⟨p, q, hpq, hle⟩ := m23_ge_single hd hdz
        refine finish_hex (C := shapeC false p q k.val z σ)
          (X := fun Q => Wt (offPair Q).1 (offPair Q).2) ?_
          (shapeC_nonneg _ _ _ _ _ _) (fun Q => hW0 _ _) hX1 hP0 fun P => ?_
        · have := shape_cap (m - 1) hodd (by omega) false p q k.val z σ (by omega) hσi hσz
          rwa [show m - 1 + 2 = m + 1 by omega] at this
        · refine le_trans (mul_le_mul_of_nonneg_left ?_ hP0) (hb (gp σ P).1 (gp σ P).2)
          have hsel := sel_le (PA := kpow k.val) (PB := arcB p q z) (M1 := m23 ds₁)
            (M2 := m23 ds₂) (V := Wt) (kpow_nonneg _) (arcB_nonneg p q z) hW0
            (fun a b => by rw [← hl1]; exact m23_ge_kpow ds₁ a b) hle (offPair P).1
            (σ (offPair P).2)
          simp only [shapeC, cm, gp]
          exact hsel
      · -- no mask at `z` on either arc: `z` keeps its colour, so `σ z = z`
        push Not at h1 h2
        exfalso
        have ha : α z = ζ z := hk1 z fun d hd => by simpa using h1 d hd
        have hb' : β z = ζ' z := hk2 z fun d hd => by simpa using h2 d hd
        have : eqPat α β z z = true := decide_eq_true (by rw [ha, hb', hzeq])
        exact hσz (hσ.2 z z this)

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Every graph with a block decomposition is 3-ECC**: the blocks are polygon dissections (or
single edges) arranged in a tree, so in particular every outerplanar graph given by its blocks. -/
theorem ecc_three_of_blocks_full (D : BlockDecomp G ι) : G.ECCAt 3 :=
  ecc_three_of_blocks_m10b longEvenOneS D

/-- **Every polygon dissection is 3-ECC** (an outerplanar graph with a Hamiltonian cycle, given as a
graph on the cycle `0, 1, …, n − 1`): a single block. -/
theorem ecc_three_of_isDissection_full {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : IsDissection G) : G.ECCAt 3 := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · -- at most one vertex: no blocks at all
    have hsub : ∀ x y : Fin n, x = y := fun x y => Fin.ext (by omega)
    exact ecc_three_of_blocks_full (ι := Empty)
      { n := fun i => i.elim, H := fun i => i.elim, ψ := fun i => i.elim,
        two_le := fun i => i.elim, diss := fun i => i.elim, inj := fun i => i.elim,
        adj := fun x y => by
          constructor
          · intro hxy
            rw [hsub x y] at hxy
            exact absurd hxy (G.irrefl)
          · rintro ⟨i, -⟩
            exact i.elim
        meet := fun i => i.elim, tree := fun i => i.elim }
  · -- one block
    have hbot : G.deleteEdges (blockEdgeSet G id) = ⊥ := by
      ext a b
      simp only [SimpleGraph.deleteEdges_adj, SimpleGraph.bot_adj, iff_false, not_and, not_not]
      exact fun hab => ⟨a, b, hab, rfl⟩
    exact ecc_three_of_blocks_full (ι := Unit)
      { n := fun _ => n, H := fun _ => G, ψ := fun _ => id, two_le := fun _ => hn,
        diss := fun _ => h, inj := fun _ => Function.injective_id,
        adj := fun x y => ⟨fun hxy => ⟨(), x, y, hxy, rfl, rfl⟩,
          fun ⟨_, a, b, hab, ha, hb⟩ => ha ▸ hb ▸ hab⟩,
        meet := fun i j hij => absurd (Subsingleton.elim i j) hij,
        tree := fun _ y y' hyy' hr => by
          have hr' : (⊥ : SimpleGraph (Fin n)).Reachable y y' := hbot ▸ hr
          exact hyy' (SimpleGraph.reachable_bot.mp hr') }

end Outerplanar.Full
