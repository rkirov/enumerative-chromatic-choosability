/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.Defs

/-!
# The four-state automaton at cut vertices (component C7)

Component C7 of the full outerplanar 3-ECC proof (agy, 2026-11-28 interactive session;
`ai_research_notes/OUTERPLANAR_FULL_3ECC_2026-11-28.md`, refereed CORRECT in
`ai_research_notes/coord/tasks/R10-ref-logic/REPORT.md`): what hangs at a vertex is summarised by a
vertex profile in `M_step(½ log 3)`, and absorbing such a profile into an edge keeps the edge in
the union class `D1 ∪ DX ∪ W ∪ S(3)`.

* `AutoCls.mstep` — the vertex profile `rowM` of every state is in `MStep`: row sums at least `2`
  for D1 and DX, AM–GM over a six-family for S(3) (`(∏ rowM)² ≥ 3`), the hypothesis
  `WeakSpec.vert` for W;
* `AutoCls.absorb` — multiplying the rows by a vertex profile in `MStep` keeps the union class: by
  upward closure if it is at least `1`, and into S(3) otherwise, since each colour of a list is
  used twice by a six-family (`Matched.prod_left`);
* `autoSys_vertexSound`, `autoSys_glue`, `autoSys_transposable` — the three obligations of the
  generic block induction (`Outerplanar/TagBuiltW.lean`) for the class system `autoSys`.

Formal statements new to this project; formalized by Claude.
-/

namespace Outerplanar.Full

open Finset

variable {S T : Finset ℕ} {W : ℕ → ℕ → ℝ} {A : ℝ}
  {Wk : Finset ℕ → Finset ℕ → (ℕ → ℕ → ℝ) → ℝ → Prop}

theorem MStep.mono {b b' : ℕ → ℝ} (h : MStep S b) (h0 : ∀ c ∈ S, 0 ≤ b c)
    (hle : ∀ c ∈ S, b c ≤ b' c) : MStep S b' := by
  rcases h with h | h
  · exact Or.inl fun c hc => (h c hc).trans (hle c hc)
  · exact Or.inr (h.trans (pow_le_pow_left₀ (prod_nonneg h0) (Finset.prod_le_prod₀ h0 hle) 2))

theorem rowM_nonneg (hA : 0 ≤ A) (h0 : ∀ c d, 0 ≤ W c d) (c : ℕ) : 0 ≤ rowM T W A c :=
  div_nonneg (sum_nonneg fun _ _ => h0 _ _) (by positivity)

/-! ### The vertex profile of each state -/

theorem rowM_ge_one_of_dom (hT : T.card = 3) (hA : 0 < A) (h : Dominant S T W A) {c : ℕ}
    (hc : c ∈ S) : 1 ≤ rowM T W A c := by
  unfold rowM
  rw [le_div_iff₀ (by positivity)]
  have hcard : 2 ≤ (T.erase c).card := by
    have := Finset.pred_card_le_card_erase (s := T) (a := c)
    omega
  have hcard' : (2 : ℝ) ≤ (T.erase c).card := by exact_mod_cast hcard
  calc 1 * (2 * A) ≤ (T.erase c).card * A := by nlinarith
    _ = ∑ _d ∈ T.erase c, A := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ d ∈ T.erase c, W c d := sum_le_sum fun d hd =>
        h c hc d (mem_erase.mp hd).2 (Ne.symm (mem_erase.mp hd).1)

theorem rowM_ge_one_of_domX (hT : T.card = 3) (hA : 0 < A) (h : DomX S T W A) {c : ℕ}
    (hc : c ∈ S) : 1 ≤ rowM T W A c := by
  unfold rowM
  rw [le_div_iff₀ (by positivity)]
  have hle : ∑ d ∈ T.erase c, A * dxMin S T c d ≤ ∑ d ∈ T.erase c, W c d :=
    sum_le_sum fun d hd => h.2 c hc d (mem_erase.mp hd).2 (Ne.symm (mem_erase.mp hd).1)
  refine le_trans ?_ hle
  rw [← mul_sum]
  have h2 : (2 : ℝ) ≤ ∑ d ∈ T.erase c, dxMin S T c d := by
    by_cases hcT : c ∈ T
    · have hcard : (T.erase c).card = 2 := by rw [card_erase_of_mem hcT, hT]
      calc (2 : ℝ) = ∑ _d ∈ T.erase c, (1 : ℝ) := by rw [sum_const, hcard]; norm_num
        _ ≤ _ := sum_le_sum fun d _ => dxMin_ge_one hcT
    · rw [erase_eq_of_notMem hcT]
      calc (2 : ℝ) = ∑ _d ∈ T, (2 / 3 : ℝ) := by rw [sum_const, hT]; norm_num
        _ ≤ _ := sum_le_sum fun d _ => dxMin_ge
  nlinarith

/-- **S(3) at a vertex**: the squared product of the vertex profile is at least `3`. -/
theorem rowM_sq_of_hexB (hS : S.card = 3) (hT : T.card = 3) (hA : 0 < A)
    (h0 : ∀ c d, 0 ≤ W c d) (h : HexB S T W A 3) : 3 ≤ (∏ c ∈ S, rowM T W A c) ^ 2 := by
  obtain ⟨p, q, -, -, hpq, hm⟩ := exists_matched hS hT
  have hhex := h p q hm hpq
  obtain ⟨α, β, hα, hβ, hαm, hβm, hab⟩ := hm
  obtain ⟨κ, hκb, hκ⟩ := matched_reindex hα hβ hab
  have hal : ∀ x y, α x = β y → x = y := by
    intro x y e
    by_contra hxy
    obtain ⟨k, hk1, hk2⟩ := hab x y hxy
    exact hpq k (hk1.trans (e.trans hk2.symm))
  have hprod : ∏ i, W (p i) (q i) = ∏ j, W (α (offPair j).1) (β (offPair j).2) := by
    rw [← hκb.prod_comp (fun i => W (p i) (q i))]
    simp only [(hκ _).1, (hκ _).2]
  rw [hprod, Fin.prod_univ_six] at hhex
  replace hhex : 3 * A ^ 6 ≤ W (α 0) (β 1) * W (α 0) (β 2) * W (α 1) (β 0) * W (α 1) (β 2) *
      W (α 2) (β 0) * W (α 2) (β 1) := hhex
  -- two cells in each row
  have row : ∀ a b b' : Fin 3, a ≠ b → a ≠ b' → b ≠ b' →
      4 * (W (α a) (β b) * W (α a) (β b')) ≤ (∑ d ∈ T.erase (α a), W (α a) d) ^ 2 := by
    intro a b b' h1 h2 h3
    have hsub : ({β b, β b'} : Finset ℕ) ⊆ T.erase (α a) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_erase.mpr ⟨fun e => h1 (hal _ _ e.symm), hβm b⟩
      · rw [mem_singleton.mp hx]
        exact mem_erase.mpr ⟨fun e => h2 (hal _ _ e.symm), hβm b'⟩
    have hsum : W (α a) (β b) + W (α a) (β b') ≤ ∑ d ∈ T.erase (α a), W (α a) d := by
      have := sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => h0 (α a) x)
      rwa [sum_pair (fun e => h3 (hβ e))] at this
    have hxy : 0 ≤ W (α a) (β b) + W (α a) (β b') := add_nonneg (h0 _ _) (h0 _ _)
    calc 4 * (W (α a) (β b) * W (α a) (β b')) ≤ (W (α a) (β b) + W (α a) (β b')) ^ 2 := by
          nlinarith [sq_nonneg (W (α a) (β b) - W (α a) (β b'))]
      _ ≤ _ := pow_le_pow_left₀ hxy hsum 2
  have r0 := row 0 1 2 (by decide) (by decide) (by decide)
  have r1 := row 1 0 2 (by decide) (by decide) (by decide)
  have r2 := row 2 0 1 (by decide) (by decide) (by decide)
  rw [← image_enum hS hα hαm, prod_image (fun x _ y _ e => hα e), Fin.prod_univ_three]
  have e : (rowM T W A (α 0) * rowM T W A (α 1) * rowM T W A (α 2)) ^ 2
      = ((∑ d ∈ T.erase (α 0), W (α 0) d) * (∑ d ∈ T.erase (α 1), W (α 1) d) *
        (∑ d ∈ T.erase (α 2), W (α 2) d)) ^ 2 / (2 * A) ^ 6 := by
    unfold rowM; field_simp
  set R0 := ∑ d ∈ T.erase (α 0), W (α 0) d
  set R1 := ∑ d ∈ T.erase (α 1), W (α 1) d
  set R2 := ∑ d ∈ T.erase (α 2), W (α 2) d
  rw [e, le_div_iff₀ (by positivity)]
  have n1 : 0 ≤ 4 * (W (α 1) (β 0) * W (α 1) (β 2)) := by
    have := h0 (α 1) (β 0); have := h0 (α 1) (β 2); positivity
  have n2 : 0 ≤ 4 * (W (α 2) (β 0) * W (α 2) (β 1)) := by
    have := h0 (α 2) (β 0); have := h0 (α 2) (β 1); positivity
  calc 3 * (2 * A) ^ 6 = 64 * (3 * A ^ 6) := by ring
    _ ≤ 64 * (W (α 0) (β 1) * W (α 0) (β 2) * W (α 1) (β 0) * W (α 1) (β 2) *
        W (α 2) (β 0) * W (α 2) (β 1)) := by linarith
    _ = (4 * (W (α 0) (β 1) * W (α 0) (β 2))) * (4 * (W (α 1) (β 0) * W (α 1) (β 2))) *
        (4 * (W (α 2) (β 0) * W (α 2) (β 1))) := by ring
    _ ≤ R0 ^ 2 * R1 ^ 2 * R2 ^ 2 :=
        mul_le_mul (mul_le_mul r0 r1 n1 (sq_nonneg _)) r2 n2 (by positivity)
    _ = (R0 * R1 * R2) ^ 2 := by ring

/-- **The vertex profile of every state is in `M_step(½ log 3)`** (note, C7 root conversion). -/
theorem AutoCls.mstep (hW : WeakSpec Wk) (hS : S.card = 3) (hT : T.card = 3) (hA : 0 < A)
    (h0 : ∀ c d, 0 ≤ W c d) (h : AutoCls Wk S T W A) : MStep S (rowM T W A) := by
  rcases h with h | h | h | h
  · exact Or.inl fun c hc => rowM_ge_one_of_dom hT hA h hc
  · exact Or.inl fun c hc => rowM_ge_one_of_domX hT hA h hc
  · exact hW.vert _ _ _ _ hS hT hA h0 h
  · exact Or.inr (rowM_sq_of_hexB hS hT hA h0 h)

/-- **Absorbing a vertex profile in `M_step` keeps the union class** (note, C7.2). -/
theorem AutoCls.absorb (hW : WeakSpec Wk) (hS : S.card = 3) (hT : T.card = 3) (hA : 0 ≤ A)
    (h0 : ∀ c d, 0 ≤ W c d) {b : ℕ → ℝ} (hb : MStep S b) (h : AutoCls Wk S T W A) :
    AutoCls Wk S T (fun c d => b c * W c d) A := by
  rcases hb with hb | hb
  · exact h.mono hW h0 fun c hc d _ _ => le_mul_of_one_le_left (h0 c d) (hb c hc)
  · refine Or.inr (Or.inr (Or.inr fun p q hm hpq => ?_))
    have hhex := h.hex hW hS hT hA p q hm hpq
    rw [prod_mul_distrib, hm.prod_left hS b]
    calc 3 * A ^ 6 ≤ (∏ c ∈ S, b c) ^ 2 * A ^ 6 := mul_le_mul_of_nonneg_right hb (pow_nonneg hA 6)
      _ ≤ _ := mul_le_mul_of_nonneg_left hhex (sq_nonneg _)

/-! ### The obligations of the block induction -/

/-- **A branch at a cut vertex is absorbed** into an edge at that vertex. -/
theorem autoSys_vertexSound (hW : WeakSpec Wk) :
    (autoSys hW).VertexSound ATag.auto ATag.auto ATag.auto := by
  intro Lv Ly Lw hv hy hw W X X' hW0 hX0 hX'0 A A₁ A₂ hA hA₁ hA₂ hWc hXc hX'c
  change AutoCls Wk Lv Ly W A at hWc
  change AutoCls Wk Lv Lw X A₁ at hXc
  change Dominant Lw Lv X' A₂ at hX'c
  change AutoCls Wk Lv Ly _ _
  set k : ℝ := 2 * A₁ * A₂ with hk
  have hkpos : 0 < k := by positivity
  set b : ℕ → ℝ := fun c => (∑ e ∈ Lw, X c e * X' e c) / k with hb
  have hbge : ∀ c ∈ Lv, rowM Lw X A₁ c ≤ b c := by
    intro c hc
    have h1 : ∑ e ∈ Lw.erase c, X c e * A₂ ≤ ∑ e ∈ Lw, X c e * X' e c := by
      refine le_trans (sum_le_sum fun e he => mul_le_mul_of_nonneg_left
        (hX'c e (mem_erase.mp he).2 c hc (mem_erase.mp he).1) (hX0 _ _)) ?_
      exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun e _ _ =>
        mul_nonneg (hX0 _ _) (hX'0 _ _)
    have h2 : rowM Lw X A₁ c = (∑ e ∈ Lw.erase c, X c e * A₂) / k := by
      unfold rowM
      rw [← sum_mul, hk]
      field_simp
    rw [h2]
    exact div_le_div_of_nonneg_right h1 hkpos.le
  have hms : MStep Lv b :=
    (hXc.mstep hW hv hw hA₁ hX0).mono (fun c _ => rowM_nonneg hA₁.le hX0 c) hbge
  have hsm := (hWc.absorb hW hv hy hA.le hW0 hms).smul hW hkpos
  have eF : (fun c d => W c d * ∑ e ∈ Lw, X c e * X' e c) = fun c d => k * (b c * W c d) := by
    funext c d
    simp only [hb]
    field_simp
  rw [eF, show A * (2 * A₁ * A₂) = k * A by rw [hk]; ring]
  exact hsm

theorem acls_hex (hW : WeakSpec Wk) {t : ATag} (hS : S.card = 3) (hT : T.card = 3)
    (h : acls Wk t S T W A) (hA : 0 ≤ A) : Hex S T W A := by
  cases t with
  | plain => exact Dominant.hex h hA
  | auto => exact AutoCls.hex hW hS hT h hA

/-- **The root check**: two sides of an edge in any states see at least `6 A A'` colourings. -/
theorem autoSys_glue (hW : WeakSpec Wk) (t₁ t₂ : ATag) : (autoSys hW).GlueSound t₁ t₂ := by
  intro S T W W' A A' hS hT h0 h0' hA hA' h1 h2
  have k1 := acls_hex hW hS hT h1 hA.le
  have k2 : Hex S T (fun c d => W' d c) A' :=
    HexB.hex (HexB.swap (Hex.hexB (acls_hex hW hT hS h2 hA'.le))) hA'.le le_rfl
  have key := Hex.glue hS hT k1 k2 hA hA' h0 (fun c d => h0' d c)
  have e : ∑ c ∈ S, ∑ d ∈ T, W c d * W' d c = ∑ d ∈ T, ∑ c ∈ S, W' d c * W c d := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
  exact key.trans e.le

theorem autoSys_transposable (hW : WeakSpec Wk) : (autoSys hW).Transposable := by
  intro t S T W A h
  cases t with
  | plain => exact Dominant.swap h
  | auto => exact AutoCls.swap hW h

end Outerplanar.Full
