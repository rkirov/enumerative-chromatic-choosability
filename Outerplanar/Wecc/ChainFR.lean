/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.StripPath

/-!
# The free-row peeling lemma (Lemma FR)

The peeling step of Lemma P (`si_step`, `Outerplanar/Wecc/StripPath.lean`) for **arbitrary**
bijections. Let `σ : S → T` and `σ' : S → L` be any bijections, where `L` is the list of the
peeled vertex. Row `c` of the coupling has its special row at `σ c` and its special column at
`σ' c`, and must vanish on the cells `(d, d)`, `d ∈ T ∩ L`. Either `σ' = σ` on `S` (then every
row is of the constant type C), or `L ≠ T`, and then every row has an unmatched line and fits
one of the patterns C, H1, H2, H3⁻.

* `R1Hyp k s t` — **(R1)(k; s, t)**: row plans with the zero patterns H1 (`(0,1)`, `(i,i)`,
  `i ≥ 2`), H2 (`(1,0)`, `(i,i)`, `i ≥ 2`) and H3⁻ (`(0,1)`, `(1,0)`, `(i,i)`, `i ≥ 3`), each
  with at least the entropy of the constant plan;
* `num_H3` — the numbering of a row of type H3⁻;
* `fr_row` — the plan and numbering of one row (the five row kinds);
* `exists_coupling_FR` — the coupling, row by row; no counting of row types is needed;
* `si_step_FR` — **Lemma FR**: `SI_{σ'}(R')` for the shorter path implies `SI_σ(R)` for the
  longer one, if `σ' = σ`, or if `L ≠ T` and (R1) holds.

## Provenance

`ai_research_notes/k24free/FABLE_CHAINS.md`, §3 (§3.1 row patterns, §3.2 Lemma FR), refereed
CORRECT in `ai_research_notes/k24free/REFEREE_CHAINS.md`, §1.1–§1.3 (2026-12 AI research
collaboration on this repository). The coupling and the Jensen step are those of Lemma P / Lemma
GP (`FABLE_SI_PATHS.md`, `FABLE_SIT.md`).

Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc

open Finset Real

/-- **(R1)(k; s, t)**: plans of the patterns H1, H2 and H3⁻ whose entropies are at least that of
the constant plan. -/
def R1Hyp (k : ℕ) (s t : ℝ) : Prop :=
  (∃ x : ℕ → ℕ → ℝ, PlanOK k s t x ∧ x 0 1 = 0 ∧ (∀ i, 2 ≤ i → i < k → x i i = 0) ∧
      entC k s t ≤ planEnt k x) ∧
  (∃ x : ℕ → ℕ → ℝ, PlanOK k s t x ∧ x 1 0 = 0 ∧ (∀ i, 2 ≤ i → i < k → x i i = 0) ∧
      entC k s t ≤ planEnt k x) ∧
  (∃ x : ℕ → ℕ → ℝ, PlanOK k s t x ∧ x 0 1 = 0 ∧ x 1 0 = 0 ∧
      (∀ i, 3 ≤ i → i < k → x i i = 0) ∧ entC k s t ≤ planEnt k x)

/-! ### The numbering of an H3⁻ row -/

theorem exists_num_three {k : ℕ} {A : Finset ℕ} (hA : A.card = k) {a a' a'' : ℕ} (ha : a ∈ A)
    (ha' : a' ∈ A) (ha'' : a'' ∈ A) (h1 : a' ≠ a) (h2 : a'' ≠ a) (h3 : a'' ≠ a') :
    ∃ ρ : ℕ → ℕ, Set.BijOn ρ (A : Set ℕ) (range k : Set ℕ) ∧ ρ a = 0 ∧ ρ a' = 1 ∧ ρ a'' = 2 := by
  have ha'1 : a' ∈ A.erase a := mem_erase.mpr ⟨h1, ha'⟩
  have ha''1 : a'' ∈ (A.erase a).erase a' := mem_erase.mpr ⟨h3, mem_erase.mpr ⟨h2, ha''⟩⟩
  have hc2 : ((A.erase a).erase a').card = k - 2 := by
    rw [card_erase_of_mem ha'1, card_erase_of_mem ha, hA]; omega
  have hk : 3 ≤ k := by
    have := card_pos.mpr ⟨a'', ha''1⟩
    have h0 : 1 ≤ k := by rw [← hA]; exact card_pos.mpr ⟨a, ha⟩
    have : 2 ≤ k := by
      have := card_pos.mpr ⟨a', ha'1⟩
      rw [card_erase_of_mem ha, hA] at this; omega
    omega
  have m0 : (0 : ℕ) ∈ range k := mem_range.mpr (by omega)
  have m1 : (1 : ℕ) ∈ (range k).erase 0 := mem_erase.mpr ⟨one_ne_zero, mem_range.mpr (by omega)⟩
  have m2 : (2 : ℕ) ∈ ((range k).erase 0).erase 1 :=
    mem_erase.mpr ⟨by norm_num, mem_erase.mpr ⟨by norm_num, mem_range.mpr (by omega)⟩⟩
  obtain ⟨σ, hσ⟩ := exists_bijOn_of_card (A := ((A.erase a).erase a').erase a'')
    (B := (((range k).erase 0).erase 1).erase 2)
    (by rw [card_erase_of_mem ha''1, hc2, card_erase_of_mem m2, card_erase_of_mem m1,
      card_erase_of_mem m0, card_range]; omega)
  have hρ2 := bijOn_ite ha''1 m2 hσ
  have hρ1 := bijOn_ite ha'1 m1 hρ2
  refine ⟨_, bijOn_ite ha m0 hρ1, by simp, by simp [h1], by simp [h2, h3]⟩

/-- A row of type H3⁻: the special row `r₀ = σ c` and the special column `l₀ = σ' c` are
different common colours, and `L ≠ T`; then `κ r₀ = 1`, `ρ l₀ = 1` and the other common colours
get equal labels `≥ 3`. -/
theorem num_H3 {k : ℕ} {T L : Finset ℕ} (hT : T.card = k) (hL : L.card = k) (hLT : L ≠ T)
    {r₀ l₀ : ℕ} (hr₀ : r₀ ∈ T) (hr₀L : r₀ ∈ L) (hl₀ : l₀ ∈ L) (hl₀T : l₀ ∈ T) (hne : r₀ ≠ l₀) :
    ∃ ρ κ : ℕ → ℕ, Set.BijOn ρ (T : Set ℕ) (range k : Set ℕ) ∧
      Set.BijOn κ (L : Set ℕ) (range k : Set ℕ) ∧ ρ r₀ = 0 ∧ κ l₀ = 0 ∧ κ r₀ = 1 ∧ ρ l₀ = 1 ∧
      ∀ d ∈ T, d ∈ L → d ≠ r₀ → d ≠ l₀ → ρ d = κ d ∧ 3 ≤ ρ d := by
  -- an element of `T ∖ L` and one of `L ∖ T`
  have hsd : 0 < (T \ L).card ∧ 0 < (L \ T).card := by
    have h1 := card_sdiff_add_card_inter T L
    have h2 := card_sdiff_add_card_inter L T
    rw [inter_comm] at h2
    have : (L \ T).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro h
      apply hLT
      exact eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp h) (by rw [hT, hL])
    have := card_pos.mpr this
    omega
  obtain ⟨r₁, hr₁⟩ := card_pos.mp hsd.1
  obtain ⟨l₁, hl₁⟩ := card_pos.mp hsd.2
  obtain ⟨hr₁T, hr₁L⟩ := mem_sdiff.mp hr₁
  obtain ⟨hl₁L, hl₁T⟩ := mem_sdiff.mp hl₁
  have hk : 2 ≤ k := by
    rw [← hT]
    have := card_le_card (show ({r₀, l₀} : Finset ℕ) ⊆ T from by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption)
    rwa [card_pair hne] at this
  obtain ⟨σ, hσ, hfix, hσl⟩ := exists_bij_fix_pt (hL.trans hT.symm) hl₁L hl₁T hr₁T hr₁L
  have hr₁r₀ : r₁ ≠ r₀ := fun h => hr₁L (h ▸ hr₀L)
  have hr₁l₀ : r₁ ≠ l₀ := fun h => hr₁L (h ▸ hl₀)
  obtain ⟨ρ, hρ, hρ0, hρ1, hρ2⟩ := exists_num_three hT hr₀ hl₀T hr₁T (Ne.symm hne) hr₁r₀ hr₁l₀
  refine ⟨ρ, swap01 ∘ ρ ∘ σ, hρ, (bijOn_swap01 hk).comp (hρ.comp hσ), hρ0, ?_, ?_, hρ1, ?_⟩
  · simp [hfix l₀ hl₀ hl₀T, hρ1, swap01]
  · simp [hfix r₀ hr₀L hr₀, hρ0, swap01]
  · intro d hd hdL hdr hdl
    have h0 : ρ d ≠ 0 := fun h =>
      hdr (hρ.injOn (mem_coe.mpr hd) (mem_coe.mpr hr₀) (h.trans hρ0.symm))
    have h1 : ρ d ≠ 1 := fun h => hdl (hρ.injOn (mem_coe.mpr hd) (mem_coe.mpr hl₀T)
      (h.trans hρ1.symm))
    have h2 : ρ d ≠ 2 := fun h => hr₁L ((hρ.injOn (mem_coe.mpr hd) (mem_coe.mpr hr₁T)
      (h.trans hρ2.symm)) ▸ hdL)
    refine ⟨?_, by omega⟩
    simp only [Function.comp, hfix d hdL hd]
    exact (swap01_of_ne h0 h1).symm

/-! ### One row -/

theorem fr_row {k : ℕ} (hk : 3 ≤ k) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {T L : Finset ℕ}
    (hT : T.card = k) (hL : L.card = k) {d₀ e₀ : ℕ} (hd₀ : d₀ ∈ T) (he₀ : e₀ ∈ L)
    (h : e₀ = d₀ ∨ (L ≠ T ∧ R1Hyp k s t)) :
    ∃ (x : ℕ → ℕ → ℝ) (ρ κ : ℕ → ℕ), Set.BijOn ρ (T : Set ℕ) (range k : Set ℕ) ∧
      Set.BijOn κ (L : Set ℕ) (range k : Set ℕ) ∧ ρ d₀ = 0 ∧ κ e₀ = 0 ∧ PlanOK k s t x ∧
      (∀ d ∈ T, d ∈ L → x (ρ d) (κ d) = 0) ∧ entC k s t ≤ planEnt k x := by
  -- the constant pattern
  have hCrow : (d₀ ∈ L → d₀ = e₀) → (e₀ ∈ T → e₀ = d₀) → ∃ (x : ℕ → ℕ → ℝ) (ρ κ : ℕ → ℕ),
      Set.BijOn ρ (T : Set ℕ) (range k : Set ℕ) ∧ Set.BijOn κ (L : Set ℕ) (range k : Set ℕ) ∧
      ρ d₀ = 0 ∧ κ e₀ = 0 ∧ PlanOK k s t x ∧ (∀ d ∈ T, d ∈ L → x (ρ d) (κ d) = 0) ∧
      entC k s t ≤ planEnt k x := by
    intro h1 h2
    obtain ⟨ρ, κ, hρ, hκ, hρ0, hκ0, hfix⟩ := num_C hT hL hd₀ he₀ h1 h2
    refine ⟨xC s t, ρ, κ, hρ, hκ, hρ0, hκ0, xC_ok (by omega) hs ht, fun d hd hdL => ?_,
      (xC_ent (by omega) s t).ge⟩
    rw [hfix d hd hdL, xC_diag]
  rcases h with heq | ⟨hLT, hR1, hR2, hR3⟩
  · exact hCrow (fun _ => heq.symm) (fun _ => heq)
  by_cases hd₀L : d₀ ∈ L <;> by_cases he₀T : e₀ ∈ T
  · -- H3⁻, or C when the two special colours agree
    by_cases hne : d₀ = e₀
    · exact hCrow (fun _ => hne) (fun _ => hne.symm)
    obtain ⟨x, hx, hx01, hx10, hxd, hxe⟩ := hR3
    obtain ⟨ρ, κ, hρ, hκ, hρ0, hκ0, hκ1, hρ1, hfix⟩ := num_H3 hT hL hLT hd₀ hd₀L he₀ he₀T hne
    refine ⟨x, ρ, κ, hρ, hκ, hρ0, hκ0, hx, fun d hd hdL => ?_, hxe⟩
    by_cases hdr : d = d₀
    · rw [hdr, hρ0, hκ1, hx01]
    by_cases hdl : d = e₀
    · rw [hdl, hρ1, hκ0, hx10]
    obtain ⟨he, h3⟩ := hfix d hd hdL hdr hdl
    rw [← he]
    exact hxd _ h3 (bijOn_lt hρ hd)
  · -- H1
    obtain ⟨x, hx, hx01, hxd, hxe⟩ := hR1
    obtain ⟨ρ, κ, hρ, hκ, hρ0, hκ0, hκ1, hfix⟩ := num_H1 hT hL hd₀ hd₀L he₀ he₀T
    refine ⟨x, ρ, κ, hρ, hκ, hρ0, hκ0, hx, fun d hd hdL => ?_, hxe⟩
    by_cases hdr : d = d₀
    · rw [hdr, hρ0, hκ1, hx01]
    rw [hfix d hd hdL hdr]
    refine hxd _ ?_ (bijOn_lt hκ hdL)
    have h0 : κ d ≠ 0 := by
      rw [← hκ0]; exact fun h => he₀T ((bijOn_eq_iff hκ hdL he₀).mp h ▸ hd)
    have h1 : κ d ≠ 1 := by
      rw [← hκ1]; exact fun h => hdr ((bijOn_eq_iff hκ hdL hd₀L).mp h)
    omega
  · -- H2
    obtain ⟨x, hx, hx10, hxd, hxe⟩ := hR2
    obtain ⟨ρ, κ, hρ, hκ, hρ0, hκ0, hρ1, hfix⟩ := num_H2 hT hL hd₀ hd₀L he₀ he₀T
    refine ⟨x, ρ, κ, hρ, hκ, hρ0, hκ0, hx, fun d hd hdL => ?_, hxe⟩
    by_cases hdl : d = e₀
    · rw [hdl, hρ1, hκ0, hx10]
    rw [hfix d hd hdL hdl]
    refine hxd _ ?_ (bijOn_lt hκ hdL)
    have h0 : κ d ≠ 0 := by
      rw [← hκ0]; exact fun h => hdl ((bijOn_eq_iff hκ hdL he₀).mp h)
    have h1 : κ d ≠ 1 := by
      rw [← hfix d hd hdL hdl, ← hρ1]
      exact fun h => hdl ((bijOn_eq_iff hρ hd he₀T).mp h)
    omega
  · -- C
    exact hCrow (fun h => absurd h hd₀L) (fun h => absurd h he₀T)

/-! ### The coupling -/

/-- **The coupling of Lemma FR**: for arbitrary bijections `σ : S → T`, `σ' : S → L`, if
`σ' = σ` on `S`, or `L ≠ T` and (R1) holds. -/
theorem exists_coupling_FR {k : ℕ} (hk : 3 ≤ k) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {S T L : Finset ℕ} (hS : S.card = k) (hT : T.card = k) (hL : L.card = k)
    {σ σ' : ℕ → ℕ} (hσ : Set.BijOn σ (S : Set ℕ) (T : Set ℕ))
    (hσ' : Set.BijOn σ' (S : Set ℕ) (L : Set ℕ))
    (h : (∀ c ∈ S, σ' c = σ c) ∨ (L ≠ T ∧ R1Hyp k s t)) :
    ∃ y : ℕ → ℕ → ℕ → ℝ, (∀ c ∈ S, ∀ d e, 0 ≤ y c d e) ∧
      (∀ c ∈ S, ∀ d ∈ T, d ∈ L → y c d d = 0) ∧
      (∀ c ∈ S, ∀ d ∈ T, ∑ e ∈ L, y c d e =
        if d = σ c then s * ((k : ℝ) - 1) else t + (k : ℝ) - 2) ∧
      (∀ c ∈ S, ∀ e ∈ L, ∑ d ∈ T, y c d e =
        if e = σ' c then t * ((k : ℝ) - 1) else s + (k : ℝ) - 2) ∧
      (k : ℝ) * entC k s t ≤ ∑ c ∈ S, ∑ d ∈ T, ∑ e ∈ L, negMulLog (y c d e) := by
  have hrow : ∀ c ∈ S, ∃ (x : ℕ → ℕ → ℝ) (ρ κ : ℕ → ℕ),
      Set.BijOn ρ (T : Set ℕ) (range k : Set ℕ) ∧ Set.BijOn κ (L : Set ℕ) (range k : Set ℕ) ∧
      ρ (σ c) = 0 ∧ κ (σ' c) = 0 ∧ PlanOK k s t x ∧ (∀ d ∈ T, d ∈ L → x (ρ d) (κ d) = 0) ∧
      entC k s t ≤ planEnt k x := by
    intro c hc
    refine fr_row hk hs ht hT hL (hσ.mapsTo (mem_coe.mpr hc)) (hσ'.mapsTo (mem_coe.mpr hc)) ?_
    rcases h with h | h
    · exact Or.inl (h c hc)
    · exact Or.inr h
  choose! x ρ κ hρ hκ hρ0 hκ0 hxok hxz hxent using hrow
  refine ⟨fun c d e => x c (ρ c d) (κ c e), fun c hc d e => (hxok c hc).1 _ _,
    fun c hc d hd hdL => hxz c hc d hd hdL, ?_, ?_, ?_⟩
  · intro c hc d hd
    simp only
    rw [sum_transport_row (hκ c hc) (fun j => x c (ρ c d) j),
      (hxok c hc).2.1 _ (bijOn_lt (hρ c hc) hd)]
    have hσc : σ c ∈ T := hσ.mapsTo (mem_coe.mpr hc)
    have : ρ c d = 0 ↔ d = σ c := by rw [← hρ0 c hc]; exact bijOn_eq_iff (hρ c hc) hd hσc
    by_cases h : d = σ c
    · rw [ite_eq_left (this.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (this.mp h')), ite_eq_right h]
  · intro c hc e he
    simp only
    rw [sum_transport_row (hρ c hc) (fun i => x c i (κ c e)),
      (hxok c hc).2.2 _ (bijOn_lt (hκ c hc) he)]
    have hσ'c : σ' c ∈ L := hσ'.mapsTo (mem_coe.mpr hc)
    have : κ c e = 0 ↔ e = σ' c := by rw [← hκ0 c hc]; exact bijOn_eq_iff (hκ c hc) he hσ'c
    by_cases h : e = σ' c
    · rw [ite_eq_left (this.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (this.mp h')), ite_eq_right h]
  · have hE : ∀ c ∈ S, ∑ d ∈ T, ∑ e ∈ L, negMulLog (x c (ρ c d) (κ c e)) = planEnt k (x c) :=
      fun c hc => sum_transport (hρ c hc) (hκ c hc) (fun i j => negMulLog (x c i j))
    rw [Finset.sum_congr rfl hE]
    calc (k : ℝ) * entC k s t = ∑ _c ∈ S, entC k s t := by rw [sum_const, hS, nsmul_eq_mul]
      _ ≤ ∑ c ∈ S, planEnt k (x c) := Finset.sum_le_sum hxent

/-- **Lemma FR (peeling with free rows).** -/
theorem si_step_FR {k : ℕ} (hk : 3 ≤ k) {s D' A' : ℝ} (hs : 0 < s) (hD : 0 < D') (hA : 0 < A')
    {S T L : Finset ℕ} (hS : S.card = k) (hT : T.card = k) (hL : L.card = k)
    {σ σ' : ℕ → ℕ} (hσ : Set.BijOn σ (S : Set ℕ) (T : Set ℕ))
    (hσ' : Set.BijOn σ' (S : Set ℕ) (L : Set ℕ))
    (hcase : (∀ c ∈ S, σ' c = σ c) ∨ (L ≠ T ∧ R1Hyp k s (D' / A')))
    {W' : ℕ → ℕ → ℝ} (hW' : ∀ c ∈ S, ∀ e ∈ L, 0 < W' c e) {γ' : ℝ} (hγ' : 0 < γ')
    (hIH : SI k (phiK k s * (D' / A')) S L σ' W' D' A' γ')
    {ω : ℕ → ℝ} (hω : ∀ e ∈ L, 0 < ω e) :
    SI k (s * (((k : ℝ) - 1) * A' / (D' + ((k : ℝ) - 2) * A'))) S T σ
      (fun c d => ∑ e ∈ L with e ≠ d, W' c e * ω e) (((k : ℝ) - 1) * A')
      (D' + ((k : ℝ) - 2) * A') (γ' * gmean L ω) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  rw [ratio_step hk hD hA]
  set t := D' / A' with ht
  have htpos : 0 < t := div_pos hD hA
  have hDt : D' = t * A' := by rw [ht]; field_simp
  have hA2 : D' + ((k : ℝ) - 2) * A' = A' * (t + (k : ℝ) - 2) := by rw [hDt]; ring
  rw [hA2]
  set R := s * (((k : ℝ) - 1) / (t + (k : ℝ) - 2)) with hR
  set R' := phiK k s * t with hR'
  have hRpos : 0 < R := by
    rw [hR]; have : 0 < t + (k : ℝ) - 2 := by linarith
    have : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    positivity
  have hR'pos : 0 < R' := by
    rw [hR', phiK]; have : 0 < s + (k : ℝ) - 2 := by linarith
    have : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    positivity
  set K := kap k s t with hK
  have hKpos : 0 < K := by
    rw [hK, kap]; have : 0 < s + t + (k : ℝ) - 2 := by linarith
    have : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    positivity
  obtain ⟨y, hy0, hyd, hyrow, hycol, hyent⟩ :=
    exists_coupling_FR hk hs.le htpos.le hS hT hL hσ hσ' hcase
  have hlA : lamA k R = K * (t + (k : ℝ) - 2) := lamA_R hk hs htpos
  have hRlA : R * lamA k R = K * (s * ((k : ℝ) - 1)) := RlamA_R hk hs htpos
  have hlA' : lamA k R' = K * (s + (k : ℝ) - 2) := lamA_R' hk hs htpos
  have hRlA' : R' * lamA k R' = K * (t * ((k : ℝ) - 1)) := RlamA_R' hk hs htpos
  have hrow : ∀ c ∈ S, ∀ d ∈ T, ∑ e ∈ L, K * y c d e = lawT k R σ c d := by
    intro c hc d hd
    rw [← Finset.mul_sum, hyrow c hc d hd, lawT]
    split_ifs
    · rw [hRlA]
    · rw [hlA]
  have hcol : ∀ c ∈ S, ∀ e ∈ L, ∑ d ∈ T, K * y c d e = lawT k R' σ' c e := by
    intro c hc e he
    rw [← Finset.mul_sum, hycol c hc e he, lawT]
    split_ifs
    · rw [hRlA']
    · rw [hlA']
  have hJ := peel_jensen hW' hω (p3 := fun c d e => K * y c d e)
    (fun c hc d e => mul_nonneg hKpos.le (hy0 c hc d e))
    (fun c hc d hd hdL => by rw [hyd c hc d hd hdL, mul_zero])
    (fun c _ d _ => lawT_pos (by omega) hRpos σ c d) hrow hcol
  have hω_sum : ∑ c ∈ S, ∑ e ∈ L, lawT k R' σ' c e * (Real.log (W' c e) + Real.log (ω e))
      = ((R' * lamA k R') * ∑ c ∈ S, Real.log (W' c (σ' c))
          + lamA k R' * ∑ c ∈ S, ∑ d ∈ L with d ≠ σ' c, Real.log (W' c d))
        + Real.log (gmean L ω) := by
    simp only [mul_add, sum_add_distrib]
    rw [sum_lawT_mul hσ'.mapsTo, Finset.sum_comm (s := S) (t := L), log_gmean, hL]
    congr 1
    rw [Finset.mul_sum]
    refine sum_congr rfl fun e he => ?_
    rw [← Finset.sum_mul, sum_lawT_col (by omega) hR'pos.le hS hσ' he]
    ring
  have hIHτ := hIH
  unfold SI at hIHτ
  rw [hRlA', hlA', hDt] at hIHτ
  have hysum : ∑ c ∈ S, ∑ d ∈ T, ∑ e ∈ L, y c d e = 1 / K := by
    have h1 : ∀ c ∈ S, ∑ d ∈ T, ∑ e ∈ L, y c d e
        = s * ((k : ℝ) - 1) + ((k : ℝ) - 1) * (t + (k : ℝ) - 2) := by
      intro c hc
      have e : ∀ d ∈ T, ∑ e ∈ L, y c d e
          = (if d = σ c then s * ((k : ℝ) - 1) else t + (k : ℝ) - 2) * 1 := by
        intro d hd; rw [hyrow c hc d hd, mul_one]
      have hσc : σ c ∈ T := hσ.mapsTo (mem_coe.mpr hc)
      rw [sum_congr rfl e, sum_ite_tau hσc, mul_one, sum_const, nsmul_eq_mul, mul_one,
        Finset.filter_ne', card_erase_of_mem hσc, hT, Nat.cast_sub (by omega : 1 ≤ k),
        Nat.cast_one]
      ring
    rw [sum_congr rfl h1, sum_const, hS, nsmul_eq_mul]
    have := kap_mul (X := (k : ℝ) * ((k : ℝ) - 1) * (s + t + (k : ℝ) - 2)) hk hs htpos rfl
    rw [← hK] at this
    rw [eq_div_iff hKpos.ne']
    linear_combination this
  have hent : ∑ c ∈ S, ∑ d ∈ T, ∑ e ∈ L, negMulLog (K * y c d e)
      = negMulLog K * (1 / K) + K * ∑ c ∈ S, ∑ d ∈ T, ∑ e ∈ L, negMulLog (y c d e) := by
    rw [← hysum]
    simp only [negMulLog_mul, sum_add_distrib, Finset.mul_sum]
    congr 1
    refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => sum_congr rfl fun e _ => by ring
  have hlawent := sum_lawT_negMulLog (R := R) (by omega : 1 ≤ k) hS hT hσ.mapsTo
  rw [hRlA, hlA] at hlawent
  have hC := lemmaC_identity hk hs htpos hA
  rw [← hK] at hC
  unfold SI
  rw [← sum_lawT_mul hσ.mapsTo (fun c d => Real.log (∑ e ∈ L with e ≠ d, W' c e * ω e)),
    hRlA, hlA, Real.log_mul hγ'.ne' (gmean_pos _ _).ne']
  rw [hRlA', hlA'] at hω_sum
  rw [hω_sum, hent, hlawent] at hJ
  have hyK : K * ((k : ℝ) * entC k s t) ≤ K * ∑ c ∈ S, ∑ d ∈ T, ∑ e ∈ L, negMulLog (y c d e) :=
    mul_le_mul_of_nonneg_left hyent hKpos.le
  linarith

end Outerplanar.Wecc
