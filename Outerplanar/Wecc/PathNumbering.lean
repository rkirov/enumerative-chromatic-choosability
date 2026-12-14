/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.PathProfile

/-!
# Bijections for the peeling lemma

The finite bookkeeping of Lemma P (Steps 1–3) of the path note.

* `exists_tauP` — Step 1: given hub lists `S`, `T`, a bijection `τ : S → T` fixing `S ∩ T` and
  the list `L` of the last path vertex, there is a bijection `τ' : S → L` fixing `S ∩ L` that
  agrees with `τ` on `X = {c ∈ S ∖ L : τ c ∈ L}`;
* `card_H1_eq_H2` — Step 3: the rows of type H1 (`c ∈ L ∖ T`, `τ c ∈ L`) and of type H2
  (`c ∉ L`, `τ c ∉ L`, `τ' c ∈ T`) are equinumerous;
* `num_C`, `num_H1`, `num_H2` — Step 2: the numberings `ρ : T → range k`, `κ : L → range k` of the
  rows and columns of a row plan, which put the forbidden cells `(d, d)` (`d ∈ T ∩ L`) into the
  zero pattern of the constant plan, of an H1 plan or of an H2 plan.

## Provenance

`ai_research_notes/k24free/FABLE_SI_PATHS.md`, §4 (Lemma P, Steps 1–3), refereed in
`ai_research_notes/k24free/REFEREE_SI_PATHS.md` (§3, with its Fix 2 on the H1 numbering)
(2026-11 AI research collaboration on this repository).

Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc

open Finset

/-! ### Building bijections -/

/-- Extending a bijection by one point. -/
theorem bijOn_ite {A B : Finset ℕ} {a b : ℕ} (ha : a ∈ A) (hb : b ∈ B) {σ : ℕ → ℕ}
    (hσ : Set.BijOn σ (A.erase a : Set ℕ) (B.erase b : Set ℕ)) :
    Set.BijOn (fun x => if x = a then b else σ x) (A : Set ℕ) (B : Set ℕ) := by
  have hmap : ∀ x ∈ A, x ≠ a → σ x ∈ B.erase b := fun x hx h =>
    mem_coe.mp (hσ.mapsTo (mem_coe.mpr (mem_erase.mpr ⟨h, hx⟩)))
  refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun z hz => ?_⟩
  · rw [mem_coe] at hx ⊢
    simp only
    split_ifs with h
    · exact hb
    · exact mem_of_mem_erase (hmap x hx h)
  · rw [mem_coe] at hx hy
    simp only at hxy
    by_cases h1 : x = a <;> by_cases h2 : y = a
    · rw [h1, h2]
    · rw [ite_eq_left h1, ite_eq_right h2] at hxy
      exact absurd hxy.symm (ne_of_mem_erase (hmap y hy h2))
    · rw [ite_eq_right h1, ite_eq_left h2] at hxy
      exact absurd hxy (ne_of_mem_erase (hmap x hx h1))
    · rw [ite_eq_right h1, ite_eq_right h2] at hxy
      exact hσ.injOn (mem_coe.mpr (mem_erase.mpr ⟨h1, hx⟩))
        (mem_coe.mpr (mem_erase.mpr ⟨h2, hy⟩)) hxy
  · rw [mem_coe] at hz
    by_cases h : z = b
    · exact ⟨a, mem_coe.mpr ha, by simp [h]⟩
    · obtain ⟨x, hx, hxz⟩ := hσ.surjOn (mem_coe.mpr (mem_erase.mpr ⟨h, hz⟩))
      have hx' := mem_erase.mp (mem_coe.mp hx)
      exact ⟨x, mem_coe.mpr hx'.2, by simp [hx'.1, hxz]⟩

theorem exists_bijOn_of_card {A B : Finset ℕ} (h : A.card = B.card) :
    ∃ σ : ℕ → ℕ, Set.BijOn σ (A : Set ℕ) (B : Set ℕ) := by
  obtain ⟨σ, hσ, _⟩ := exists_bij_fix h
  exact ⟨σ, hσ⟩

theorem exists_num_zero {k : ℕ} {A : Finset ℕ} (hA : A.card = k) {a : ℕ} (ha : a ∈ A) :
    ∃ ρ : ℕ → ℕ, Set.BijOn ρ (A : Set ℕ) (range k : Set ℕ) ∧ ρ a = 0 := by
  have hk : 1 ≤ k := by rw [← hA]; exact card_pos.mpr ⟨a, ha⟩
  obtain ⟨σ, hσ⟩ := exists_bijOn_of_card (A := A.erase a) (B := (range k).erase 0)
    (by rw [card_erase_of_mem ha, card_erase_of_mem (mem_range.mpr (by omega)), card_range, hA])
  exact ⟨_, bijOn_ite ha (mem_range.mpr (by omega)) hσ, by simp⟩

theorem exists_num_zero_one {k : ℕ} {A : Finset ℕ} (hA : A.card = k) {a a' : ℕ} (ha : a ∈ A)
    (ha' : a' ∈ A) (hne : a' ≠ a) :
    ∃ ρ : ℕ → ℕ, Set.BijOn ρ (A : Set ℕ) (range k : Set ℕ) ∧ ρ a = 0 ∧ ρ a' = 1 := by
  have h2 : 2 ≤ k := by
    rw [← hA]
    have := card_le_card (show ({a, a'} : Finset ℕ) ⊆ A from by
      intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
    rwa [card_pair hne.symm] at this
  have ha'1 : a' ∈ A.erase a := mem_erase.mpr ⟨hne, ha'⟩
  have h1 : (1 : ℕ) ∈ (range k).erase 0 := mem_erase.mpr ⟨one_ne_zero, mem_range.mpr (by omega)⟩
  obtain ⟨σ, hσ⟩ := exists_bijOn_of_card (A := (A.erase a).erase a') (B := ((range k).erase 0).erase 1)
    (by rw [card_erase_of_mem ha'1, card_erase_of_mem ha, card_erase_of_mem h1,
      card_erase_of_mem (mem_range.mpr (by omega)), card_range, hA])
  have hρ1 := bijOn_ite ha'1 h1 hσ
  refine ⟨_, bijOn_ite ha (mem_range.mpr (by omega)) hρ1, by simp, ?_⟩
  simp [hne]

/-- The transposition of `0` and `1`. -/
def swap01 (i : ℕ) : ℕ := if i = 0 then 1 else if i = 1 then 0 else i

theorem swap01_swap01 (i : ℕ) : swap01 (swap01 i) = i := by
  unfold swap01
  by_cases h0 : i = 0
  · subst h0; simp
  · by_cases h1 : i = 1
    · subst h1; simp
    · simp [h0, h1]

theorem swap01_of_ne {i : ℕ} (h0 : i ≠ 0) (h1 : i ≠ 1) : swap01 i = i := by
  simp [swap01, h0, h1]

theorem bijOn_swap01 {k : ℕ} (hk : 2 ≤ k) : Set.BijOn swap01 (range k : Set ℕ) (range k : Set ℕ) := by
  have hmap : Set.MapsTo swap01 (range k : Set ℕ) (range k : Set ℕ) := by
    intro i hi
    rw [mem_coe, mem_range] at hi ⊢
    unfold swap01
    split_ifs <;> omega
  exact Set.InvOn.bijOn ⟨fun i _ => swap01_swap01 i, fun i _ => swap01_swap01 i⟩ hmap hmap

/-- A bijection `L → T` fixing `L ∩ T` and sending a prescribed `l₀ ∈ L ∖ T` to a prescribed
`r₁ ∈ T ∖ L`. -/
theorem exists_bij_fix_pt {T L : Finset ℕ} (h : L.card = T.card) {l₀ r₁ : ℕ} (hl₀ : l₀ ∈ L)
    (hl₀T : l₀ ∉ T) (hr₁ : r₁ ∈ T) (hr₁L : r₁ ∉ L) :
    ∃ σ : ℕ → ℕ, Set.BijOn σ (L : Set ℕ) (T : Set ℕ) ∧ (∀ e ∈ L, e ∈ T → σ e = e) ∧ σ l₀ = r₁ := by
  obtain ⟨σ, hσ, hfix⟩ := exists_bij_fix (S := L.erase l₀) (T := T.erase r₁)
    (by rw [card_erase_of_mem hl₀, card_erase_of_mem hr₁, h])
  refine ⟨_, bijOn_ite hl₀ hr₁ hσ, fun e he heT => ?_, by simp⟩
  have h1 : e ≠ l₀ := fun h' => hl₀T (h' ▸ heT)
  have h2 : e ≠ r₁ := fun h' => hr₁L (h' ▸ he)
  simp only [h1, ite_false]
  exact hfix e (mem_erase.mpr ⟨h1, he⟩) (mem_erase.mpr ⟨h2, heT⟩)

/-! ### The numberings of a row plan -/

/-- A row of constant type. -/
theorem num_C {k : ℕ} {T L : Finset ℕ} (hT : T.card = k) (hL : L.card = k) {r₀ l₀ : ℕ}
    (hr₀ : r₀ ∈ T) (hl₀ : l₀ ∈ L) (h1 : r₀ ∈ L → r₀ = l₀) (h2 : l₀ ∈ T → l₀ = r₀) :
    ∃ ρ κ : ℕ → ℕ, Set.BijOn ρ (T : Set ℕ) (range k : Set ℕ) ∧
      Set.BijOn κ (L : Set ℕ) (range k : Set ℕ) ∧ ρ r₀ = 0 ∧ κ l₀ = 0 ∧
      ∀ d ∈ T, d ∈ L → ρ d = κ d := by
  obtain ⟨σ, hσ, hfix, hσl⟩ : ∃ σ : ℕ → ℕ, Set.BijOn σ (L : Set ℕ) (T : Set ℕ) ∧
      (∀ e ∈ L, e ∈ T → σ e = e) ∧ σ l₀ = r₀ := by
    by_cases hl₀T : l₀ ∈ T
    · obtain ⟨σ, hσ, hfix⟩ := exists_bij_fix (hL.trans hT.symm)
      exact ⟨σ, hσ, hfix, by rw [hfix l₀ hl₀ hl₀T, h2 hl₀T]⟩
    · have hr₀L : r₀ ∉ L := fun h' => hl₀T (h1 h' ▸ hr₀)
      exact exists_bij_fix_pt (hL.trans hT.symm) hl₀ hl₀T hr₀ hr₀L
  obtain ⟨ρ, hρ, hρ0⟩ := exists_num_zero hT hr₀
  refine ⟨ρ, ρ ∘ σ, hρ, hρ.comp hσ, hρ0, by simp [hσl, hρ0], fun d hd hdL => ?_⟩
  simp [hfix d hdL hd]

/-- A row of type H1: the special row `r₀ = τ c` is a common colour, the special column `l₀ = c`
is not in `T`; then `κ r₀ = 1`. -/
theorem num_H1 {k : ℕ} {T L : Finset ℕ} (hT : T.card = k) (hL : L.card = k) {r₀ l₀ : ℕ}
    (hr₀ : r₀ ∈ T) (hr₀L : r₀ ∈ L) (hl₀ : l₀ ∈ L) (hl₀T : l₀ ∉ T) :
    ∃ ρ κ : ℕ → ℕ, Set.BijOn ρ (T : Set ℕ) (range k : Set ℕ) ∧
      Set.BijOn κ (L : Set ℕ) (range k : Set ℕ) ∧ ρ r₀ = 0 ∧ κ l₀ = 0 ∧ κ r₀ = 1 ∧
      ∀ d ∈ T, d ∈ L → d ≠ r₀ → ρ d = κ d := by
  -- an element of `T ∖ L`
  obtain ⟨r₁, hr₁⟩ : (T \ L).Nonempty := by
    rw [← card_pos]
    have h1 := card_sdiff_add_card_inter T L
    have h2 := card_sdiff_add_card_inter L T
    rw [inter_comm] at h2
    have : 0 < (L \ T).card := card_pos.mpr ⟨l₀, mem_sdiff.mpr ⟨hl₀, hl₀T⟩⟩
    omega
  obtain ⟨hr₁T, hr₁L⟩ := mem_sdiff.mp hr₁
  have hk : 2 ≤ k := by
    rw [← hT]
    have := card_le_card (show ({r₀, r₁} : Finset ℕ) ⊆ T from by
      intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
    rwa [card_pair (fun h => hr₁L (by rw [← h]; exact hr₀L))] at this
  obtain ⟨σ, hσ, hfix, hσl⟩ := exists_bij_fix_pt (hL.trans hT.symm) hl₀ hl₀T hr₁T hr₁L
  obtain ⟨ρ, hρ, hρ0, hρ1⟩ := exists_num_zero_one hT hr₀ hr₁T (fun h => hr₁L (by rw [h]; exact hr₀L))
  refine ⟨ρ, swap01 ∘ ρ ∘ σ, hρ, (bijOn_swap01 hk).comp (hρ.comp hσ), hρ0, ?_, ?_, ?_⟩
  · simp [hσl, hρ1, swap01]
  · simp [hfix r₀ hr₀L hr₀, hρ0, swap01]
  · intro d hd hdL hdr
    simp only [Function.comp, hfix d hdL hd]
    refine (swap01_of_ne (fun h => hdr ?_) (fun h => ?_)).symm
    · exact hρ.injOn (mem_coe.mpr hd) (mem_coe.mpr hr₀) (h.trans hρ0.symm)
    · have := hρ.injOn (mem_coe.mpr hd) (mem_coe.mpr hr₁T) (h.trans hρ1.symm)
      exact hr₁L (this ▸ hdL)

/-- A row of type H2 (the transpose of H1): the special column `l₀ = τ' c` is a common colour,
the special row `r₀ = τ c` is not in `L`; then `ρ l₀ = 1`. -/
theorem num_H2 {k : ℕ} {T L : Finset ℕ} (hT : T.card = k) (hL : L.card = k) {r₀ l₀ : ℕ}
    (hr₀ : r₀ ∈ T) (hr₀L : r₀ ∉ L) (hl₀ : l₀ ∈ L) (hl₀T : l₀ ∈ T) :
    ∃ ρ κ : ℕ → ℕ, Set.BijOn ρ (T : Set ℕ) (range k : Set ℕ) ∧
      Set.BijOn κ (L : Set ℕ) (range k : Set ℕ) ∧ ρ r₀ = 0 ∧ κ l₀ = 0 ∧ ρ l₀ = 1 ∧
      ∀ d ∈ T, d ∈ L → d ≠ l₀ → ρ d = κ d := by
  obtain ⟨κ, ρ, hκ, hρ, hκ0, hρ0, hρ1, hfix⟩ := num_H1 hL hT hl₀ hl₀T hr₀ hr₀L
  exact ⟨ρ, κ, hρ, hκ, hρ0, hκ0, hρ1, fun d hd hdL hne => (hfix d hdL hd hne).symm⟩

/-! ### The bijection `τ'` and the count of exposed rows -/

section TauP

variable {S T L : Finset ℕ} {τ : ℕ → ℕ}

/-- **Step 1.** A bijection `τ' : S → L` fixing `S ∩ L` that agrees with `τ` on the colours
`c ∈ S ∖ L` with `τ c ∈ L`. -/
theorem exists_tauP (hS : S.card = L.card) (hτ : Set.BijOn τ (S : Set ℕ) (T : Set ℕ))
    (hτI : ∀ c ∈ S, c ∈ T → τ c = c) :
    ∃ τ' : ℕ → ℕ, Set.BijOn τ' (S : Set ℕ) (L : Set ℕ) ∧ (∀ c ∈ S, c ∈ L → τ' c = c) ∧
      ∀ c ∈ S, c ∉ L → τ c ∈ L → τ' c = τ c := by
  set X := S.filter (fun c => c ∉ L ∧ τ c ∈ L) with hX
  have hXS : X ⊆ S := filter_subset _ _
  have hinjX : Set.InjOn τ (X : Set ℕ) := hτ.injOn.mono (by simpa using hXS)
  have himgL : X.image τ ⊆ L := by
    intro e he
    obtain ⟨c, hc, rfl⟩ := mem_image.mp he
    exact (mem_filter.mp hc).2.2
  have himgS : ∀ e ∈ X.image τ, e ∉ S := by
    intro e he heS
    obtain ⟨c, hc, rfl⟩ := mem_image.mp he
    obtain ⟨hcS, hcL, hτc⟩ := mem_filter.mp hc
    have hcT : c ∉ T := fun h => hcL (hτI c hcS h ▸ hτc)
    exact tau_not_mem hτ hτI hcS (fun h => hcL (h ▸ hτc)) heS
  have hcard : (S \ X).card = (L \ X.image τ).card := by
    rw [card_sdiff_of_subset hXS, card_sdiff_of_subset himgL, card_image_of_injOn hinjX, hS]
  obtain ⟨σ, hσ, hfix⟩ := exists_bij_fix hcard
  refine ⟨fun c => if c ∈ X then τ c else σ c, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro c hc
    rw [mem_coe] at hc ⊢
    simp only
    split_ifs with h
    · exact (mem_filter.mp h).2.2
    · exact (mem_sdiff.mp (mem_coe.mp (hσ.mapsTo (mem_coe.mpr (mem_sdiff.mpr ⟨hc, h⟩))))).1
  · intro c hc c' hc' h
    rw [mem_coe] at hc hc'
    simp only at h
    by_cases h1 : c ∈ X <;> by_cases h2 : c' ∈ X
    · rw [ite_eq_left h1, ite_eq_left h2] at h
      exact hτ.injOn (mem_coe.mpr hc) (mem_coe.mpr hc') h
    · rw [ite_eq_left h1, ite_eq_right h2] at h
      have := (mem_sdiff.mp (mem_coe.mp (hσ.mapsTo (mem_coe.mpr (mem_sdiff.mpr ⟨hc', h2⟩))))).2
      exact absurd (h ▸ mem_image_of_mem τ h1) this
    · rw [ite_eq_right h1, ite_eq_left h2] at h
      have := (mem_sdiff.mp (mem_coe.mp (hσ.mapsTo (mem_coe.mpr (mem_sdiff.mpr ⟨hc, h1⟩))))).2
      exact absurd (h.symm ▸ mem_image_of_mem τ h2) this
    · rw [ite_eq_right h1, ite_eq_right h2] at h
      exact hσ.injOn (mem_coe.mpr (mem_sdiff.mpr ⟨hc, h1⟩))
        (mem_coe.mpr (mem_sdiff.mpr ⟨hc', h2⟩)) h
  · intro e he
    rw [mem_coe] at he
    by_cases h : e ∈ X.image τ
    · obtain ⟨c, hc, rfl⟩ := mem_image.mp h
      exact ⟨c, mem_coe.mpr (hXS hc), by simp [hc]⟩
    · obtain ⟨c, hc, hce⟩ := hσ.surjOn (mem_coe.mpr (mem_sdiff.mpr ⟨he, h⟩))
      have hc' := mem_sdiff.mp (mem_coe.mp hc)
      exact ⟨c, mem_coe.mpr hc'.1, by simp [hc'.2, hce]⟩
  · intro c hc hcL
    have hcX : c ∉ X := fun h => (mem_filter.mp h).2.1 hcL
    have hcI : c ∉ X.image τ := fun h => himgS c h hc
    simp only [hcX, ite_false]
    exact hfix c (mem_sdiff.mpr ⟨hc, hcX⟩) (mem_sdiff.mpr ⟨hcL, hcI⟩)
  · intro c hc hcL hτc
    have : c ∈ X := mem_filter.mpr ⟨hc, hcL, hτc⟩
    simp [this]

/-- **Step 3.** The rows of type H1 and of type H2 are equinumerous. -/
theorem card_H1_eq_H2 (hτ : Set.BijOn τ (S : Set ℕ) (T : Set ℕ))
    (hτI : ∀ c ∈ S, c ∈ T → τ c = c) {τ' : ℕ → ℕ} (hτ' : Set.BijOn τ' (S : Set ℕ) (L : Set ℕ))
    (hτ'I : ∀ c ∈ S, c ∈ L → τ' c = c) (hτ'X : ∀ c ∈ S, c ∉ L → τ c ∈ L → τ' c = τ c) :
    (S.filter fun c => c ∈ L ∧ c ∉ T ∧ τ c ∈ L).card =
      (S.filter fun c => c ∉ L ∧ τ c ∉ L ∧ τ' c ∈ T).card := by
  set H1 := S.filter fun c => c ∈ L ∧ c ∉ T ∧ τ c ∈ L
  set H2 := S.filter fun c => c ∉ L ∧ τ c ∉ L ∧ τ' c ∈ T
  have hi1 : Set.InjOn τ (H1 : Set ℕ) := hτ.injOn.mono (fun x hx => (mem_filter.mp (mem_coe.mp hx)).1)
  have hi2 : Set.InjOn τ' (H2 : Set ℕ) := hτ'.injOn.mono (fun x hx => (mem_filter.mp (mem_coe.mp hx)).1)
  rw [← card_image_of_injOn hi1, ← card_image_of_injOn hi2]
  congr 1
  ext q
  simp only [mem_image, H1, H2, mem_filter]
  constructor
  · rintro ⟨p, ⟨hpS, hpL, hpT, hτp⟩, rfl⟩
    have hqT : τ p ∈ T := hτ.mapsTo (mem_coe.mpr hpS)
    have hqS : τ p ∉ S := tau_not_mem hτ hτI hpS (fun h => hpT (h ▸ hqT))
    obtain ⟨c, hcS, hcq⟩ := hτ'.surjOn (mem_coe.mpr hτp)
    rw [mem_coe] at hcS
    have hcL : c ∉ L := fun h => hqS (by rw [← hcq, hτ'I c hcS h]; exact hcS)
    have hτc : τ c ∉ L := by
      intro h
      have := hτ.injOn (mem_coe.mpr hcS) (mem_coe.mpr hpS) ((hτ'X c hcS hcL h).symm.trans hcq)
      exact hcL (this ▸ hpL)
    exact ⟨c, ⟨hcS, hcL, hτc, hcq ▸ hqT⟩, hcq⟩
  · rintro ⟨c, ⟨hcS, hcL, hτc, hqT⟩, rfl⟩
    have hqL : τ' c ∈ L := hτ'.mapsTo (mem_coe.mpr hcS)
    have hqS : τ' c ∉ S := by
      intro h
      have := hτ'.injOn (mem_coe.mpr h) (mem_coe.mpr hcS) (hτ'I _ h hqL)
      exact hcL (this ▸ hqL)
    obtain ⟨p, hpS, hpq⟩ := hτ.surjOn (mem_coe.mpr hqT)
    rw [mem_coe] at hpS
    have hpT : p ∉ T := fun h => hqS (by rw [← hpq, hτI p hpS h]; exact hpS)
    have hpL : p ∈ L := by
      by_contra h
      have := hτ'.injOn (mem_coe.mpr hpS) (mem_coe.mpr hcS)
        ((hτ'X p hpS h (hpq ▸ hqL)).trans hpq)
      exact hτc (this ▸ (hpq ▸ hqL))
    exact ⟨p, ⟨hpS, hpL, hpT, hpq ▸ hqL⟩, hpq⟩

end TauP

end Outerplanar.Wecc
