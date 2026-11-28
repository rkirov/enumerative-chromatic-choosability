/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.Defs
import Outerplanar.Loaded

/-!
# The automaton states in index form (milestone M2)

Enumerate the lists `S`, `T` at the ends of an edge by injective maps `α β : Fin 3 → ℕ`. A profile
`F` becomes the table `fun a b => F (α a) (β b)`, and what the states see of the lists is the
pattern `eqPat α β` of equal colours. The enumerations are arbitrary: they need not be aligned.

* `DomIdx`, `DomXIdx`, `HexBIdx` — D1, DX and S(B) for tables. The six-families of S(B) are the
  matchings `σ` compatible with the pattern (`Compat`, `gp` of `Outerplanar/Loaded.lean`): the
  cells `(a, σ b)` with `a ≠ b`;
* `dominant_of_idx` / `Dominant.idx`, `domX_of_idx` / `DomX.idx`, `hexB_of_idx` / `HexB.idx` —
  the translations both ways, for any pair of enumerations. For `hexB_of_idx` a matched
  six-family of the lists is carried to a compatible matching `σ = π₂ ∘ π₁⁻¹`, where `π₁`, `π₂`
  renumber its own (aligned) enumerations into `α`, `β`; `prod_offPair_perm` reorders the six cells;
* `rowM_enum` — the vertex profile `rowM` through enumerations.

Part of the formalization of the full outerplanar 3-ECC proof (agy, 2026-11-28 interactive session;
`ai_research_notes/OUTERPLANAR_FULL_3ECC_2026-11-28.md`). Formal statements new to this project;
formalized by Claude.
-/

namespace Outerplanar.Full

open Finset

/-! ### Patterns and the six cells of a matching -/

/-- The pattern of equal colours of two enumerations. -/
def eqPat (α β : Fin 3 → ℕ) : BMat := fun a b => decide (α a = β b)

/-- The index of an ordered pair of distinct indices in `offPair`. -/
def offIdx (a b : Fin 3) : Fin 6 :=
  if a = 0 then (if b = 1 then 0 else 1) else if a = 1 then (if b = 0 then 2 else 3)
  else (if b = 0 then 4 else 5)

theorem offPair_offIdx : ∀ a b : Fin 3, a ≠ b → offPair (offIdx a b) = (a, b) := by decide

/-- **The six cells, renumbered**: a bijection of the indices permutes the six pairs of distinct
indices. -/
theorem prod_offPair_perm {π : Fin 3 → Fin 3} (hπ : Function.Injective π)
    (f : Fin 3 → Fin 3 → ℝ) :
    ∏ k, f (π (offPair k).1) (π (offPair k).2) = ∏ k, f (offPair k).1 (offPair k).2 := by
  set τ : Fin 6 → Fin 6 := fun k => offIdx (π (offPair k).1) (π (offPair k).2) with hτ
  have hτk : ∀ k, offPair (τ k) = (π (offPair k).1, π (offPair k).2) := fun k =>
    offPair_offIdx _ _ fun e => offPair_ne k (hπ e)
  have hinj : Function.Injective τ := by
    intro k k' e
    have h := hτk k
    rw [e, hτk k'] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact offPair_injective _ _ (Prod.ext (hπ h1).symm (hπ h2).symm)
  have hbij : Function.Bijective τ := ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  rw [← hbij.prod_comp (fun k => f (offPair k).1 (offPair k).2)]
  refine prod_congr rfl fun k _ => ?_
  rw [hτk k]

/-! ### The states for tables -/

/-- D1 for a table: at least `A` on every pair of different colours. -/
def DomIdx (E : BMat) (w : Fin 3 → Fin 3 → ℝ) (A : ℝ) : Prop :=
  ∀ a b, E a b = false → A ≤ w a b

/-- Index `a` carries a common colour. -/
def rowHit (E : BMat) (a : Fin 3) : Bool := E a 0 || E a 1 || E a 2

/-- Index `b` carries a common colour. -/
def colHit (E : BMat) (b : Fin 3) : Bool := E 0 b || E 1 b || E 2 b

/-- The minimum of DX for a table. -/
noncomputable def dxIdx (E : BMat) (a b : Fin 3) : ℝ :=
  if rowHit E a = true ∧ colHit E b = true then 5 / 4
  else if rowHit E a = false ∧ colHit E b = false then 2 / 3 else 1

/-- DX for a table: two common colours, and at least `A · dxIdx` on every pair of different
colours. -/
def DomXIdx (E : BMat) (w : Fin 3 → Fin 3 → ℝ) (A : ℝ) : Prop :=
  (univ.filter fun a => rowHit E a = true).card = 2 ∧
    ∀ a b, E a b = false → A * dxIdx E a b ≤ w a b

/-- S(B) for a table: on every compatible matching the six cells have product at least `B A⁶`. -/
def HexBIdx (E : BMat) (w : Fin 3 → Fin 3 → ℝ) (A B : ℝ) : Prop :=
  ∀ σ, Compat σ E → B * A ^ 6 ≤ ∏ k, w (gp σ k).1 (gp σ k).2

/-! ### Translations -/

variable {S T : Finset ℕ} {F : ℕ → ℕ → ℝ} {A B : ℝ} {α β : Fin 3 → ℕ}

theorem eqPat_false {a b : Fin 3} : eqPat α β a b = false ↔ α a ≠ β b := by
  simp [eqPat]

theorem exists_idx (hS : S.card = 3) (hα : Function.Injective α) (hαm : ∀ a, α a ∈ S) {c : ℕ}
    (hc : c ∈ S) : ∃ a, α a = c := by
  rw [← image_enum hS hα hαm] at hc
  obtain ⟨a, -, ha⟩ := mem_image.mp hc
  exact ⟨a, ha⟩

theorem dominant_of_idx (hS : S.card = 3) (hT : T.card = 3) (hα : Function.Injective α)
    (hβ : Function.Injective β) (hαm : ∀ a, α a ∈ S) (hβm : ∀ b, β b ∈ T)
    (h : DomIdx (eqPat α β) (fun a b => F (α a) (β b)) A) : Dominant S T F A := by
  intro c hc d hd hcd
  obtain ⟨a, rfl⟩ := exists_idx hS hα hαm hc
  obtain ⟨b, rfl⟩ := exists_idx hT hβ hβm hd
  exact h a b (eqPat_false.mpr hcd)

theorem Dominant.idx (h : Dominant S T F A) (hαm : ∀ a, α a ∈ S) (hβm : ∀ b, β b ∈ T) :
    DomIdx (eqPat α β) (fun a b => F (α a) (β b)) A := fun a b hab =>
  h _ (hαm a) _ (hβm b) (eqPat_false.mp hab)

theorem rowHit_iff (hT : T.card = 3) (hβ : Function.Injective β) (hβm : ∀ b, β b ∈ T)
    (a : Fin 3) : rowHit (eqPat α β) a = true ↔ α a ∈ T := by
  rw [← image_enum hT hβ hβm]
  simp only [rowHit, eqPat, Bool.or_eq_true, decide_eq_true_eq, mem_image, mem_univ, true_and]
  constructor
  · rintro ((h | h) | h) <;> exact ⟨_, h.symm⟩
  · rintro ⟨b, hb⟩
    fin_cases b
    · exact Or.inl (Or.inl hb.symm)
    · exact Or.inl (Or.inr hb.symm)
    · exact Or.inr hb.symm

theorem colHit_iff (hS : S.card = 3) (hα : Function.Injective α) (hαm : ∀ a, α a ∈ S)
    (b : Fin 3) : colHit (eqPat α β) b = true ↔ β b ∈ S := by
  rw [← image_enum hS hα hαm]
  simp only [colHit, eqPat, Bool.or_eq_true, decide_eq_true_eq, mem_image, mem_univ, true_and]
  constructor
  · rintro ((h | h) | h) <;> exact ⟨_, h⟩
  · rintro ⟨a, ha⟩
    fin_cases a
    · exact Or.inl (Or.inl ha)
    · exact Or.inl (Or.inr ha)
    · exact Or.inr ha

theorem dxIdx_eq (hS : S.card = 3) (hT : T.card = 3) (hα : Function.Injective α)
    (hβ : Function.Injective β) (hαm : ∀ a, α a ∈ S) (hβm : ∀ b, β b ∈ T) (a b : Fin 3) :
    dxIdx (eqPat α β) a b = dxMin S T (α a) (β b) := by
  have h1 := rowHit_iff hT hβ hβm (α := α) a
  have h2 := colHit_iff hS hα hαm (β := β) b
  unfold dxIdx dxMin
  by_cases e1 : α a ∈ T <;> by_cases e2 : β b ∈ S
  · simp [h1.mpr e1, h2.mpr e2, e1, e2]
  · have : colHit (eqPat α β) b = false := by
      cases hc : colHit (eqPat α β) b
      · rfl
      · exact absurd (h2.mp hc) e2
    simp [h1.mpr e1, this, e1, e2]
  · have : rowHit (eqPat α β) a = false := by
      cases hc : rowHit (eqPat α β) a
      · rfl
      · exact absurd (h1.mp hc) e1
    simp [h2.mpr e2, this, e1, e2]
  · have r : rowHit (eqPat α β) a = false := by
      cases hc : rowHit (eqPat α β) a
      · rfl
      · exact absurd (h1.mp hc) e1
    have c : colHit (eqPat α β) b = false := by
      cases hc : colHit (eqPat α β) b
      · rfl
      · exact absurd (h2.mp hc) e2
    simp [r, c, e1, e2]

theorem card_rowHit (hS : S.card = 3) (hT : T.card = 3) (hα : Function.Injective α)
    (hβ : Function.Injective β) (hαm : ∀ a, α a ∈ S) (hβm : ∀ b, β b ∈ T) :
    (univ.filter fun a => rowHit (eqPat α β) a = true).card = (S ∩ T).card := by
  have e : S ∩ T = (univ.filter fun a => rowHit (eqPat α β) a = true).image α := by
    ext c
    simp only [mem_inter, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hc, hcT⟩
      obtain ⟨a, rfl⟩ := exists_idx hS hα hαm hc
      exact ⟨a, (rowHit_iff hT hβ hβm a).mpr hcT, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨hαm a, (rowHit_iff hT hβ hβm a).mp ha⟩
  rw [e, card_image_of_injective _ hα]

theorem domX_of_idx (hS : S.card = 3) (hT : T.card = 3) (hα : Function.Injective α)
    (hβ : Function.Injective β) (hαm : ∀ a, α a ∈ S) (hβm : ∀ b, β b ∈ T)
    (h : DomXIdx (eqPat α β) (fun a b => F (α a) (β b)) A) : DomX S T F A := by
  refine ⟨by rw [← card_rowHit hS hT hα hβ hαm hβm]; exact h.1, fun c hc d hd hcd => ?_⟩
  obtain ⟨a, rfl⟩ := exists_idx hS hα hαm hc
  obtain ⟨b, rfl⟩ := exists_idx hT hβ hβm hd
  rw [← dxIdx_eq hS hT hα hβ hαm hβm]
  exact h.2 a b (eqPat_false.mpr hcd)

theorem DomX.idx (h : DomX S T F A) (hS : S.card = 3) (hT : T.card = 3)
    (hα : Function.Injective α) (hβ : Function.Injective β) (hαm : ∀ a, α a ∈ S)
    (hβm : ∀ b, β b ∈ T) : DomXIdx (eqPat α β) (fun a b => F (α a) (β b)) A :=
  ⟨by rw [card_rowHit hS hT hα hβ hαm hβm]; exact h.1, fun a b hab => by
    rw [dxIdx_eq hS hT hα hβ hαm hβm]
    exact h.2 _ (hαm a) _ (hβm b) (eqPat_false.mp hab)⟩

/-- **S(B) from its index form**, for any pair of enumerations of the two lists. -/
theorem hexB_of_idx (hS : S.card = 3) (hT : T.card = 3) (hα : Function.Injective α)
    (hβ : Function.Injective β) (hαm : ∀ a, α a ∈ S) (hβm : ∀ b, β b ∈ T)
    (h : HexBIdx (eqPat α β) (fun a b => F (α a) (β b)) A B) : HexB S T F A B := by
  intro p q hm hpq
  obtain ⟨α₀, β₀, hα₀, hβ₀, hαm₀, hβm₀, hab⟩ := hm
  have hal : ∀ a b, α₀ a = β₀ b → a = b := by
    intro a b e
    by_contra hne
    obtain ⟨i, hi1, hi2⟩ := hab a b hne
    exact hpq i (by rw [hi1, hi2, e])
  obtain ⟨κ, hκb, hκ⟩ := matched_reindex hα₀ hβ₀ hab
  -- the renumberings of the six-family's enumerations into `α` and `β`
  choose π₁ hπ₁ using fun a => exists_idx hS hα hαm (hαm₀ a)
  choose π₂ hπ₂ using fun b => exists_idx hT hβ hβm (hβm₀ b)
  have hπ₁i : Function.Injective π₁ := fun a a' e => hα₀ (by rw [← hπ₁, ← hπ₁, e])
  have hπ₂i : Function.Injective π₂ := fun b b' e => hβ₀ (by rw [← hπ₂, ← hπ₂, e])
  have hπ₁b : Function.Bijective π₁ := ⟨hπ₁i, Finite.injective_iff_surjective.mp hπ₁i⟩
  have hπ₂b : Function.Bijective π₂ := ⟨hπ₂i, Finite.injective_iff_surjective.mp hπ₂i⟩
  set e₁ := Equiv.ofBijective π₁ hπ₁b
  set σ : Fin 3 → Fin 3 := fun c => π₂ (e₁.symm c) with hσ
  have hσπ : ∀ a, σ (π₁ a) = π₂ a := fun a => by
    simp only [hσ]
    rw [show π₁ a = e₁ a from rfl, Equiv.symm_apply_apply]
  have hσc : Compat σ (eqPat α β) := by
    refine ⟨fun c c' e => e₁.symm.injective (hπ₂i e), fun c d hcd => ?_⟩
    obtain ⟨a, rfl⟩ := hπ₁b.2 c
    obtain ⟨b, rfl⟩ := hπ₂b.2 d
    have e : α₀ a = β₀ b := by
      rw [← hπ₁, ← hπ₂]
      exact of_decide_eq_true hcd
    rw [hσπ, hal a b e]
  have key := h σ hσc
  have e1 : ∏ i, F (p i) (q i) = ∏ j, F (α₀ (offPair j).1) (β₀ (offPair j).2) := by
    rw [← hκb.prod_comp (fun i => F (p i) (q i))]
    simp only [(hκ _).1, (hκ _).2]
  have e2 : ∏ k, (fun a b => F (α a) (β b)) (gp σ k).1 (gp σ k).2
      = ∏ j, F (α₀ (offPair j).1) (β₀ (offPair j).2) := by
    simp only [gp]
    rw [← prod_offPair_perm hπ₁i (fun c d => F (α c) (β (σ d)))]
    simp only [hσπ, hπ₁, hπ₂]
  rw [e1, ← e2]
  exact key

/-- **S(B) in index form**, for any pair of enumerations of the two lists. -/
theorem HexB.idx (h : HexB S T F A B) (hα : Function.Injective α) (hβ : Function.Injective β)
    (hαm : ∀ a, α a ∈ S) (hβm : ∀ b, β b ∈ T) :
    HexBIdx (eqPat α β) (fun a b => F (α a) (β b)) A B := by
  rintro σ ⟨hσ, hc⟩
  have hm : Matched S T (fun k => α (offPair k).1) (fun k => β (σ (offPair k).2)) :=
    ⟨α, β ∘ σ, hα, hβ.comp hσ, hαm, fun b => hβm _, fun a b hab => by
      obtain ⟨i, hi⟩ := offPair_surj a b hab
      exact ⟨i, by show α (offPair i).1 = α a; rw [hi],
        by show β (σ (offPair i).2) = β (σ b); rw [hi]⟩⟩
  have hne : ∀ i, α (offPair i).1 ≠ β (σ (offPair i).2) := fun i e =>
    offPair_ne i (hσ (hc _ _ (decide_eq_true e)))
  exact h _ _ hm hne

/-- The vertex profile through enumerations. -/
theorem rowM_enum (hT : T.card = 3) (hβ : Function.Injective β) (hβm : ∀ b, β b ∈ T)
    (a : Fin 3) : rowM T F A (α a)
      = (∑ b, if eqPat α β a b = true then 0 else F (α a) (β b)) / (2 * A) := by
  unfold rowM
  congr 1
  rw [← image_enum hT hβ hβm, ← Finset.filter_ne' (univ.image β) (α a),
    Finset.sum_filter, Finset.sum_image fun x _ y _ e => hβ e]
  refine sum_congr rfl fun b _ => ?_
  by_cases h : α a = β b
  · simp [eqPat, h]
  · simp [eqPat, h, Ne.symm h]

end Outerplanar.Full
