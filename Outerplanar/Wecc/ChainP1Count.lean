/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.ChainP1Role

/-!
# Theorem CH₁ for small `k`: counting the cells by class

The cells `(c, d) ∈ S × T` are sorted into *classes* (`Cls`) by the colours of `L` among `c, d`
and their roles: `oo` (neither in `L`), `sing r` (exactly one colour of `L`, of role `r`: one of
`c, d` in `L`, or `c = d ∈ L`) and `pair r₁ r₂` (`c ≠ d`, both in `L`). With the weights
`μ(c, d) = R` on the cells `(c, σ c)` and `1` elsewhere, we compute

* the class masses (`cells_sum`): `∑ μ Φ(cls) = ∑_κ M_κ Φ(κ)` with explicit `M_κ` (`massF`);
* the cells through one colour `z ∈ L` (`rowcol_eq`): their `μ`-weighted sum depends only on the
  role of `z`;
* hence, by double counting (`cells_sum_excl`), the column sums of a role-symmetric table:
  `N_ρ ∑_{z ∉ {c, d}} μ Φ(cls) = ∑_κ M_κ (N_ρ − mult_κ ρ) Φ(κ)`, `ρ` the role of `z`.

## Provenance

`ai_research_notes/k24free/FABLE_CHAINS.md`, §2.2 (Lemma RS and the role-symmetric dual of
Lemma D), refereed CORRECT in `ai_research_notes/k24free/REFEREE_CHAINS.md`.

Formalized by Claude.
-/

namespace Outerplanar.Wecc

open Finset Classical

/-- Classes of cells. -/
inductive Cls
  | oo
  | sing (r : Role)
  | pair (r₁ r₂ : Role)
  deriving DecidableEq

/-- The multiplicity of a role among the colours of a class. -/
def Cls.mult : Cls → Role → ℕ
  | .oo, _ => 0
  | .sing r, ρ => if ρ = r then 1 else 0
  | .pair r₁ r₂, ρ => (if ρ = r₁ then 1 else 0) + (if ρ = r₂ then 1 else 0)

/-- `0/1` indicator of a Boolean. -/
def ind (b : Bool) : ℝ := if b then 1 else 0

section
variable (S T L : Finset ℕ) (σ : ℕ → ℕ)

/-- The class of a cell. -/
noncomputable def cls (c d : ℕ) : Cls :=
  if c ∈ L then
    (if d ∈ L then (if c = d then .sing (role S T L σ c)
      else .pair (role S T L σ c) (role S T L σ d)) else .sing (role S T L σ c))
  else (if d ∈ L then .sing (role S T L σ d) else .oo)

/-- The roles present. -/
noncomputable def RLc : Finset Role := L.image (role S T L σ)

/-- `|S ∖ L|`, `|T ∖ L|` and the number of `c ∈ S ∖ L` with `σ c ∈ L`. -/
noncomputable def So : ℕ := (S \ L).card
noncomputable def To : ℕ := (T \ L).card
noncomputable def nIn : ℕ := ((S \ L).filter (fun c => σ c ∈ L)).card

/-- The cell weight. -/
noncomputable def mu (R : ℝ) (c d : ℕ) : ℝ := if σ c = d then R else 1

/-- The class masses. -/
noncomputable def massF (R : ℝ) : Cls → ℝ
  | .oo => (So S L : ℝ) * To T L + (R - 1) * ((So S L : ℝ) - nIn S L σ)
  | .sing r => (nRole S T L σ r : ℝ) * ((So S L : ℝ) * ind (rInT r) + (To T L : ℝ) * ind (rInS r)
      + ind (rInS r && rInT r) + (R - 1) * (ind (rFirstIn r) + ind (rInS r && !rHasNext r)))
  | .pair r₁ r₂ => ind (rInS r₁ && rInT r₂) * nRole S T L σ r₁ * nRole S T L σ r₂
      - (if r₁ = r₂ then ind (rInS r₁ && rInT r₁) * nRole S T L σ r₁ else 0)
      + (R - 1) * (if r₂ = rNext r₁ then ind (rHasNext r₁) * nRole S T L σ r₁ else 0)

end

section
variable {S T L : Finset ℕ} {σ : ℕ → ℕ}

local notation "rl" => role S T L σ

theorem sum_L_role (g : Role → ℝ) :
    ∑ e ∈ L, g (rl e) = ∑ r ∈ RLc S T L σ, (nRole S T L σ r : ℝ) * g r := by
  rw [← sum_fiberwise_of_maps_to (g := rl) (t := RLc S T L σ)
    (fun e he => mem_image_of_mem _ he)]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_congr rfl (g := fun _ => g r) (fun e he => by rw [(mem_filter.1 he).2]), sum_const,
    nsmul_eq_mul]
  rfl

theorem sum_L_filter_role (p : Role → Bool) (g : Role → ℝ) :
    ∑ e ∈ L.filter (fun e => p (rl e) = true), g (rl e) =
      ∑ r ∈ RLc S T L σ, (nRole S T L σ r : ℝ) * (ind (p r) * g r) := by
  rw [sum_filter, ← sum_L_role]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : p (rl e) = true <;> simp [ind, h]

theorem filter_S_mem_L : S.filter (· ∈ L) = L.filter (fun e => rInS (rl e) = true) := by
  ext e
  simp only [mem_filter]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, (mem_S_iff_role h2).1 h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨(mem_S_iff_role h1).2 h2, h1⟩

theorem filter_T_mem_L (hmaps : Set.MapsTo σ (S : Set ℕ) (T : Set ℕ)) :
    T.filter (· ∈ L) = L.filter (fun e => rInT (rl e) = true) := by
  ext e
  simp only [mem_filter]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, (mem_T_iff_role hmaps h2).1 h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨(mem_T_iff_role hmaps h1).2 h2, h1⟩

theorem sum_split_L (A : Finset ℕ) (f : ℕ → ℝ) :
    ∑ x ∈ A, f x = ∑ x ∈ A \ L, f x + ∑ x ∈ A.filter (· ∈ L), f x := by
  rw [← sum_filter_add_sum_filter_not A (· ∈ L), add_comm, sdiff_eq_filter]

/-- The inner sum over `d ∈ T` for `c ∉ L`. -/
theorem inner_out (hmaps : Set.MapsTo σ (S : Set ℕ) (T : Set ℕ)) (Φ : Cls → ℝ) {c : ℕ}
    (hc : c ∉ L) :
    ∑ d ∈ T, Φ (cls S T L σ c d) = (To T L : ℝ) * Φ .oo +
      ∑ r ∈ RLc S T L σ, (nRole S T L σ r : ℝ) * (ind (rInT r) * Φ (.sing r)) := by
  rw [sum_split_L (L := L), filter_T_mem_L hmaps, ← sum_L_filter_role]
  congr 1
  · rw [sum_congr rfl (g := fun _ => Φ .oo) (fun d hd => by
      simp [cls, hc, (mem_sdiff.1 hd).2]), sum_const, nsmul_eq_mul]
    rfl
  · exact sum_congr rfl fun d hd => by simp [cls, hc, (mem_filter.1 hd).1]

/-- The inner sum over `d ∈ T` for `c ∈ L`. -/
theorem inner_in (hmaps : Set.MapsTo σ (S : Set ℕ) (T : Set ℕ)) (Φ : Cls → ℝ) {c : ℕ}
    (hc : c ∈ L) :
    ∑ d ∈ T, Φ (cls S T L σ c d) = (To T L : ℝ) * Φ (.sing (rl c)) +
      ∑ r ∈ RLc S T L σ, (nRole S T L σ r : ℝ) * (ind (rInT r) * Φ (.pair (rl c) r)) +
      ind (rInT (rl c)) * (Φ (.sing (rl c)) - Φ (.pair (rl c) (rl c))) := by
  rw [sum_split_L (L := L), filter_T_mem_L hmaps, add_assoc]
  congr 1
  · rw [sum_congr rfl (g := fun _ => Φ (.sing (rl c))) (fun d hd => by
      simp [cls, hc, (mem_sdiff.1 hd).2]), sum_const, nsmul_eq_mul]
    rfl
  · rw [← sum_L_filter_role (p := rInT) (g := fun r => Φ (.pair (rl c) r))]
    have : ∀ d ∈ L.filter (fun e => rInT (rl e) = true), Φ (cls S T L σ c d) =
        Φ (.pair (rl c) (rl d)) + (if d = c then Φ (.sing (rl c)) - Φ (.pair (rl c) (rl c))
          else 0) := by
      intro d hd
      by_cases h : d = c
      · subst h; simp [cls, hc]
      · simp [cls, hc, (mem_filter.1 hd).1, Ne.symm h, h]
    rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq']
    congr 1
    by_cases h : rInT (rl c) = true
    · simp [ind, h, mem_filter, hc]
    · simp [ind, h, mem_filter]

/-- The class of `(c, σ c)` for `c ∈ S ∩ L`. -/
theorem cls_sigma_in (hσ : Set.BijOn σ (S : Set ℕ) (T : Set ℕ)) (hch : ChainType S T σ)
    {c : ℕ} (hS : c ∈ S) (hc : c ∈ L) :
    cls S T L σ c (σ c) =
      if rHasNext (rl c) then .pair (rl c) (rNext (rl c)) else .sing (rl c) := by
  by_cases hl : σ c = c
  · have h1 : rHasNext (rl c) = false := by
      rw [role_loop ⟨hS, hl⟩]; rfl
    simp [cls, hc, hl, h1]
  by_cases hL : σ c ∈ L
  · have hi : Inn S L σ c (σ c) := ⟨hS, hc, hL, rfl, Ne.symm hl⟩
    have h1 : rHasNext (rl c) = true := hasNext_iff_role.2 ⟨_, hi⟩
    rw [ite_eq_left h1, ← role_inn hσ.injOn hσ.mapsTo hch hi]
    simp [cls, hc, hL, Ne.symm hl]
  · have h1 : rHasNext (rl c) = false := by
      rw [← Bool.not_eq_true, hasNext_iff_role]
      rintro ⟨d, hd⟩
      exact hL (hd.2.2.2.1 ▸ hd.2.2.1)
    simp [cls, hc, hL, h1]

/-- The class of `(c, σ c)` for `c ∈ S ∖ L`. -/
theorem cls_sigma_out {c : ℕ} (hc : c ∉ L) :
    cls S T L σ c (σ c) = if σ c ∈ L then .sing (rl (σ c)) else .oo := by
  by_cases h : σ c ∈ L <;> simp [cls, hc, h]

theorem ind_and (a b : Bool) : ind (a && b) = ind a * ind b := by
  cases a <;> cases b <;> simp [ind]

theorem rInS_of_hasNext {r : Role} (h : rHasNext r = true) : rInS r = true := by
  simp only [rHasNext, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  simp [rInS, h.2]

theorem rInT_of_firstIn {r : Role} (h : rFirstIn r = true) : rInT r = true := by
  simp only [rFirstIn, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  simp [rInT, h.2]

theorem rNext_mem_RLc {r : Role} (hr : r ∈ RLc S T L σ) (h : rHasNext r = true)
    (hσ : Set.BijOn σ (S : Set ℕ) (T : Set ℕ)) (hch : ChainType S T σ) :
    rNext r ∈ RLc S T L σ := by
  obtain ⟨e, he, rfl⟩ := mem_image.1 hr
  obtain ⟨d, hd⟩ := hasNext_iff_role.1 h
  exact mem_image.2 ⟨d, hd.2.2.1, role_inn hσ.injOn hσ.mapsTo hch hd⟩

/-- The `μ`-weighted row of `c ∈ S`. -/
theorem row_mu (hσ : Set.BijOn σ (S : Set ℕ) (T : Set ℕ)) (R : ℝ) (Φ : Cls → ℝ) {c : ℕ}
    (hc : c ∈ S) : ∑ d ∈ T, mu σ R c d * Φ (cls S T L σ c d) =
      ∑ d ∈ T, Φ (cls S T L σ c d) + (R - 1) * Φ (cls S T L σ c (σ c)) := by
  have : ∀ d ∈ T, mu σ R c d * Φ (cls S T L σ c d) =
      Φ (cls S T L σ c d) + (if σ c = d then (R - 1) * Φ (cls S T L σ c d) else 0) := by
    intro d _; unfold mu; split_ifs <;> ring
  rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq,
    ite_eq_left (show σ c ∈ T from hσ.mapsTo hc)]

/-- The colours `σ c ∈ L` with `c ∈ S ∖ L` are the first colours of the paths with `a = 1`. -/
theorem sum_firstIn (hσ : Set.BijOn σ (S : Set ℕ) (T : Set ℕ)) (g : ℕ → ℝ) :
    ∑ c ∈ (S \ L).filter (fun c => σ c ∈ L), g (σ c) =
      ∑ e ∈ L.filter (fun e => rFirstIn (rl e) = true), g e := by
  refine sum_nbij σ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro c hc
    simp only [mem_filter, mem_sdiff] at hc ⊢
    exact ⟨hc.2, (firstIn_iff hσ hc.2 (hσ.mapsTo hc.1.1)).1 ⟨c, hc.1.1, hc.1.2, rfl⟩⟩
  · intro a ha b hb hab
    exact hσ.injOn (mem_sdiff.1 (mem_filter.1 ha).1).1 (mem_sdiff.1 (mem_filter.1 hb).1).1 hab
  · intro e he
    simp only [coe_filter, Set.mem_ofPred_eq] at he
    have hT : e ∈ T := (mem_T_iff_role hσ.mapsTo he.1).2 (rInT_of_firstIn he.2)
    obtain ⟨c, hc, hcL, rfl⟩ := (firstIn_iff hσ he.1 hT).2 he.2
    exact ⟨c, by simp [hc, hcL, he.1], rfl⟩

/-- The rows of `c ∈ S ∖ L`, summed. -/
theorem rows_out (hσ : Set.BijOn σ (S : Set ℕ) (T : Set ℕ)) (R : ℝ) (Φ : Cls → ℝ) :
    ∑ c ∈ S \ L, ∑ d ∈ T, mu σ R c d * Φ (cls S T L σ c d) =
      (So S L : ℝ) * ((To T L : ℝ) * Φ .oo +
        ∑ r ∈ RLc S T L σ, (nRole S T L σ r : ℝ) * (ind (rInT r) * Φ (.sing r))) +
      (R - 1) * (((So S L : ℝ) - nIn S L σ) * Φ .oo +
        ∑ r ∈ RLc S T L σ, (nRole S T L σ r : ℝ) * (ind (rFirstIn r) * Φ (.sing r))) := by
  rw [sum_congr rfl (fun c hc => row_mu hσ R Φ (mem_sdiff.1 hc).1), sum_add_distrib]
  congr 1
  · rw [sum_congr rfl (fun c hc => inner_out hσ.mapsTo Φ (mem_sdiff.1 hc).2), sum_const,
      nsmul_eq_mul]
    rfl
  · rw [← mul_sum, sum_congr rfl (fun c hc => by rw [cls_sigma_out (mem_sdiff.1 hc).2])]
    congr 1
    simp only [apply_ite Φ]
    rw [sum_ite, sum_firstIn hσ (fun e => Φ (.sing (rl e))),
      sum_L_filter_role (S := S) (T := T) (σ := σ) (p := rFirstIn) (g := fun r => Φ (.sing r)),
      sum_const,
      nsmul_eq_mul, add_comm]
    congr 1
    have h := card_filter_add_card_filter_not (s := S \ L) (fun c => σ c ∈ L)
    have : (((S \ L).filter (fun c => ¬ σ c ∈ L)).card : ℝ) = (So S L : ℝ) - nIn S L σ := by
      unfold So nIn; rw [← h]; push_cast; ring
    rw [this]

/-- The rows of `c ∈ S ∩ L`, summed. -/
theorem rows_in (hσ : Set.BijOn σ (S : Set ℕ) (T : Set ℕ)) (hch : ChainType S T σ) (R : ℝ)
    (Φ : Cls → ℝ) :
    ∑ c ∈ S.filter (· ∈ L), ∑ d ∈ T, mu σ R c d * Φ (cls S T L σ c d) =
      ∑ r ∈ RLc S T L σ, (nRole S T L σ r : ℝ) * (ind (rInS r) * ((To T L : ℝ) * Φ (.sing r) +
        ∑ r₂ ∈ RLc S T L σ, (nRole S T L σ r₂ : ℝ) * (ind (rInT r₂) * Φ (.pair r r₂)) +
        ind (rInT r) * (Φ (.sing r) - Φ (.pair r r)) +
        (R - 1) * Φ (if rHasNext r then .pair r (rNext r) else .sing r))) := by
  rw [sum_congr rfl (fun c hc => by
    rw [row_mu hσ R Φ (mem_filter.1 hc).1, inner_in hσ.mapsTo Φ (mem_filter.1 hc).2,
      cls_sigma_in hσ hch (mem_filter.1 hc).1 (mem_filter.1 hc).2]),
    filter_S_mem_L (T := T) (σ := σ)]
  exact sum_L_filter_role (p := rInS) (g := fun r => (To T L : ℝ) * Φ (.sing r) +
    ∑ r₂ ∈ RLc S T L σ, (nRole S T L σ r₂ : ℝ) * (ind (rInT r₂) * Φ (.pair r r₂)) +
    ind (rInT r) * (Φ (.sing r) - Φ (.pair r r)) +
    (R - 1) * Φ (if rHasNext r then .pair r (rNext r) else .sing r))

/-- **The class masses.** -/
theorem cells_sum (hσ : Set.BijOn σ (S : Set ℕ) (T : Set ℕ)) (hch : ChainType S T σ) (R : ℝ)
    (Φ : Cls → ℝ) :
    ∑ c ∈ S, ∑ d ∈ T, mu σ R c d * Φ (cls S T L σ c d) =
      massF S T L σ R .oo * Φ .oo + ∑ r ∈ RLc S T L σ, (massF S T L σ R (.sing r) * Φ (.sing r)
        + ∑ r₂ ∈ RLc S T L σ, massF S T L σ R (.pair r r₂) * Φ (.pair r r₂)) := by
  have hpair : ∀ r ∈ RLc S T L σ, ∑ r₂ ∈ RLc S T L σ, massF S T L σ R (.pair r r₂) *
      Φ (.pair r r₂) = ind (rInS r) * nRole S T L σ r * ∑ r₂ ∈ RLc S T L σ,
        (nRole S T L σ r₂ : ℝ) * (ind (rInT r₂) * Φ (.pair r r₂))
      - ind (rInS r && rInT r) * nRole S T L σ r * Φ (.pair r r)
      + (R - 1) * (ind (rHasNext r) * nRole S T L σ r * Φ (.pair r (rNext r))) := by
    intro r hr
    have e1 : ∀ r₂, massF S T L σ R (.pair r r₂) * Φ (.pair r r₂) =
        ind (rInS r) * nRole S T L σ r * ((nRole S T L σ r₂ : ℝ) * (ind (rInT r₂) *
          Φ (.pair r r₂)))
        - (if r = r₂ then ind (rInS r && rInT r) * nRole S T L σ r * Φ (.pair r r) else 0)
        + (if r₂ = rNext r then (R - 1) * (ind (rHasNext r) * nRole S T L σ r *
          Φ (.pair r (rNext r))) else 0) := by
      intro r₂
      simp only [massF, ind_and]
      by_cases h1 : r = r₂
      · subst h1
        by_cases h2 : r = rNext r
        · simp only [↓reduceIte, ← h2]; ring
        · simp only [↓reduceIte, h2]; ring
      · by_cases h2 : r₂ = rNext r
        · subst h2; simp only [↓reduceIte, h1]; ring
        · simp only [h1, h2, ↓reduceIte]; ring
    rw [sum_congr rfl (fun r₂ _ => e1 r₂), sum_add_distrib, sum_sub_distrib, ← mul_sum,
      sum_ite_eq, sum_ite_eq', ite_eq_left hr]
    by_cases h : rHasNext r = true
    · rw [ite_eq_left (rNext_mem_RLc hr h hσ hch)]
    · simp [ind, h]
  conv_rhs => rw [sum_congr rfl (fun r hr => by rw [hpair r hr])]
  rw [sum_split_L (L := L), rows_out hσ R Φ, rows_in hσ hch R Φ]
  have per : ∀ r ∈ RLc S T L σ,
      (So S L : ℝ) * ((nRole S T L σ r : ℝ) * (ind (rInT r) * Φ (.sing r))) +
      (R - 1) * ((nRole S T L σ r : ℝ) * (ind (rFirstIn r) * Φ (.sing r))) +
      (nRole S T L σ r : ℝ) * (ind (rInS r) * ((To T L : ℝ) * Φ (.sing r) +
        ∑ r₂ ∈ RLc S T L σ, (nRole S T L σ r₂ : ℝ) * (ind (rInT r₂) * Φ (.pair r r₂)) +
        ind (rInT r) * (Φ (.sing r) - Φ (.pair r r)) +
        (R - 1) * Φ (if rHasNext r then .pair r (rNext r) else .sing r))) =
      massF S T L σ R (.sing r) * Φ (.sing r) + (ind (rInS r) * nRole S T L σ r *
        ∑ r₂ ∈ RLc S T L σ, (nRole S T L σ r₂ : ℝ) * (ind (rInT r₂) * Φ (.pair r r₂))
      - ind (rInS r && rInT r) * nRole S T L σ r * Φ (.pair r r)
      + (R - 1) * (ind (rHasNext r) * nRole S T L σ r * Φ (.pair r (rNext r)))) := by
    intro r _
    simp only [massF, ind_and]
    by_cases h : rHasNext r = true
    · simp only [h, rInS_of_hasNext h, ↓reduceIte, Bool.not_true]
      simp only [ind, Bool.false_eq_true, ↓reduceIte]; ring
    · simp only [Bool.not_eq_true] at h
      simp only [h, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      simp only [ind, Bool.false_eq_true, ↓reduceIte]; ring
  rw [← sum_congr rfl per, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
  simp only [massF]
  ring

/-! ### Rows and the cells through one colour -/

theorem sum_excl (f : ℕ → ℝ) (c d : ℕ) :
    ∑ z ∈ L.filter (fun z => z ≠ c ∧ z ≠ d), f z = ∑ z ∈ L, f z
      - (if c ∈ L then f c else 0) - (if d ∈ L ∧ d ≠ c then f d else 0) := by
  have h1 : L.filter (fun z => z ≠ c ∧ z ≠ d) = (L.erase c).erase d := by
    ext z; simp only [mem_filter, mem_erase]; tauto
  rw [h1]
  by_cases hc : c ∈ L <;> by_cases hdc : d ∈ L ∧ d ≠ c
  · rw [sum_erase_eq_sub (mem_erase.2 ⟨hdc.2, hdc.1⟩), sum_erase_eq_sub hc]
    simp only [hc, hdc, ↓reduceIte, ne_eq, not_false_eq_true, and_self]
  · rw [erase_eq_of_notMem (fun h => hdc ⟨(mem_erase.1 h).2, (mem_erase.1 h).1⟩),
      sum_erase_eq_sub hc]
    simp only [hc, hdc, ↓reduceIte]; ring
  · rw [erase_eq_of_notMem hc, sum_erase_eq_sub hdc.1]
    simp only [hc, hdc, ↓reduceIte, ne_eq, not_false_eq_true, and_self]; ring
  · have hd : d ∉ L := fun h => hdc ⟨h, fun e => hc (e ▸ h)⟩
    rw [erase_eq_of_notMem hc, erase_eq_of_notMem hd]
    simp only [hc, hdc, ↓reduceIte]; ring

theorem mem_RLc {e : ℕ} (he : e ∈ L) : rl e ∈ RLc S T L σ := mem_image_of_mem _ he

/-- **Rows**: the colours of `L ∖ {c, d}` by role. -/
theorem row_role (g : Role → ℝ) (c d : ℕ) :
    ∑ z ∈ L.filter (fun z => z ≠ c ∧ z ≠ d), g (rl z) =
      ∑ ρ ∈ RLc S T L σ, ((nRole S T L σ ρ : ℝ) - (cls S T L σ c d).mult ρ) * g ρ := by
  rw [sum_excl, sum_L_role]
  simp only [sub_mul, sum_sub_distrib]
  have hm : ∑ ρ ∈ RLc S T L σ, ((cls S T L σ c d).mult ρ : ℝ) * g ρ =
      (if c ∈ L then g (rl c) else 0) + (if d ∈ L ∧ d ≠ c then g (rl d) else 0) := by
    by_cases hc : c ∈ L <;> by_cases hd : d ∈ L
    · by_cases hcd : c = d
      · subst hcd
        simp only [cls, hc, ↓reduceIte, Cls.mult, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
          ite_mul, one_mul, zero_mul, sum_ite_eq', mem_RLc hc, ne_eq, not_true_eq_false,
          and_false, add_zero]
      · simp only [cls, hc, hd, hcd, ↓reduceIte, Cls.mult, Nat.cast_add, Nat.cast_ite,
          Nat.cast_one, Nat.cast_zero, add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib,
          sum_ite_eq', mem_RLc hc, mem_RLc hd, ne_eq, Ne.symm hcd, not_false_eq_true, and_self]
    · simp only [cls, hc, hd, ↓reduceIte, Cls.mult, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        ite_mul, one_mul, zero_mul, sum_ite_eq', mem_RLc hc, false_and, add_zero]
    · simp only [cls, hc, hd, ↓reduceIte, Cls.mult, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        ite_mul, one_mul, zero_mul, sum_ite_eq', mem_RLc hd, zero_add, ne_eq, true_and]
      rw [ite_eq_left (fun (h : d = c) => hc (h ▸ hd))]
    · simp [cls, hc, hd, Cls.mult]
  rw [hm]; ring

/-- The number of colours of role `ρ` in `L ∖ {c, d}`. -/
theorem count_excl {ρ : Role} (hρ : ρ ∈ RLc S T L σ) (c d : ℕ) :
    (((L.filter (fun z => z ≠ c ∧ z ≠ d)).filter (fun z => rl z = ρ)).card : ℝ) =
      (nRole S T L σ ρ : ℝ) - (cls S T L σ c d).mult ρ := by
  have h := row_role (S := S) (T := T) (L := L) (σ := σ) (fun r => if r = ρ then (1 : ℝ) else 0) c d
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', hρ, ↓reduceIte] at h
  rw [← h, card_eq_sum_ones, Nat.cast_sum, sum_filter]
  simp

end

end Outerplanar.Wecc
