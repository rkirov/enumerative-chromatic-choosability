/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Defs

/-!
# The three-root criterion for `K₃,₃`

The side `{p₀, p₁, p₂}` of `K₃,₃` is independent and its removal leaves three single vertices
`q₁, q₂, q₃`. Label the three root lists by one `k`-set `Λ` through bijections `x i : Λ → L pᵢ`.
The law of the root labels in a uniform `k`-colouring gives the triple `t = (a, b, c)` the weight
`om k t = (k - #{a, b, c})³` (over `PP = Σ_t om k t = P(K₃,₃, k)`), and one weighted AM–GM over
triples reduces weighted `k`-ECC to one inequality for each `qⱼ`.

* `OV k h` — the **one-vertex inequality** for an abstract structure: labels `Λ`, colours `Y`, and
  `h i a y` says that the label `a` in position `i` forbids the colour `y`;
* `OV.mono` — it only gets easier when `h` shrinks;
* `sum_equivariant` — averaging over the symmetric group of the labels;
* `K33_of_OV` — the criterion: `OV` for the three structures `x i a = y`, `y ∈ L qⱼ`, gives
  the weighted inequality for `K₃,₃`.

## Provenance

`ai_research_notes/k24free/FABLE_R19B_K33.md`, §2 (Theorem 3R) and §3.1 (monotonicity), refereed
in `ai_research_notes/k24free/REFEREE_R19B.md`, §1 (2026-12 AI research collaboration on this
repository).

Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc

open Finset

/-- `K₃,₃`, with roots `inl i` and pieces `inr j`. -/
abbrev K33 : SimpleGraph (Fin 3 ⊕ Fin 3) := completeBipartiteGraph (Fin 3) (Fin 3)

instance : DecidableRel K33.Adj := fun v w =>
  decidable_of_iff _ (Iff.of_eq (completeBipartiteGraph_adj (Fin 3) (Fin 3) v w).symm)

namespace ThreeRoot

/-! ### The weights of label triples -/

section Weights

variable {Λ Λ' : Type} [DecidableEq Λ] [DecidableEq Λ']

/-- `k - #{a, b, c}`. -/
def mm (k : ℕ) (a b c : Λ) : ℕ :=
  if a = b then (if b = c then k - 1 else k - 2) else if a = c ∨ b = c then k - 2 else k - 3

/-- The weight `(k - #{a, b, c})³` of a triple. -/
def om (k : ℕ) (t : Λ × Λ × Λ) : ℝ := (mm k t.1 t.2.1 t.2.2 : ℝ) ^ 3

theorem mm_map (k : ℕ) {e : Λ → Λ'} (he : Function.Injective e) (a b c : Λ) :
    mm k (e a) (e b) (e c) = mm k a b c := by
  simp [mm, he.eq_iff]

theorem mm_pos {k : ℕ} (hk : 4 ≤ k) (a b c : Λ) : 0 < mm k a b c := by
  unfold mm; split_ifs <;> omega

theorem om_pos {k : ℕ} (hk : 4 ≤ k) (t : Λ × Λ × Λ) : 0 < om k t := by
  have := mm_pos hk t.1 t.2.1 t.2.2
  unfold om; positivity

theorem om_nonneg (k : ℕ) (t : Λ × Λ × Λ) : 0 ≤ om k t := by
  unfold om; positivity

/-- The action of a bijection of labels on triples. -/
def tri (e : Λ ≃ Λ') : Λ × Λ × Λ ≃ Λ' × Λ' × Λ' := e.prodCongr (e.prodCongr e)

@[simp] theorem tri_apply (e : Λ ≃ Λ') (t : Λ × Λ × Λ) : tri e t = (e t.1, e t.2.1, e t.2.2) := rfl

theorem om_tri (k : ℕ) (e : Λ ≃ Λ') (t : Λ × Λ × Λ) : om k (tri e t) = om k t := by
  simp [om, mm_map k e.injective]

variable [Fintype Λ] [Fintype Λ']

/-- The total weight, `P(K₃,₃, k)` when `Λ` has `k` elements. -/
def PP (k : ℕ) (Λ : Type) [DecidableEq Λ] [Fintype Λ] : ℝ := ∑ t : Λ × Λ × Λ, om k t

theorem PP_congr (k : ℕ) (e : Λ ≃ Λ') : PP k Λ = PP k Λ' := by
  unfold PP
  exact Fintype.sum_equiv (tri e) _ _ fun t => (om_tri k e t).symm

theorem PP_pos {k : ℕ} (hk : 4 ≤ k) [Nonempty Λ] : 0 < PP k Λ :=
  Finset.sum_pos (fun t _ => om_pos hk t) univ_nonempty

/-- **Averaging over the labels.** -/
theorem sum_equivariant (K : Λ → Λ × Λ × Λ → ℝ)
    (hK : ∀ (e : Λ ≃ Λ) a t, K (e a) (tri e t) = K a t) (a : Λ) :
    (Fintype.card Λ : ℝ) * ∑ t, K a t = ∑ b, ∑ t, K b t := by
  have h : ∀ b, ∑ t, K b t = ∑ t, K a t := by
    intro b
    refine (Fintype.sum_equiv (tri (Equiv.swap a b)) _ _ fun t => ?_).symm
    have := hK (Equiv.swap a b) a t
    rw [Equiv.swap_apply_left] at this
    exact this.symm
  rw [Finset.sum_congr rfl fun b _ => h b]
  simp

/-- Every coordinate of the law `om / PP` is uniform. -/
theorem sum_om_coord {k : ℕ} (hΛ : Fintype.card Λ = k) (hk : 1 ≤ k) (F : Λ × Λ × Λ → Λ)
    (hF : ∀ (e : Λ ≃ Λ) t, F (tri e t) = e (F t)) (g : Λ → ℝ) :
    ∑ t, om k t * g (F t) = PP k Λ / k * ∑ a, g a := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have h1 : ∀ a, ∑ t, (if F t = a then om k t else 0) = PP k Λ / k := by
    intro a
    have h := sum_equivariant (fun a t => if F t = a then om k t else 0)
      (fun e a t => by simp only [hF, om_tri, e.injective.eq_iff]) a
    have h2 : ∑ b, ∑ t, (if F t = b then om k t else 0) = PP k Λ := by
      rw [Finset.sum_comm]; simp [PP]
    rw [h2, hΛ] at h
    rw [← h]; field_simp
  rw [Finset.mul_sum]
  calc ∑ t, om k t * g (F t) = ∑ t, ∑ a, (if F t = a then om k t else 0) * g a := by
        refine Finset.sum_congr rfl fun t _ => ?_
        simp
    _ = ∑ a, (∑ t, if F t = a then om k t else 0) * g a := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ = _ := Finset.sum_congr rfl fun a _ => by rw [h1]

end Weights

/-! ### The one-vertex inequality -/

section OneVertex

variable {Λ Λ' Y Y' : Type} [DecidableEq Λ] [DecidableEq Λ'] [Fintype Λ] [Fintype Λ']
  [Fintype Y] [Fintype Y']

/-- The triple `t` forbids the colour `y`. -/
def Hit (h : Fin 3 → Λ → Y → Prop) (t : Λ × Λ × Λ) (y : Y) : Prop :=
  h 0 t.1 y ∨ h 1 t.2.1 y ∨ h 2 t.2.2 y

open Classical in
/-- The weight of the colours allowed by `t`. -/
noncomputable def allow (h : Fin 3 → Λ → Y → Prop) (w : Y → ℝ) (t : Λ × Λ × Λ) : ℝ :=
  ∑ y, if Hit h t y then 0 else w y

theorem allow_pos {h : Fin 3 → Λ → Y → Prop} {w : Y → ℝ} (hw : ∀ y, 0 < w y) {t : Λ × Λ × Λ}
    (ht : ∃ y, ¬ Hit h t y) : 0 < allow h w t := by
  classical
  obtain ⟨y, hy⟩ := ht
  refine Finset.sum_pos' (fun z _ => ?_) ⟨y, mem_univ _, ?_⟩
  · split_ifs
    exacts [le_rfl, (hw z).le]
  · rw [ite_eq_right hy]; exact hw y

/-- **The one-vertex inequality** for the structure `h`, together with nonemptiness of the allowed
sets. -/
def OV (k : ℕ) (h : Fin 3 → Λ → Y → Prop) : Prop :=
  (∀ t, ∃ y, ¬ Hit h t y) ∧ ∀ w : Y → ℝ, (∀ y, 0 < w y) →
    ∑ t : Λ × Λ × Λ, om k t * Real.log (mm k t.1 t.2.1 t.2.2)
        + PP k Λ / k * ∑ y, Real.log (w y)
      ≤ ∑ t, om k t * Real.log (allow h w t)

/-- **Monotonicity and transport.** -/
theorem OV.mono {k : ℕ} {h : Fin 3 → Λ → Y → Prop} {h' : Fin 3 → Λ' → Y' → Prop} (H : OV k h')
    (eR : Λ ≃ Λ') (eC : Y ≃ Y') (hh : ∀ i a y, h i a y → h' i (eR a) (eC y)) : OV k h := by
  classical
  have hhit : ∀ t y, Hit h t y → Hit h' (tri eR t) (eC y) := by
    rintro t y (h0 | h0 | h0)
    · exact Or.inl (hh _ _ _ h0)
    · exact Or.inr (Or.inl (hh _ _ _ h0))
    · exact Or.inr (Or.inr (hh _ _ _ h0))
  refine ⟨fun t => ?_, fun w hw => ?_⟩
  · obtain ⟨y, hy⟩ := H.1 (tri eR t)
    exact ⟨eC.symm y, fun hc => hy (by simpa using hhit _ _ hc)⟩
  have key := H.2 (fun y => w (eC.symm y)) (fun y => hw _)
  have e1 : ∑ t, om k t * Real.log (mm k t.1 t.2.1 t.2.2)
      = ∑ t : Λ' × Λ' × Λ', om k t * Real.log (mm k t.1 t.2.1 t.2.2) :=
    Fintype.sum_equiv (tri eR) _ _ fun t => by
      rw [om_tri]; simp [mm_map k eR.injective]
  have e2 : ∑ y, Real.log (w (eC.symm y)) = ∑ y, Real.log (w y) :=
    Fintype.sum_equiv eC.symm _ _ fun _ => rfl
  rw [e1, PP_congr k eR, ← e2]
  refine key.trans ?_
  rw [← Equiv.sum_comp (tri eR)]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [om_tri]
  refine mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) (om_nonneg _ _)
  · exact allow_pos (fun y => hw _) (H.1 _)
  · unfold allow
    rw [← Equiv.sum_comp eC]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases h1 : Hit h t y
    · rw [ite_eq_left h1, ite_eq_left (hhit _ _ h1)]
    · rw [ite_eq_right h1]
      split_ifs
      · exact (hw y).le
      · simp

end OneVertex

/-! ### The weighted count of `K₃,₃` -/

theorem K33_proper_iff (f : Fin 3 ⊕ Fin 3 → ℕ) :
    K33.IsProperColoring f ↔ ∀ j,
      ¬ (f (.inl 0) = f (.inr j) ∨ f (.inl 1) = f (.inr j) ∨ f (.inl 2) = f (.inr j)) := by
  constructor
  · rintro hf j (h | h | h)
    · exact hf (v := .inl 0) (w := .inr j) (by simp) h
    · exact hf (v := .inl 1) (w := .inr j) (by simp) h
    · exact hf (v := .inl 2) (w := .inr j) (by simp) h
  · intro h v w hvw
    rcases v with a | i <;> rcases w with b | j
    · simp at hvw
    · have := h j
      fin_cases a <;> simp_all
    · have := h i
      fin_cases b <;> simp_all [eq_comm]
    · simp at hvw

/-- Sums over assignments of `Fin 3 ⊕ Fin 3`. -/
theorem sum_piFinset_K33 (L : Fin 3 ⊕ Fin 3 → Finset ℕ) (g : (Fin 3 ⊕ Fin 3 → ℕ) → ℝ) :
    ∑ f ∈ Fintype.piFinset L, g f = ∑ c ∈ L (.inl 0) ×ˢ L (.inl 1) ×ˢ L (.inl 2),
      ∑ t ∈ Fintype.piFinset (fun i => L (.inr i)), g (Sum.elim ![c.1, c.2.1, c.2.2] t) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p => Sum.elim ![p.1.1, p.1.2.1, p.1.2.2] p.2)
    (fun f => ((f (.inl 0), f (.inl 1), f (.inl 2)), fun i => f (.inr i))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨c, d, e⟩, t⟩ hp
    simp only [mem_product, Fintype.mem_piFinset] at hp
    rw [Fintype.mem_piFinset]
    rintro (a | i)
    · fin_cases a
      · simpa using hp.1.1
      · simpa using hp.1.2.1
      · simpa using hp.1.2.2
    · simpa using hp.2 i
  · intro f hf
    rw [Fintype.mem_piFinset] at hf
    simp only [mem_product, Fintype.mem_piFinset]
    exact ⟨⟨hf _, hf _, hf _⟩, fun i => hf _⟩
  · rintro ⟨⟨c, d, e⟩, t⟩ _
    simp
  · intro f _
    funext v
    rcases v with a | i
    · fin_cases a <;> simp
    · simp
  · intro p _
    rfl

theorem wZ_K33 (L : Fin 3 ⊕ Fin 3 → Finset ℕ) (ω : Fin 3 ⊕ Fin 3 → ℕ → ℝ) :
    wZ K33 L ω = ∑ c ∈ L (.inl 0) ×ˢ L (.inl 1) ×ˢ L (.inl 2),
      ω (.inl 0) c.1 * ω (.inl 1) c.2.1 * ω (.inl 2) c.2.2 *
        ∏ j, ∑ y ∈ L (.inr j) with ¬ (c.1 = y ∨ c.2.1 = y ∨ c.2.2 = y), ω (.inr j) y := by
  rw [wZ, SimpleGraph.colorings, Finset.sum_filter, sum_piFinset_K33]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hset : (Fintype.piFinset fun i => L (.inr i)).filter
        (fun t => ∀ j, ¬ (c.1 = t j ∨ c.2.1 = t j ∨ c.2.2 = t j))
      = Fintype.piFinset fun j => (L (.inr j)).filter
          (fun y => ¬ (c.1 = y ∨ c.2.1 = y ∨ c.2.2 = y)) := by
    ext t
    simp only [mem_filter, Fintype.mem_piFinset, forall_and]
  rw [Finset.prod_univ_sum, ← hset, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have : K33.IsProperColoring (Sum.elim ![c.1, c.2.1, c.2.2] t) ↔
      ∀ j, ¬ (c.1 = t j ∨ c.2.1 = t j ∨ c.2.2 = t j) := by
    rw [K33_proper_iff]; simp
  simp only [this]
  split_ifs
  · simp [Fintype.prod_sum_type, Fin.prod_univ_three]
  · simp

section Roots

variable {Λ : Type} [DecidableEq Λ] [Fintype Λ]

/-- The count of `K₃,₃` in terms of label triples. -/
theorem wZ_K33_labels (L : Fin 3 ⊕ Fin 3 → Finset ℕ) (ω : Fin 3 ⊕ Fin 3 → ℕ → ℝ)
    (x : Fin 3 → Λ → ℕ) (hx : ∀ i, Function.Injective (x i))
    (hxL : ∀ i, univ.image (x i) = L (.inl i)) :
    wZ K33 L ω = ∑ t : Λ × Λ × Λ,
      ω (.inl 0) (x 0 t.1) * ω (.inl 1) (x 1 t.2.1) * ω (.inl 2) (x 2 t.2.2) *
        ∏ j, ∑ y ∈ L (.inr j) with ¬ (x 0 t.1 = y ∨ x 1 t.2.1 = y ∨ x 2 t.2.2 = y),
          ω (.inr j) y := by
  rw [wZ_K33]
  symm
  refine Finset.sum_bij (fun t _ => (x 0 t.1, x 1 t.2.1, x 2 t.2.2)) ?_ ?_ ?_ ?_
  · intro t _
    simp only [mem_product, ← hxL]
    exact ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _),
      mem_image_of_mem _ (mem_univ _)⟩
  · rintro ⟨a, b, c⟩ _ ⟨a', b', c'⟩ _ h
    simp only [Prod.mk.injEq] at h
    rw [hx 0 h.1, hx 1 h.2.1, hx 2 h.2.2]
  · rintro ⟨a, b, c⟩ h
    simp only [mem_product, ← hxL, mem_image, mem_univ, true_and] at h
    obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩, ⟨c', rfl⟩⟩ := h
    exact ⟨(a', b', c'), mem_univ _, rfl⟩
  · intro t _
    rfl

theorem card_allowed {k : ℕ} {a b c : ℕ} (ha : a < k) (hb : b < k) (hc : c < k) :
    ((range k).filter fun y => ¬ (a = y ∨ b = y ∨ c = y)).card = mm k a b c := by
  have h1 : (range k).filter (fun y => ¬ (a = y ∨ b = y ∨ c = y)) = range k \ {a, b, c} := by
    ext y
    simp only [mem_filter, mem_sdiff, mem_insert, mem_singleton, mem_range]
    grind
  have h2 : ({a, b, c} : Finset ℕ) ⊆ range k := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rw [mem_range]; omega
  rw [h1, card_sdiff_of_subset h2, card_range]
  unfold mm
  split_ifs with h3 h4 h4
  · subst h3 h4; simp
  · subst h3; simp [h4]
  · rcases h4 with rfl | rfl
    · rw [Finset.pair_comm b a]; simp [h3]
    · simp [h3]
  · push Not at h4
    rw [card_insert_of_notMem (by simp [h3, h4.1]), card_pair h4.2]

/-- The number of proper `k`-colourings of `K₃,₃`. -/
theorem colConst_K33 {k : ℕ} (hΛ : Fintype.card Λ = k) : (K33.colConst k : ℝ) = PP k Λ := by
  have e : Λ ≃ Fin k := Fintype.equivFinOfCardEq hΛ
  rw [PP_congr k e, SimpleGraph.colConst, ← wZ_one,
    wZ_K33_labels (Λ := Fin k) _ _ (fun _ a => (a : ℕ)) (fun _ => Fin.val_injective)
      (fun i => by ext y; simp [SimpleGraph.constList, Fin.exists_iff])]
  unfold PP om
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [SimpleGraph.constList, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [card_allowed t.1.2 t.2.1.2 t.2.2.2, mm_map k Fin.val_injective]
  simp

/-- **The three-root criterion for `K₃,₃`.** -/
theorem K33_of_OV {k : ℕ} (hk : 4 ≤ k) (L : Fin 3 ⊕ Fin 3 → Finset ℕ) (hL : ∀ v, (L v).card = k)
    (hΛ : Fintype.card Λ = k) (x : Fin 3 → Λ → ℕ) (hx : ∀ i, Function.Injective (x i))
    (hxL : ∀ i, univ.image (x i) = L (.inl i))
    (hov : ∀ j, OV k (fun i a (y : ↥(L (.inr j))) => x i a = y))
    (ω : Fin 3 ⊕ Fin 3 → ℕ → ℝ) (hω : ∀ v, ∀ c ∈ L v, 0 < ω v c) :
    (K33.colConst k : ℝ) * ∏ v, gmean (L v) (ω v) ≤ wZ K33 L ω := by
  classical
  have : Nonempty Λ := Fintype.card_pos_iff.mp (by omega)
  have hP := PP_pos (Λ := Λ) hk
  have hkpos : (0 : ℝ) < k := by positivity
  have hxm : ∀ i a, x i a ∈ L (.inl i) := fun i a => by
    rw [← hxL]; exact mem_image_of_mem _ (mem_univ _)
  -- the allowed sums
  set A : Fin 3 → Λ × Λ × Λ → ℝ := fun j t =>
    ∑ y ∈ L (.inr j) with ¬ (x 0 t.1 = y ∨ x 1 t.2.1 = y ∨ x 2 t.2.2 = y), ω (.inr j) y with hA
  have hAeq : ∀ j t, A j t = allow (fun i a (y : ↥(L (.inr j))) => x i a = y)
      (fun y => ω (.inr j) y) t := by
    intro j t
    simp only [hA, allow]
    rw [Finset.sum_filter, ← Finset.sum_coe_sort (L (.inr j))]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : x 0 t.1 = y ∨ x 1 t.2.1 = y ∨ x 2 t.2.2 = y
    · rw [ite_eq_right (not_not.mpr hy),
        ite_eq_left (show Hit (fun i a (y : ↥(L (.inr j))) => x i a = y) t y from hy)]
    · rw [ite_eq_left hy,
        ite_eq_right (show ¬ Hit (fun i a (y : ↥(L (.inr j))) => x i a = y) t y from hy)]
  have hApos : ∀ j t, 0 < A j t := by
    intro j t
    obtain ⟨y, hy⟩ := (hov j).1 t
    exact Finset.sum_pos (fun y hy => hω _ _ (mem_filter.mp hy).1)
      ⟨y, mem_filter.mpr ⟨y.2, hy⟩⟩
  set T : Λ × Λ × Λ → ℝ := fun t =>
    ω (.inl 0) (x 0 t.1) * ω (.inl 1) (x 1 t.2.1) * ω (.inl 2) (x 2 t.2.2) * ∏ j, A j t with hT
  have hTpos : ∀ t, 0 < T t := fun t =>
    mul_pos (mul_pos (mul_pos (hω _ _ (hxm _ _)) (hω _ _ (hxm _ _))) (hω _ _ (hxm _ _)))
      (Finset.prod_pos fun j _ => hApos j t)
  have hZ : wZ K33 L ω = ∑ t, T t := wZ_K33_labels L ω x hx hxL
  have hg := gibbs univ (fun t => om k t / PP k Λ) T
    (fun t _ => div_nonneg (om_nonneg _ _) hP.le)
    (by rw [← Finset.sum_div]; exact div_self hP.ne') (fun t _ _ => hTpos t)
    (fun t _ => (hTpos t).le)
  -- expand the logarithms
  have hlog : ∀ t ∈ (univ : Finset (Λ × Λ × Λ)),
      om k t / PP k Λ * Real.log (T t / (om k t / PP k Λ)) =
      (om k t * Real.log (ω (.inl 0) (x 0 t.1)) + om k t * Real.log (ω (.inl 1) (x 1 t.2.1))
        + om k t * Real.log (ω (.inl 2) (x 2 t.2.2))
        + ∑ j, om k t * Real.log (A j t)
        - 3 * (om k t * Real.log (mm k t.1 t.2.1 t.2.2)) + om k t * Real.log (PP k Λ))
          / PP k Λ := by
    intro t _
    have hm : (0 : ℝ) < mm k t.1 t.2.1 t.2.2 := by exact_mod_cast mm_pos hk _ _ _
    have e1 : Real.log (om k t) = 3 * Real.log (mm k t.1 t.2.1 t.2.2) := by
      rw [om, Real.log_pow]; norm_num
    rw [Real.log_div (hTpos t).ne' (div_pos (om_pos hk t) hP).ne',
      Real.log_div (om_pos hk t).ne' hP.ne', e1, hT]
    simp only
    rw [Real.log_mul (mul_pos (mul_pos (hω _ _ (hxm _ _)) (hω _ _ (hxm _ _)))
      (hω _ _ (hxm _ _))).ne' (Finset.prod_pos fun j _ => hApos j t).ne',
      Real.log_mul (mul_pos (hω _ _ (hxm _ _)) (hω _ _ (hxm _ _))).ne' (hω _ _ (hxm _ _)).ne',
      Real.log_mul (hω _ _ (hxm _ _)).ne' (hω _ _ (hxm _ _)).ne',
      Real.log_prod (fun j _ => (hApos j t).ne'), ← Finset.mul_sum]
    ring
  rw [Finset.sum_congr rfl hlog, ← Finset.sum_div] at hg
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hg
  have hroot : ∀ i, ∑ a, Real.log (ω (.inl i) (x i a)) = k * Real.log (gmean (L (.inl i)) (ω (.inl i))) := by
    intro i
    rw [log_gmean, hL, mul_inv_cancel_left₀ hkpos.ne', ← hxL i,
      Finset.sum_image fun a _ b _ h => hx i h]
  rw [sum_om_coord hΛ (by omega) (fun t => t.1) (fun _ _ => rfl)
      (fun a => Real.log (ω (.inl 0) (x 0 a))),
    sum_om_coord hΛ (by omega) (fun t => t.2.1) (fun _ _ => rfl)
      (fun a => Real.log (ω (.inl 1) (x 1 a))),
    sum_om_coord hΛ (by omega) (fun t => t.2.2) (fun _ _ => rfl)
      (fun a => Real.log (ω (.inl 2) (x 2 a))), hroot, hroot, hroot, ← Finset.sum_mul] at hg
  have hpiece : ∀ j, ∑ t : Λ × Λ × Λ, om k t * Real.log (mm k t.1 t.2.1 t.2.2)
      + PP k Λ * Real.log (gmean (L (.inr j)) (ω (.inr j)))
      ≤ ∑ t, om k t * Real.log (A j t) := by
    intro j
    have h := (hov j).2 (fun y => ω (.inr j) y) (fun y => hω _ _ y.2)
    rw [Finset.sum_coe_sort (L (.inr j)) (fun y => Real.log (ω (.inr j) y))] at h
    simp only [← hAeq] at h
    rw [log_gmean, hL]
    refine le_trans (le_of_eq ?_) h
    ring
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin 3))) => hpiece j
  rw [Finset.sum_add_distrib, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_comm] at hsum
  rw [colConst_K33 hΛ, hZ]
  have hGpos : ∀ v, 0 < gmean (L v) (ω v) := fun v => gmean_pos _ _
  rw [← Real.log_le_log_iff (mul_pos hP (Finset.prod_pos fun v _ => hGpos v))
    (Finset.sum_pos (fun t _ => hTpos t) univ_nonempty),
    Real.log_mul hP.ne' (Finset.prod_pos fun v _ => hGpos v).ne',
    Real.log_prod (fun v _ => (hGpos v).ne'), Fintype.sum_sum_type, Fin.sum_univ_three]
  refine le_trans ?_ hg
  rw [le_div_iff₀ hP]
  have e0 : ∑ t : Λ × Λ × Λ, om k t = PP k Λ := rfl
  simp only [Finset.mul_sum] at hsum hg ⊢
  simp only [← Finset.mul_sum] at hsum ⊢
  rw [e0]
  have e2 : ∀ z : ℝ, PP k Λ / k * (k * z) = PP k Λ * z := fun z => by field_simp
  rw [e2, e2, e2]
  push_cast at hsum
  linarith

end Roots

end ThreeRoot

end Outerplanar.Wecc
