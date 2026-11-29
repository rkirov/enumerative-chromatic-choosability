/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.LongEvenAlg

/-!
# Long faces with one S(3) side: the `⅔`-boost path (milestone M10b, L10.6–L10.8)

Component C8.3 of the automaton proof for an even face with one S(3) side. Long-face blueprint
(`ai_research_notes/OUTERPLANAR_LONG_FACES_LEAN_BLUEPRINT_2026-11-28.md`, L10.6–L10.8, round R14;
refereed correct in round R15). In aligned enumerations `γ, γ'` of the two lists of a D1 or DX
side, the side dominates `K + ⅔ · diag d`, where `d a` says that index `a` *changes*
(`γ a ≠ γ' a`; the GainBare convention, blueprint F-6): a changed diagonal cell is a proper cell,
worth `A` (D1) or `A · dxMin ≥ ⅔ A` (DX).

* `k23 d` — the table `K + ⅔ diag d`; `b23 z` — `K + ⅔ E_zz`;
* `m23 ds` — the product of the tables `k23 d` along a list of masks;
* `KDom23`, `Dominant.kDom23`, `DomX.kDom23` (L10.6);
* **`path_k23`**, **`path_w23`** (L10.7) — the generalizations of `path_kpow` and `path_w`: the
  bound is `∑ m23 ds₁ · Wt · m23 ds₂`, and the masks record which indices change on each arc
  (keep clauses: an index that never changes keeps its colour);
* `m23_ge_kpow`, `m23_ge_single` (L10.8) — `m23 ds ≥ K^{|ds|}`, and a mask true at `z` gives the
  boosted arc `K^p · b23 z · K^q`.

The automaton proof is agy's (2026-11-28 interactive session); the `⅔`-boost model and the case
split it serves are new in the R14 blueprint (refereed in R15). Formalized by Claude.
-/

namespace Outerplanar.Full

open Finset

/-! ### The tables -/

/-- `K + ⅔ · diag d`. -/
noncomputable def k23 (d : Fin 3 → Bool) (a b : Fin 3) : ℝ :=
  if a = b then (if d a = true then 2 / 3 else 0) else 1

/-- `K + ⅔ · E_zz`. -/
noncomputable def b23 (z : Fin 3) : Fin 3 → Fin 3 → ℝ := k23 fun a => decide (a = z)

/-- The product of the tables `k23 d` along a list of masks. -/
noncomputable def m23 : List (Fin 3 → Bool) → Fin 3 → Fin 3 → ℝ
  | [], a, b => if a = b then 1 else 0
  | d :: ds, a, b => ∑ s, k23 d a s * m23 ds s b

theorem m23_cons (d : Fin 3 → Bool) (ds : List (Fin 3 → Bool)) (a b : Fin 3) :
    m23 (d :: ds) a b = ∑ s, k23 d a s * m23 ds s b := rfl

theorem k23_nonneg (d : Fin 3 → Bool) (a b : Fin 3) : 0 ≤ k23 d a b := by
  unfold k23; split_ifs <;> norm_num

theorem k23_ge (d : Fin 3 → Bool) (a b : Fin 3) : (if a = b then 0 else 1) ≤ k23 d a b := by
  unfold k23; split_ifs <;> norm_num

theorem k23_diag_true {d : Fin 3 → Bool} {a : Fin 3} (h : d a = true) : k23 d a a = 2 / 3 := by
  simp [k23, h]

theorem k23_diag_false {d : Fin 3 → Bool} {a : Fin 3} (h : d a = false) : k23 d a a = 0 := by
  simp [k23, h]

theorem k23_off (d : Fin 3 → Bool) {a b : Fin 3} (h : a ≠ b) : k23 d a b = 1 := by
  simp [k23, h]

theorem b23_le_k23 {d : Fin 3 → Bool} {z : Fin 3} (hz : d z = true) (a b : Fin 3) :
    b23 z a b ≤ k23 d a b := by
  unfold b23
  by_cases hab : a = b
  · subst hab
    by_cases haz : a = z
    · subst haz; rw [k23_diag_true (by simp), k23_diag_true hz]
    · rw [k23_diag_false (by simp [haz])]
      exact k23_nonneg _ _ _
  · rw [k23_off _ hab, k23_off _ hab]

theorem m23_nonneg : ∀ (ds : List (Fin 3 → Bool)) (a b : Fin 3), 0 ≤ m23 ds a b
  | [], a, b => by simp only [m23]; split_ifs <;> norm_num
  | d :: ds, a, b => sum_nonneg fun s _ => mul_nonneg (k23_nonneg d a s) (m23_nonneg ds s b)

theorem m23_single (d : Fin 3 → Bool) (a b : Fin 3) : m23 [d] a b = k23 d a b := by
  rw [m23_cons]
  simp only [m23, Fin.sum_univ_three]
  fin_cases b <;> simp

/-- The bound of a face with one table side: `∑ m23 ds₁ · Wt · m23 ds₂`. -/
noncomputable def wm23 (ds₁ ds₂ : List (Fin 3 → Bool)) (Wt : Fin 3 → Fin 3 → ℝ) (a b : Fin 3) :
    ℝ :=
  ∑ x, ∑ y, m23 ds₁ a x * Wt x y * m23 ds₂ y b

theorem wm23_nil_nil (Wt : Fin 3 → Fin 3 → ℝ) (a b : Fin 3) : wm23 [] [] Wt a b = Wt a b := by
  simp only [wm23, m23, Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;> simp

theorem wm23_nil_left (ds₂ : List (Fin 3 → Bool)) (Wt : Fin 3 → Fin 3 → ℝ) (a b : Fin 3) :
    wm23 [] ds₂ Wt a b = ∑ y, Wt a y * m23 ds₂ y b := by
  simp only [wm23, m23, Fin.sum_univ_three]
  fin_cases a <;> simp

theorem wm23_cons (d : Fin 3 → Bool) (ds₁ ds₂ : List (Fin 3 → Bool)) (Wt : Fin 3 → Fin 3 → ℝ)
    (a b : Fin 3) : wm23 (d :: ds₁) ds₂ Wt a b = ∑ s, k23 d a s * wm23 ds₁ ds₂ Wt s b := by
  simp only [wm23, m23_cons, Fin.sum_univ_three]
  ring

theorem wm23_nonneg {Wt : Fin 3 → Fin 3 → ℝ} (h0 : ∀ x y, 0 ≤ Wt x y)
    (ds₁ ds₂ : List (Fin 3 → Bool)) (a b : Fin 3) : 0 ≤ wm23 ds₁ ds₂ Wt a b :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (m23_nonneg _ _ _) (h0 _ _)) (m23_nonneg _ _ _)

/-! ### Sides (L10.6) -/

/-- `W` dominates `A · (K + ⅔ · diag(changed))` in every pair of aligned enumerations. -/
def KDom23 (S T : Finset ℕ) (W : ℕ → ℕ → ℝ) (A : ℝ) : Prop :=
  ∀ α β : Fin 3 → ℕ, Function.Injective α → Function.Injective β → (∀ a, α a ∈ S) →
    (∀ b, β b ∈ T) → (∀ a b, β b = α a → a = b) →
    ∀ a b, A * k23 (fun a => decide (α a ≠ β a)) a b ≤ W (α a) (β b)

variable {S T : Finset ℕ} {W : ℕ → ℕ → ℝ} {A : ℝ}

theorem Dominant.kDom23 (h : Dominant S T W A) (hW0 : ∀ c d, 0 ≤ W c d) (hA : 0 ≤ A) :
    KDom23 S T W A := by
  intro α β hα hβ hαm hβm hal a b
  by_cases hab : a = b
  · subst hab
    by_cases hd : α a ≠ β a
    · have := h _ (hαm a) _ (hβm a) hd
      rw [k23_diag_true (decide_eq_true hd)]
      linarith
    · rw [k23_diag_false (decide_eq_false hd), mul_zero]
      exact hW0 (α a) (β a)
  · rw [k23_off _ hab, mul_one]
    exact Dominant.kDom h α β hα hβ hαm hβm hal a b hab

theorem DomX.kDom23 (hS : S.card = 3) (hT : T.card = 3) (h : DomX S T W A)
    (hW0 : ∀ c d, 0 ≤ W c d) (hA : 0 ≤ A) : KDom23 S T W A := by
  intro α β hα hβ hαm hβm hal a b
  by_cases hab : a = b
  · subst hab
    by_cases hd : α a ≠ β a
    · have := h.2 _ (hαm a) _ (hβm a) hd
      have h23 : (2 : ℝ) / 3 ≤ dxMin S T (α a) (β a) := by
        unfold dxMin; split_ifs <;> norm_num
      rw [k23_diag_true (decide_eq_true hd)]
      nlinarith
    · rw [k23_diag_false (decide_eq_false hd), mul_zero]
      exact hW0 (α a) (β a)
  · rw [k23_off _ hab, mul_one]
    exact h.kDom hS hT hA α β hα hβ hαm hβm hal a b hab

/-! ### Paths (L10.7) -/

/-- **A path of D1 and DX edges dominates `m23` of its masks**, in an enumeration of the last
list aligned along the path; an index whose mask is never true keeps its colour. -/
theorem path_k23 : ∀ (m : ℕ) (Lu Lv : Finset ℕ) (Li : Fin m → Finset ℕ), Lu.card = 3 →
    Lv.card = 3 → (∀ j, (Li j).card = 3) → ∀ (E : Fin (m + 1) → ℕ → ℕ → ℝ),
    (∀ j c d, 0 ≤ E j c d) → ∀ (A : Fin (m + 1) → ℝ), (∀ j, 0 ≤ A j) →
    (∀ j, KDom23 (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j)) →
    ∀ α : Fin 3 → ℕ, Function.Injective α → (∀ a, α a ∈ Lu) →
    ∃ (β : Fin 3 → ℕ) (ds : List (Fin 3 → Bool)), Function.Injective β ∧ (∀ b, β b ∈ Lv) ∧
      ds.length = m + 1 ∧ (∀ z, (∀ d ∈ ds, d z = false) → β z = α z) ∧
      ∀ a b, (∏ j, A j) * m23 ds a b ≤ faceSum Li (fun _ _ => 1) E (α a) (β b)
  | 0, Lu, Lv, Li, hLu, hLv, hLi, E, hE0, A, hA, hK, α, hα, hαm => by
    obtain ⟨β, hβ, hβm, hβa⟩ := exists_aligned hLv hα
    refine ⟨β, [fun a => decide (α a ≠ β a)], hβ, hβm, rfl, fun z hz => ?_, fun a b => ?_⟩
    · have := hz _ (List.mem_singleton_self _)
      simp only [decide_eq_false_iff_not, not_not] at this
      exact this.symm
    · rw [faceSum_zero, Fin.prod_univ_one, m23_single]
      have hK0 := hK 0
      rw [pathList_zero, pathList_one'] at hK0
      exact hK0 α β hα hβ hαm hβm (fun a b e => hβa b a e) a b
  | m + 1, Lu, Lv, Li, hLu, hLv, hLi, E, hE0, A, hA, hK, α, hα, hαm => by
    obtain ⟨γ, hγ, hγm, hγa⟩ := exists_aligned (hLi 0) hα
    obtain ⟨β, ds, hβ, hβm, hlen, hkeep, hb⟩ := path_k23 m (Li 0) Lv (Fin.tail Li) (hLi 0) hLv
      (fun j => hLi j.succ) (Fin.tail E) (fun j => hE0 j.succ) (Fin.tail A) (fun j => hA j.succ)
      (fun j => by
        have := hK j.succ
        rw [← Fin.succ_castSucc, ← pathList_tail Lu Lv Li, ← pathList_tail Lu Lv Li] at this
        exact this) γ hγ hγm
    refine ⟨β, (fun a => decide (α a ≠ γ a)) :: ds, hβ, hβm, by simp [hlen], fun z hz => ?_,
      fun a b => ?_⟩
    · have h0 := hz _ List.mem_cons_self
      simp only [decide_eq_false_iff_not, not_not] at h0
      rw [hkeep z fun d hd => hz d (List.mem_cons_of_mem _ hd), h0]
    · have hK0 := hK 0
      rw [pathList_zero, pathList_one] at hK0
      have hedge : ∀ s, A 0 * k23 (fun a => decide (α a ≠ γ a)) a s ≤ E 0 (α a) (γ s) :=
        fun s => hK0 α γ hα hγ hαm hγm (fun a b e => hγa b a e) a s
      have hpT : 0 ≤ ∏ j, Fin.tail A j := prod_nonneg fun j _ => hA j.succ
      rw [faceSum_succ, sum_enum (hLi 0) hγ hγm, Fin.prod_univ_succ, m23_cons, mul_sum]
      refine sum_le_sum fun s _ => ?_
      have h1 := hb s b
      calc (A 0 * ∏ i : Fin (m + 1), A i.succ) *
            (k23 (fun a => decide (α a ≠ γ a)) a s * m23 ds s b)
          = (A 0 * k23 (fun a => decide (α a ≠ γ a)) a s) * ((∏ j, Fin.tail A j) * m23 ds s b) := by
            simp only [Fin.tail]; ring
        _ ≤ E 0 (α a) (γ s) * faceSum (Fin.tail Li) (fun _ _ => 1) (Fin.tail E) (γ s) (β b) :=
            mul_le_mul (hedge s) h1 (mul_nonneg hpT (m23_nonneg _ _ _)) (hE0 _ _ _)

/-- **A face with one side bounded by a table** (L10.7): aligned outward from that side, the
other sides (in `KDom23`) contribute `m23 ds₁` and `m23 ds₂`, and an index whose masks are never
true on an arc keeps its colour along that arc. -/
theorem path_w23 : ∀ (m : ℕ) (Lu Lv : Finset ℕ) (Li : Fin m → Finset ℕ), Lu.card = 3 →
    Lv.card = 3 → (∀ j, (Li j).card = 3) → ∀ (E : Fin (m + 1) → ℕ → ℕ → ℝ),
    (∀ j c d, 0 ≤ E j c d) → ∀ (A : Fin (m + 1) → ℝ), (∀ j, 0 ≤ A j) →
    ∀ (p : Fin (m + 1)) (Wt : Fin 3 → Fin 3 → ℝ), (∀ x y, 0 ≤ Wt x y) →
    ∀ (ζ ζ' : Fin 3 → ℕ), Function.Injective ζ → Function.Injective ζ' →
    (∀ x, ζ x ∈ pathList Lu Lv Li p.castSucc) → (∀ y, ζ' y ∈ pathList Lu Lv Li p.succ) →
    (∀ x y, A p * Wt x y ≤ E p (ζ x) (ζ' y)) →
    (∀ j, j ≠ p → KDom23 (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j)) →
    ∃ (α β : Fin 3 → ℕ) (ds₁ ds₂ : List (Fin 3 → Bool)), Function.Injective α ∧
      Function.Injective β ∧ (∀ a, α a ∈ Lu) ∧ (∀ b, β b ∈ Lv) ∧ ds₁.length = p.val ∧
      ds₂.length = m - p.val ∧ (∀ z, (∀ d ∈ ds₁, d z = false) → α z = ζ z) ∧
      (∀ z, (∀ d ∈ ds₂, d z = false) → β z = ζ' z) ∧
      ∀ a b, (∏ j, A j) * wm23 ds₁ ds₂ Wt a b ≤ faceSum Li (fun _ _ => 1) E (α a) (β b)
  | 0, Lu, Lv, Li, hLu, hLv, hLi, E, hE0, A, hA, p, Wt, hW0, ζ, ζ', hζ, hζ', hζm, hζm', hWp,
      hK => by
    have hp : p = 0 := Fin.fin_one_eq_zero p
    subst hp
    refine ⟨ζ, ζ', [], [], hζ, hζ', fun a => ?_, fun b => ?_, rfl, rfl, fun _ _ => rfl,
      fun _ _ => rfl, fun a b => ?_⟩
    · have := hζm a; rwa [pathList_zero] at this
    · have := hζm' b; rwa [pathList_one'] at this
    · rw [faceSum_zero, Fin.prod_univ_one, wm23_nil_nil]
      exact hWp a b
  | m + 1, Lu, Lv, Li, hLu, hLv, hLi, E, hE0, A, hA, p, Wt, hW0, ζ, ζ', hζ, hζ', hζm, hζm', hWp,
      hK => by
    have hpT : 0 ≤ ∏ j, Fin.tail A j := prod_nonneg fun j _ => hA j.succ
    have hKt : ∀ j : Fin (m + 1), j.succ ≠ p →
        KDom23 (pathList (Li 0) Lv (Fin.tail Li) j.castSucc)
          (pathList (Li 0) Lv (Fin.tail Li) j.succ) (Fin.tail E j) (Fin.tail A j) := fun j hj => by
      have := hK j.succ hj
      rw [← Fin.succ_castSucc, ← pathList_tail Lu Lv Li, ← pathList_tail Lu Lv Li] at this
      exact this
    induction p using Fin.cases with
    | zero =>
      -- the table side is the first side
      have hζm1 : ∀ y, ζ' y ∈ Li 0 := fun y => by
        have := hζm' y; rwa [pathList_one] at this
      obtain ⟨β, ds₂, hβ, hβm, hlen, hkeep, hb⟩ := path_k23 m (Li 0) Lv (Fin.tail Li) (hLi 0) hLv
        (fun j => hLi j.succ) (Fin.tail E) (fun j => hE0 j.succ) (Fin.tail A) (fun j => hA j.succ)
        (fun j => hKt j (Fin.succ_ne_zero j)) ζ' hζ' hζm1
      refine ⟨ζ, β, [], ds₂, hζ, hβ, fun a => ?_, hβm, rfl, by simp [hlen], fun _ _ => rfl,
        hkeep, fun a b => ?_⟩
      · have := hζm a; rwa [pathList_zero] at this
      · rw [faceSum_succ, sum_enum (hLi 0) hζ' hζm1, Fin.prod_univ_succ, wm23_nil_left, mul_sum]
        refine sum_le_sum fun s _ => ?_
        have h1 := hb s b
        calc A 0 * (∏ i : Fin (m + 1), A i.succ) * (Wt a s * m23 ds₂ s b)
            = (A 0 * Wt a s) * ((∏ j, Fin.tail A j) * m23 ds₂ s b) := by
              simp only [Fin.tail]; ring
          _ ≤ E 0 (ζ a) (ζ' s) * faceSum (Fin.tail Li) (fun _ _ => 1) (Fin.tail E) (ζ' s) (β b) :=
              mul_le_mul (hWp a s) h1 (mul_nonneg hpT (m23_nonneg _ _ _)) (hE0 _ _ _)
    | succ p' =>
      -- the table side lies further on: induction on the tail
      have hζmt : ∀ x, ζ x ∈ pathList (Li 0) Lv (Fin.tail Li) p'.castSucc := fun x => by
        have := hζm x
        rwa [← Fin.succ_castSucc, ← pathList_tail Lu Lv Li] at this
      have hζmt' : ∀ y, ζ' y ∈ pathList (Li 0) Lv (Fin.tail Li) p'.succ := fun y => by
        have := hζm' y
        rwa [← pathList_tail Lu Lv Li] at this
      obtain ⟨γ, β, ds₁, ds₂, hγ, hβ, hγm, hβm, hl1, hl2, hk1, hk2, hb⟩ := path_w23 m (Li 0) Lv
        (Fin.tail Li) (hLi 0) hLv (fun j => hLi j.succ) (Fin.tail E) (fun j => hE0 j.succ)
        (Fin.tail A) (fun j => hA j.succ) p' Wt hW0 ζ ζ' hζ hζ' hζmt hζmt' hWp
        (fun j hj => hKt j fun e => hj (Fin.succ_injective _ e))
      obtain ⟨α, hα, hαm, hαa⟩ := exists_aligned hLu hγ
      have hK0 := hK 0 (Fin.succ_ne_zero p').symm
      rw [pathList_zero, pathList_one] at hK0
      refine ⟨α, β, (fun a => decide (α a ≠ γ a)) :: ds₁, ds₂, hα, hβ, hαm, hβm,
        by simp [hl1], by simp [hl2], fun z hz => ?_, hk2, fun a b => ?_⟩
      · have h0 := hz _ List.mem_cons_self
        simp only [decide_eq_false_iff_not, not_not] at h0
        rw [h0, hk1 z fun d hd => hz d (List.mem_cons_of_mem _ hd)]
      · have hedge : ∀ s, A 0 * k23 (fun a => decide (α a ≠ γ a)) a s ≤ E 0 (α a) (γ s) :=
          fun s => hK0 α γ hα hγ hαm hγm (fun a' b' e => (hαa a' b' e.symm).symm) a s
        rw [faceSum_succ, sum_enum (hLi 0) hγ hγm, Fin.prod_univ_succ, wm23_cons, mul_sum]
        refine sum_le_sum fun s _ => ?_
        have h1 := hb s b
        calc A 0 * (∏ i : Fin (m + 1), A i.succ) *
              (k23 (fun a => decide (α a ≠ γ a)) a s * wm23 ds₁ ds₂ Wt s b)
            = (A 0 * k23 (fun a => decide (α a ≠ γ a)) a s) *
                ((∏ j, Fin.tail A j) * wm23 ds₁ ds₂ Wt s b) := by
              simp only [Fin.tail]; ring
          _ ≤ E 0 (α a) (γ s) * faceSum (Fin.tail Li) (fun _ _ => 1) (Fin.tail E) (γ s) (β b) :=
              mul_le_mul (hedge s) h1 (mul_nonneg hpT (wm23_nonneg hW0 _ _ _ _)) (hE0 _ _ _)

/-! ### Lower bounds for `m23` (L10.8) -/

theorem m23_append : ∀ (p q : List (Fin 3 → Bool)) (a b : Fin 3),
    m23 (p ++ q) a b = ∑ s, m23 p a s * m23 q s b
  | [], q, a, b => by
    simp only [List.nil_append, m23, Fin.sum_univ_three]
    fin_cases a <;> simp
  | d :: p, q, a, b => by
    rw [List.cons_append, m23_cons]
    simp only [m23_cons, m23_append p q, Fin.sum_univ_three]
    ring

/-- `m23 ds ≥ K^{|ds|}`. -/
theorem m23_ge_kpow : ∀ (ds : List (Fin 3 → Bool)) (a b : Fin 3), kpow ds.length a b ≤ m23 ds a b
  | [], a, b => by
    simp only [List.length_nil, kpow_zero, m23]; exact le_rfl
  | d :: ds, a, b => by
    rw [List.length_cons, kpow_succ, m23_cons]
    exact sum_le_sum fun s _ => mul_le_mul (k23_ge d a s) (m23_ge_kpow ds s b)
      (kpow_nonneg _ _ _) (k23_nonneg _ _ _)

/-- The boosted arc `K^p · (K + ⅔ E_zz) · K^q`. -/
noncomputable def arcB (p q : ℕ) (z : Fin 3) (a b : Fin 3) : ℝ :=
  ∑ x, ∑ y, kpow p a x * b23 z x y * kpow q y b

/-- **A mask true at `z` boosts its arc.** -/
theorem m23_ge_single {ds : List (Fin 3 → Bool)} {d : Fin 3 → Bool} (hd : d ∈ ds) {z : Fin 3}
    (hz : d z = true) : ∃ p q, p + q + 1 = ds.length ∧ ∀ a b, arcB p q z a b ≤ m23 ds a b := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hd
  refine ⟨pre.length, post.length, by simp only [List.length_append, List.length_cons]; omega,
    fun a b => ?_⟩
  rw [m23_append]
  unfold arcB
  simp only [m23_cons, mul_sum]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  have h1 := m23_ge_kpow pre a x
  have h2 := m23_ge_kpow post y b
  have h3 := b23_le_k23 hz x y
  have h4 : 0 ≤ b23 z x y := k23_nonneg _ _ _
  calc kpow pre.length a x * b23 z x y * kpow post.length y b
      ≤ m23 pre a x * (k23 d x y * m23 post y b) := by
        rw [← mul_assoc]
        exact mul_le_mul (mul_le_mul h1 h3 h4 (m23_nonneg _ _ _)) h2 (kpow_nonneg _ _ _)
          (mul_nonneg (m23_nonneg _ _ _) (k23_nonneg _ _ _))
    _ = _ := rfl

end Outerplanar.Full
