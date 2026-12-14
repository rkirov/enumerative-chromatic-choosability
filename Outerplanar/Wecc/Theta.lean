/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.StripPath

/-!
# Generalized theta graphs are weighted `k`-ECC

`thG m` (for `m : Fin n → ℕ`) is `n` internally disjoint paths between two non-adjacent hubs
`x = inl 0`, `y = inl 1`; path `i` has the `m i + 1` interior vertices `inr ⟨i, j⟩`,
`j = 0, …, m i`. For `n = 3` these are the theta graphs `θ(m₀ + 1, m₁ + 1, m₂ + 1)` (counting
interior vertices).

* `wZ_thG` — the weighted count is `Σ_{c, d} ωx c ωy d ∏_i pathW (m i) …`;
* `colConst_thG` — `P(thG m, k) = k ∏ D + k (k - 1) ∏ A`;
* `wecc_thG` — `thG m` is weighted `k`-ECC (`k ≥ 4`) when every product of `n - 1` path ratios
  `pD / pA` lies in `I_k = [sLo k, ρ²]` and the pair-row inequality holds on
  `I_k × [tLo k, ρ]`;
* `wecc_theta_of_PR` — the case `n = 3`: every theta graph, given the pair-row inequality.

## Provenance

`ai_research_notes/k24free/FABLE_SI_PATHS.md`, §6 (Corollary: theta graphs; the remark on `n`
strips), with the two-root criterion of `ai_research_notes/k24free/FABLE_TWO_ROOT_IDEAS.md`, §3,
refereed in `ai_research_notes/k24free/REFEREE_SI_PATHS.md` (§4, §6) and
`ai_research_notes/k24free/REFEREE_TWO_ROOT.md` (2026-11 AI research collaboration on this
repository).

Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc

open Finset

variable {n : ℕ}

/-- The vertices of `thG m`. -/
abbrev ThV (n : ℕ) (m : Fin n → ℕ) : Type := Fin 2 ⊕ (Σ i : Fin n, Fin (m i + 1))

/-- The adjacency of `thG m`. -/
def thAdj (m : Fin n → ℕ) : ThV n m → ThV n m → Prop
  | .inl a, .inr v => (a = 0 ∧ v.2 = 0) ∨ (a = 1 ∧ v.2 = Fin.last _)
  | .inr v, .inl a => (a = 0 ∧ v.2 = 0) ∨ (a = 1 ∧ v.2 = Fin.last _)
  | .inr v, .inr w => v.1 = w.1 ∧ (v.2.val + 1 = w.2.val ∨ w.2.val + 1 = v.2.val)
  | .inl _, .inl _ => False

/-- **The generalized theta graph**: `n` paths between two non-adjacent hubs. -/
def thG (m : Fin n → ℕ) : SimpleGraph (ThV n m) where
  Adj := thAdj m
  symm := ⟨by
    intro v w h
    rcases v with a | v <;> rcases w with b | w <;> simp only [thAdj] at h ⊢
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    intro v h
    rcases v with a | v <;> simp only [thAdj] at h
    omega⟩

instance (m : Fin n → ℕ) : DecidableRel (thG m).Adj := fun v w =>
  match v, w with
  | .inl _, .inl _ => isFalse id
  | .inl a, .inr v => inferInstanceAs (Decidable ((a = 0 ∧ v.2 = 0) ∨ (a = 1 ∧ v.2 = Fin.last _)))
  | .inr v, .inl a => inferInstanceAs (Decidable ((a = 0 ∧ v.2 = 0) ∨ (a = 1 ∧ v.2 = Fin.last _)))
  | .inr v, .inr w => inferInstanceAs
      (Decidable (v.1 = w.1 ∧ (v.2.val + 1 = w.2.val ∨ w.2.val + 1 = v.2.val)))

/-- The path condition of path `i` for an assignment `g` of the interior vertices. -/
def PathOK (m : Fin n → ℕ) (c d : ℕ) (g : (Σ i : Fin n, Fin (m i + 1)) → ℕ) (i : Fin n) : Prop :=
  g ⟨i, 0⟩ ≠ c ∧ g ⟨i, Fin.last _⟩ ≠ d ∧ ∀ j : Fin (m i), g ⟨i, j.castSucc⟩ ≠ g ⟨i, j.succ⟩

theorem thG_proper_iff (m : Fin n → ℕ) (c d : ℕ) (g : (Σ i : Fin n, Fin (m i + 1)) → ℕ) :
    (thG m).IsProperColoring (Sum.elim ![c, d] g) ↔ ∀ i, PathOK m c d g i := by
  constructor
  · intro hf i
    refine ⟨fun h => hf (v := .inl 0) (w := .inr ⟨i, 0⟩) (Or.inl ⟨rfl, rfl⟩) (by simpa using h.symm),
      fun h => hf (v := .inl 1) (w := .inr ⟨i, Fin.last _⟩) (Or.inr ⟨rfl, rfl⟩)
        (by simpa using h.symm), fun j h => ?_⟩
    exact hf (v := .inr ⟨i, j.castSucc⟩) (w := .inr ⟨i, j.succ⟩) ⟨rfl, Or.inl (by simp)⟩
      (by simpa using h)
  · intro h v w hvw
    rcases v with a | ⟨i, j⟩ <;> rcases w with b | ⟨i', j'⟩
    · exact absurd hvw id
    · rcases hvw with ⟨rfl, hj⟩ | ⟨rfl, hj⟩
      · have hj' : j' = 0 := hj
        rw [hj']
        exact fun e => (h i').1 (by simpa using e.symm)
      · have hj' : j' = Fin.last _ := hj
        rw [hj']
        exact fun e => (h i').2.1 (by simpa using e.symm)
    · rcases hvw with ⟨rfl, hj⟩ | ⟨rfl, hj⟩
      · have hj' : j = 0 := hj
        rw [hj']
        exact fun e => (h i).1 (by simpa using e)
      · have hj' : j = Fin.last _ := hj
        rw [hj']
        exact fun e => (h i).2.1 (by simpa using e)
    · obtain ⟨hii, hjj⟩ := hvw
      simp only at hii
      subst hii
      rcases hjj with hj | hj
      · have hlt : j.val < m i := by
          have h2 : j'.val < m i + 1 := j'.isLt
          have h3 : j.val + 1 = j'.val := hj
          omega
        have e1 : j = (⟨j.val, hlt⟩ : Fin (m i)).castSucc := Fin.ext rfl
        have e2 : j' = (⟨j.val, hlt⟩ : Fin (m i)).succ := Fin.ext (by simp [hj])
        rw [e1, e2]
        exact (h i).2.2 _
      · have hlt : j'.val < m i := by
          have h2 : j.val < m i + 1 := j.isLt
          have h3 : j'.val + 1 = j.val := hj
          omega
        have e1 : j' = (⟨j'.val, hlt⟩ : Fin (m i)).castSucc := Fin.ext rfl
        have e2 : j = (⟨j'.val, hlt⟩ : Fin (m i)).succ := Fin.ext (by simp [hj])
        rw [e1, e2]
        exact fun e => (h i).2.2 _ e.symm

/-- Sums over assignments of `Fin 2 ⊕ β`. -/
theorem sum_piFinset_two {β : Type} [Fintype β] [DecidableEq β] (L : Fin 2 ⊕ β → Finset ℕ)
    (g : (Fin 2 ⊕ β → ℕ) → ℝ) :
    ∑ f ∈ Fintype.piFinset L, g f = ∑ c ∈ L (.inl 0), ∑ d ∈ L (.inl 1),
      ∑ t ∈ Fintype.piFinset (fun i => L (.inr i)), g (Sum.elim ![c, d] t) := by
  rw [← Finset.sum_product', ← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p => Sum.elim ![p.1.1, p.1.2] p.2)
    (fun f => ((f (.inl 0), f (.inl 1)), fun i => f (.inr i))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨c, d⟩, t⟩ hp
    simp only [mem_product, Fintype.mem_piFinset] at hp
    rw [Fintype.mem_piFinset]
    rintro (a | i)
    · fin_cases a
      · simpa using hp.1.1
      · simpa using hp.1.2
    · simpa using hp.2 i
  · intro f hf
    rw [Fintype.mem_piFinset] at hf
    simp only [mem_product, Fintype.mem_piFinset]
    exact ⟨⟨hf _, hf _⟩, fun i => hf _⟩
  · rintro ⟨⟨c, d⟩, t⟩ _
    simp
  · intro f _
    funext v
    rcases v with a | i
    · fin_cases a <;> simp
    · simp
  · intro p _
    rfl

/-- The lists and weights of path `i`. -/
abbrev pL (m : Fin n → ℕ) (L : ThV n m → Finset ℕ) (i : Fin n) : Fin (m i + 1) → Finset ℕ :=
  fun j => L (.inr ⟨i, j⟩)

abbrev pω (m : Fin n → ℕ) (ω : ThV n m → ℕ → ℝ) (i : Fin n) : Fin (m i + 1) → ℕ → ℝ :=
  fun j => ω (.inr ⟨i, j⟩)

/-- **The weighted count of `thG m`.** -/
theorem wZ_thG (m : Fin n → ℕ) (L : ThV n m → Finset ℕ) (ω : ThV n m → ℕ → ℝ) :
    wZ (thG m) L ω = ∑ c ∈ L (.inl 0), ∑ d ∈ L (.inl 1),
      ω (.inl 0) c * ω (.inl 1) d * ∏ i, pathW (m i) (pL m L i) (pω m ω i) c d := by
  rw [wZ, SimpleGraph.colorings, Finset.sum_filter, sum_piFinset_two]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  simp_rw [← sum_pathCols, Finset.prod_univ_sum, Finset.mul_sum]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun g i j => g ⟨i, j⟩) (fun p v => p v.1 v.2) ?_ ?_ ?_ ?_ ?_
  · intro g hg
    rw [mem_filter, thG_proper_iff, Fintype.mem_piFinset] at hg
    rw [Fintype.mem_piFinset]
    intro i
    simp only [pathCols, mem_filter, Fintype.mem_piFinset]
    exact ⟨fun j => hg.1 _, (hg.2 i).1, (hg.2 i).2.1, (hg.2 i).2.2⟩
  · intro p hp
    rw [Fintype.mem_piFinset] at hp
    rw [mem_filter, thG_proper_iff, Fintype.mem_piFinset]
    refine ⟨fun v => ?_, fun i => ?_⟩
    · have := hp v.1
      simp only [pathCols, mem_filter, Fintype.mem_piFinset] at this
      exact this.1 v.2
    · have := hp i
      simp only [pathCols, mem_filter, Fintype.mem_piFinset] at this
      exact ⟨this.2.1, this.2.2.1, this.2.2.2⟩
  · intro g _; rfl
  · intro p _; rfl
  · intro g _
    simp only [Fintype.prod_sum_type, Fin.prod_univ_two, Fintype.prod_sigma]
    simp

/-! ### The constant count -/

theorem colConst_thG (m : Fin n → ℕ) {k : ℕ} (hk : 2 ≤ k) :
    ((thG m).colConst k : ℝ) =
      (k : ℝ) * ∏ i, pD k (m i) + (k : ℝ) * ((k : ℝ) - 1) * ∏ i, pA k (m i) := by
  rw [SimpleGraph.colConst, ← wZ_one, wZ_thG]
  simp only [SimpleGraph.constList, one_mul]
  have h1 : ∀ c ∈ range k, ∑ d ∈ range k,
      ∏ i, pathW (m i) (fun _ => range k) (fun _ _ => (1 : ℝ)) c d
      = ∏ i, pD k (m i) + ((k : ℝ) - 1) * ∏ i, pA k (m i) := by
    intro c hc
    have e : ∀ d ∈ range k, ∏ i, pathW (m i) (fun _ => range k) (fun _ _ => (1 : ℝ)) c d
        = (if d = c then ∏ i, pD k (m i) else ∏ i, pA k (m i)) * 1 := by
      intro d hd
      rw [mul_one]
      simp_rw [pathW_const hk _ hc hd]
      by_cases hcd : c = d
      · subst hcd; simp
      · rw [ite_eq_right (Ne.symm hcd)]; simp [hcd]
    rw [Finset.sum_congr rfl e, sum_ite_tau hc, Finset.filter_ne', Finset.sum_const,
      card_erase_of_mem hc, card_range, nsmul_eq_mul, mul_one, mul_one,
      Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    ring
  refine (Finset.sum_congr rfl fun c hc => h1 c hc).trans ?_
  rw [Finset.sum_const, card_range, nsmul_eq_mul]
  ring

/-! ### Weighted ECC -/

/-- The product of the path ratios of the paths other than `i`. -/
noncomputable def sOther (k : ℕ) (m : Fin n → ℕ) (i : Fin n) : ℝ :=
  ∏ j ∈ univ.erase i, pD k (m j) / pA k (m j)

theorem prod_ratio_eq {k : ℕ} (m : Fin n → ℕ) (i : Fin n) :
    (∏ j, pD k (m j)) / ∏ j, pA k (m j) = sOther k m i * (pD k (m i) / pA k (m i)) := by
  rw [← Finset.prod_div_distrib, sOther, Finset.prod_erase_mul _ _ (mem_univ i)]

/-- **Generalized theta graphs are weighted `k`-ECC**, given the pair-row inequality, when
every product of all path ratios but one lies in `I_k`. -/
theorem wecc_thG {k : ℕ} (hk : 4 ≤ k)
    (hPR : ∀ s ∈ Set.Icc (sLo k) (rho k ^ 2), ∀ t ∈ Set.Icc (tLo k) (rho k), PRHyp k s t)
    (m : Fin n → ℕ) (hs : ∀ i, sOther k m i ∈ Set.Icc (sLo k) (rho k ^ 2)) :
    WECC (thG m) k := by
  have hk3 : 3 ≤ k := by omega
  intro L hL ω hω
  obtain ⟨τ, hτ, hfix⟩ := exists_bij_fix ((hL (.inl 0)).trans (hL (.inl 1)).symm)
  have key := criterion (k := k) (n := n) (by omega) (hL (.inl 0)) (hL (.inl 1)) τ hτ
    (fun i => pathW (m i) (pL m L i) (pω m ω i))
    (fun i c _ d _ => pathW_pos hk3 _ _ _ (fun j => hL _) (fun j => hω _) c d)
    (fun i => pD k (m i)) (fun i => pA k (m i)) (fun i => ∏ j, gmean (pL m L i j) (pω m ω i j))
    (fun i => pD_pos hk3 _) (fun i => pA_pos hk3 _) (fun i => Finset.prod_pos fun j _ => gmean_pos _ _)
    (fun i => by
      rw [prod_ratio_eq m i]
      exact si_path hk hPR (m i) (sOther k m i) (hs i) (hL _) (hL _) hτ hfix (pL m L i) (pω m ω i)
        (fun j => hL _) (fun j => hω _))
    (ω (.inl 0)) (ω (.inl 1)) (hω _) (hω _)
  rw [wZ_thG, colConst_thG m (by omega), Fintype.prod_sum_type, Fin.prod_univ_two,
    Fintype.prod_sigma]
  calc ((k : ℝ) * ∏ i, pD k (m i) + (k : ℝ) * ((k : ℝ) - 1) * ∏ i, pA k (m i)) *
        (gmean (L (.inl 0)) (ω (.inl 0)) * gmean (L (.inl 1)) (ω (.inl 1)) *
          ∏ i, ∏ j, gmean (L (.inr ⟨i, j⟩)) (ω (.inr ⟨i, j⟩)))
      = ((k : ℝ) * ∏ i, pD k (m i) + (k : ℝ) * ((k : ℝ) - 1) * ∏ i, pA k (m i)) *
          gmean (L (.inl 0)) (ω (.inl 0)) * gmean (L (.inl 1)) (ω (.inl 1)) *
          ∏ i, ∏ j, gmean (pL m L i j) (pω m ω i j) := by ring
    _ ≤ _ := key

/-! ### Theta graphs -/

theorem sLo_le_tLo_sq {k : ℕ} (hk : 3 ≤ k) : sLo k ≤ tLo k ^ 2 := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  set q : ℝ := (k : ℝ) - 2 with hq
  have hq1 : 1 ≤ q := by rw [hq]; linarith
  have hkq : (k : ℝ) = q + 2 := by rw [hq]; ring
  have hD1 : pD k 1 = (q + 1) * q := by rw [pD_succ, pA_zero, hkq]; ring
  have hA1 : pA k 1 = q ^ 2 + q + 1 := by rw [pA_succ, pD_zero, pA_zero, hkq]; ring
  rw [sLo, phiK, rho, tLo, hD1, hA1, hkq]
  have hq0 : 0 < q := by linarith
  have e1 : (q + 2 - 1) / (((q + 2 - 1) / (q + 2 - 2)) ^ 2 + (q + 2) - 2)
      = (q + 1) * q ^ 2 / ((q + 1) ^ 2 + q ^ 3) := by
    have e2 : ((q + 1) / q) ^ 2 + (q + 2) - 2 = ((q + 1) ^ 2 + q ^ 3) / q ^ 2 := by
      field_simp
      ring
    rw [show q + 2 - 1 = q + 1 by ring, show q + 2 - 2 = q by ring, e2, div_div_eq_mul_div]
  rw [e1, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have h : (q ^ 2 + q + 1) ^ 2 ≤ (q + 1) * ((q + 1) ^ 2 + q ^ 3) := by nlinarith
  have hpos : 0 ≤ (q + 1) * q ^ 2 := by positivity
  calc (q + 1) * q ^ 2 * (q ^ 2 + q + 1) ^ 2 ≤ (q + 1) * q ^ 2 * ((q + 1) * ((q + 1) ^ 2 + q ^ 3)) :=
        mul_le_mul_of_nonneg_left h hpos
    _ = ((q + 1) * q) ^ 2 * ((q + 1) ^ 2 + q ^ 3) := by ring

theorem sOther_mem_three {k : ℕ} (hk : 3 ≤ k) (m : Fin 3 → ℕ) (i : Fin 3) :
    sOther k m i ∈ Set.Icc (sLo k) (rho k ^ 2) := by
  have hcard : (univ.erase i).card = 2 := by rw [card_erase_of_mem (mem_univ i)]; simp
  have hlo : ∀ j ∈ univ.erase i, tLo k ≤ pD k (m j) / pA k (m j) := fun j _ => (pRatio_mem hk _).1
  have hhi : ∀ j ∈ univ.erase i, pD k (m j) / pA k (m j) ≤ rho k := fun j _ => (pRatio_mem hk _).2
  have htLo0 : 0 ≤ tLo k := by
    rw [tLo]; exact (div_pos (pD_pos hk 1) (pA_pos hk 1)).le
  constructor
  · refine (sLo_le_tLo_sq hk).trans ?_
    have := Finset.prod_le_prod₀ (s := univ.erase i) (f := fun _ => tLo k) (fun _ _ => htLo0) hlo
    rwa [Finset.prod_const, hcard] at this
  · have := Finset.prod_le_prod₀ (s := univ.erase i) (fun j _ => (div_pos (pD_pos hk (m j))
      (pA_pos hk (m j))).le) hhi
    rwa [Finset.prod_const, hcard] at this

/-- **Every theta graph is weighted `k`-ECC** (`k ≥ 4`), given the pair-row inequality on
`I_k × [tLo k, ρ]`. -/
theorem wecc_theta_of_PR {k : ℕ} (hk : 4 ≤ k)
    (hPR : ∀ s ∈ Set.Icc (sLo k) (rho k ^ 2), ∀ t ∈ Set.Icc (tLo k) (rho k), PRHyp k s t)
    (m : Fin 3 → ℕ) : WECC (thG m) k :=
  wecc_thG hk hPR m (sOther_mem_three (by omega) m)

end Outerplanar.Wecc
