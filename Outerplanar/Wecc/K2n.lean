/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.TwoRoot
import Outerplanar.Wecc.StripOne
import Outerplanar.CliqueLemma

/-!
# `K₂,ₙ` is weighted `k`-ECC when `((k - 1) / (k - 2))ⁿ` is small

`K₂,ₙ` is `n` one-vertex strips glued at two non-adjacent hubs. Its weighted count splits as
`Σ_{c, d} ωx c ωy d ∏_i oneW (L zᵢ) (ω zᵢ) c d` (`wZ_K2n`), so the two-root criterion
(`Outerplanar/Wecc/TwoRoot.lean`) applies with `D = k - 1`, `A = k - 2` and
`R = ((k - 1) / (k - 2))ⁿ`; the strip inequality for one-vertex strips
(`Outerplanar/Wecc/StripOne.lean`) holds for `R ≤ 2` (`k ≥ 3`) and for `R ≤ 81 / 16` (`k ≥ 4`).

* `wecc_K2n_extended` — `K₂,ₙ` is weighted `k`-ECC when `k ≥ 3` and `R ≤ 2`, or `k ≥ 4` and `R ≤ 81 / 16`;
* `wecc_K23`, `wecc_K24` — each of `K₂,₃` and `K₂,₄` is weighted `k`-ECC for every `k ≥ 4`.

## Provenance

`ai_research_notes/k24free/FABLE_TWO_ROOT_IDEAS.md`, §3 and §5 (Theorem 5), refereed in
`ai_research_notes/k24free/REFEREE_TWO_ROOT.md` (2026-11 AI research collaboration on this
repository).

Formalized by Claude. Endpoint extension and weighted K₂,₄ by Codex (December 2026).
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc

open Finset

variable {n : ℕ}

/-- `K₂,ₙ`, with hubs `inl 0`, `inl 1` and middle vertices `inr i`. -/
abbrev K2n (n : ℕ) : SimpleGraph (Fin 2 ⊕ Fin n) := completeBipartiteGraph (Fin 2) (Fin n)

instance (n : ℕ) : DecidableRel (K2n n).Adj := fun v w =>
  decidable_of_iff _ (Iff.of_eq (completeBipartiteGraph_adj (Fin 2) (Fin n) v w).symm)

theorem K2n_proper_iff (f : Fin 2 ⊕ Fin n → ℕ) :
    (K2n n).IsProperColoring f ↔ ∀ i, f (.inr i) ≠ f (.inl 0) ∧ f (.inr i) ≠ f (.inl 1) := by
  constructor
  · intro hf i
    refine ⟨fun h => hf (v := .inl 0) (w := .inr i) (by simp) h.symm,
      fun h => hf (v := .inl 1) (w := .inr i) (by simp) h.symm⟩
  · intro h v w hvw
    rcases v with a | i <;> rcases w with b | j
    · simp at hvw
    · fin_cases a
      · exact (h j).1.symm
      · exact (h j).2.symm
    · fin_cases b
      · exact (h i).1
      · exact (h i).2
    · simp at hvw

/-- Sums over assignments of `Fin 2 ⊕ Fin n`. -/
theorem sum_piFinset_K2n (L : Fin 2 ⊕ Fin n → Finset ℕ) (g : (Fin 2 ⊕ Fin n → ℕ) → ℝ) :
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

/-- **The weighted count of `K₂,ₙ`.** -/
theorem wZ_K2n (L : Fin 2 ⊕ Fin n → Finset ℕ) (ω : Fin 2 ⊕ Fin n → ℕ → ℝ) :
    wZ (K2n n) L ω = ∑ c ∈ L (.inl 0), ∑ d ∈ L (.inl 1),
      ω (.inl 0) c * ω (.inl 1) d * ∏ i, oneW (L (.inr i)) (ω (.inr i)) c d := by
  rw [wZ, SimpleGraph.colorings, Finset.sum_filter, sum_piFinset_K2n]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  have hset : (Fintype.piFinset fun i => L (.inr i)).filter (fun t => ∀ i, t i ≠ c ∧ t i ≠ d)
      = Fintype.piFinset fun i => (L (.inr i)).filter (fun e => e ≠ c ∧ e ≠ d) := by
    ext t
    simp only [mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩ i
      exact ⟨h1 i, h2 i⟩
    · intro h
      exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  calc ∑ t ∈ Fintype.piFinset (fun i => L (.inr i)),
        (if (K2n n).IsProperColoring (Sum.elim ![c, d] t) then
          ∏ v, ω v (Sum.elim ![c, d] t v) else 0)
      = ∑ t ∈ (Fintype.piFinset fun i => L (.inr i)).filter (fun t => ∀ i, t i ≠ c ∧ t i ≠ d),
          ∏ v, ω v (Sum.elim ![c, d] t v) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun t _ => ?_
        congr 1
        rw [K2n_proper_iff]
        simp
    _ = ∑ t ∈ Fintype.piFinset fun i => (L (.inr i)).filter (fun e => e ≠ c ∧ e ≠ d),
          ω (.inl 0) c * ω (.inl 1) d * ∏ i, ω (.inr i) (t i) := by
        rw [hset]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp [Fintype.prod_sum_type, Fin.prod_univ_two]
    _ = _ := by
        unfold oneW
        rw [Finset.prod_univ_sum, Finset.mul_sum]

theorem oneW_const {k : ℕ} {c d : ℕ} (hc : c ∈ range k) (hd : d ∈ range k) :
    oneW (range k) (fun _ => 1) c d = if c = d then (k : ℝ) - 1 else (k : ℝ) - 2 := by
  unfold oneW
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  split_ifs with hcd
  · subst hcd
    have : (range k).filter (fun e => e ≠ c ∧ e ≠ c) = (range k).erase c := by
      ext e; simp [and_comm]
    rw [this, card_erase_of_mem hc, card_range]
    have : 1 ≤ k := by simp at hc; omega
    push_cast [this]; ring
  · have : (range k).filter (fun e => e ≠ c ∧ e ≠ d) = ((range k).erase c).erase d := by
      ext e; simp only [mem_filter, mem_erase]; tauto
    rw [this, card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hcd, hd⟩), card_erase_of_mem hc,
      card_range]
    have : 2 ≤ k := by simp at hc hd; omega
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring

/-- The number of proper `k`-colourings of `K₂,ₙ`. -/
theorem colConst_K2n {k : ℕ} (hk : 2 ≤ k) :
    ((K2n n).colConst k : ℝ) =
      (k : ℝ) * ((k : ℝ) - 1) ^ n + (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) ^ n := by
  rw [SimpleGraph.colConst, ← wZ_one, wZ_K2n]
  simp only [SimpleGraph.constList, one_mul]
  have h1 : ∀ c ∈ range k, ∑ d ∈ range k, ∏ i : Fin n, oneW (range k) (fun _ => 1) c d
      = ((k : ℝ) - 1) ^ n + ((k : ℝ) - 1) * ((k : ℝ) - 2) ^ n := by
    intro c hc
    have e : ∀ d ∈ range k, ∏ i : Fin n, oneW (range k) (fun _ => 1) c d
        = (if d = c then ((k : ℝ) - 1) ^ n else ((k : ℝ) - 2) ^ n) * 1 := by
      intro d hd
      rw [Finset.prod_const, card_univ, Fintype.card_fin, oneW_const hc hd, mul_one]
      by_cases hcd : c = d
      · subst hcd; simp
      · rw [ite_eq_right hcd, ite_eq_right (Ne.symm hcd)]
    rw [Finset.sum_congr rfl e, sum_ite_tau hc, Finset.filter_ne', Finset.sum_const,
      card_erase_of_mem hc, card_range, nsmul_eq_mul, mul_one, mul_one,
      Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_const, card_range, nsmul_eq_mul]
  ring

/-- A bijection `τ : S → T` fixing `S ∩ T`. -/
theorem exists_bij_fix {S T : Finset ℕ} (h : S.card = T.card) :
    ∃ τ : ℕ → ℕ, Set.BijOn τ S T ∧ ∀ c ∈ S, c ∈ T → τ c = c := by
  obtain ⟨τ, hmap, hinj, hfix⟩ := exists_relabel h
  refine ⟨τ, ⟨fun c hc => hmap c hc, hinj, ?_⟩, ?_⟩
  · have himg : S.image τ = T := by
      refine Finset.eq_of_subset_of_card_le (fun d hd => ?_) ?_
      · obtain ⟨c, hc, rfl⟩ := mem_image.mp hd
        exact hmap c hc
      · rw [card_image_of_injOn hinj, h]
    intro d hd
    rw [← himg, coe_image] at hd
    exact hd
  · intro c hc hcT
    by_contra hne
    have : c ∈ T.erase (τ c) := mem_erase.mpr ⟨Ne.symm hne, hcT⟩
    exact (Finset.notMem_erase c T) (hfix c hc this)

theorem oneW_pos_of_card {k : ℕ} (hk : 3 ≤ k) {L : Finset ℕ} (hL : L.card = k) {ω : ℕ → ℝ}
    (hω : ∀ e ∈ L, 0 < ω e) (c d : ℕ) : 0 < oneW L ω c d := by
  unfold oneW
  refine Finset.sum_pos (fun e he => hω e (mem_filter.mp he).1) ?_
  have hsub : (L.erase c).erase d ⊆ L.filter (fun e => e ≠ c ∧ e ≠ d) := by
    intro e he
    simp only [mem_erase] at he
    exact mem_filter.mpr ⟨he.2.2, he.2.1, he.1⟩
  refine Finset.Nonempty.mono hsub (Finset.card_pos.mp ?_)
  have h1 := Finset.pred_card_le_card_erase (s := L) (a := c)
  have h2 := Finset.pred_card_le_card_erase (s := L.erase c) (a := d)
  omega

/-- **`K₂,ₙ` is weighted `k`-ECC** when `k ≥ 3` and `((k - 1) / (k - 2))ⁿ ≤ 2`, or `k ≥ 4` and
`((k - 1) / (k - 2))ⁿ ≤ 81 / 16`. -/
theorem wecc_K2n_extended {k : ℕ}
    (hkR : (3 ≤ k ∧ (((k : ℝ) - 1) / ((k : ℝ) - 2)) ^ n ≤ 2) ∨
      (4 ≤ k ∧ (((k : ℝ) - 1) / ((k : ℝ) - 2)) ^ n ≤ 81 / 16)) :
    WECC (K2n n) k := by
  have hk : 3 ≤ k := by rcases hkR with h | h <;> omega
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  intro L hL ω hω
  obtain ⟨τ, hτ, hfix⟩ := exists_bij_fix ((hL (.inl 0)).trans (hL (.inl 1)).symm)
  have key := criterion (k := k) (n := n) (by omega) (hL (.inl 0)) (hL (.inl 1)) τ hτ
    (fun i => oneW (L (.inr i)) (ω (.inr i)))
    (fun i c _ d _ => oneW_pos_of_card hk (hL _) (hω _) c d)
    (fun _ => (k : ℝ) - 1) (fun _ => (k : ℝ) - 2) (fun i => gmean (L (.inr i)) (ω (.inr i)))
    (fun _ => by linarith) (fun _ => by linarith) (fun _ => gmean_pos _ _)
    (fun i => by
      have hR : (∏ _j : Fin n, ((k : ℝ) - 1)) / ∏ _j : Fin n, ((k : ℝ) - 2)
          = (((k : ℝ) - 1) / ((k : ℝ) - 2)) ^ n := by
        rw [Finset.prod_const, Finset.prod_const, card_univ, Fintype.card_fin, div_pow]
      rw [hR]
      unfold SI lamA
      exact si_one_extended (by rcases hkR with h | h; exacts [Or.inl h, Or.inr h])
        (pow_nonneg (div_nonneg (by linarith) (by linarith)) _) (hL _) (hL _) (hL _) τ hτ hfix
        (hω _))
    (ω (.inl 0)) (ω (.inl 1)) (hω _) (hω _)
  rw [wZ_K2n, colConst_K2n (by omega), Fintype.prod_sum_type, Fin.prod_univ_two]
  rw [Finset.prod_const, Finset.prod_const, card_univ, Fintype.card_fin] at key
  calc ((k : ℝ) * ((k : ℝ) - 1) ^ n + (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) ^ n) *
        (gmean (L (.inl 0)) (ω (.inl 0)) * gmean (L (.inl 1)) (ω (.inl 1)) *
          ∏ i, gmean (L (.inr i)) (ω (.inr i)))
      = ((k : ℝ) * ((k : ℝ) - 1) ^ n + (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) ^ n) *
          gmean (L (.inl 0)) (ω (.inl 0)) * gmean (L (.inl 1)) (ω (.inl 1)) *
          ∏ i, gmean (L (.inr i)) (ω (.inr i)) := by ring
    _ ≤ _ := key

/-- The original bound for a collection of one-vertex strips. -/
theorem wecc_K2n {k : ℕ}
    (hkR : (3 ≤ k ∧ (((k : ℝ) - 1) / ((k : ℝ) - 2)) ^ n ≤ 2) ∨
      (4 ≤ k ∧ (((k : ℝ) - 1) / ((k : ℝ) - 2)) ^ n ≤ 5)) :
    WECC (K2n n) k :=
  wecc_K2n_extended (hkR.imp_right fun h => ⟨h.1, by linarith [h.2]⟩)

/-- **`K₂,₃` is weighted `k`-ECC for every `k ≥ 4`.** -/
theorem wecc_K23 {k : ℕ} (hk : 4 ≤ k) : WECC (K2n 3) k := by
  refine wecc_K2n (Or.inr ⟨hk, ?_⟩)
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : ((k : ℝ) - 1) / ((k : ℝ) - 2) ≤ 3 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have h0 : 0 ≤ ((k : ℝ) - 1) / ((k : ℝ) - 2) := div_nonneg (by linarith) (by linarith)
  calc (((k : ℝ) - 1) / ((k : ℝ) - 2)) ^ 3 ≤ (3 / 2) ^ 3 := pow_le_pow_left₀ h0 h1 3
    _ ≤ 5 := by norm_num

/-- **`K₂,₄` is weighted `k`-ECC for every `k ≥ 4`.** -/
theorem wecc_K24 {k : ℕ} (hk : 4 ≤ k) : WECC (K2n 4) k := by
  refine wecc_K2n_extended (Or.inr ⟨hk, ?_⟩)
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : ((k : ℝ) - 1) / ((k : ℝ) - 2) ≤ 3 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have h0 : 0 ≤ ((k : ℝ) - 1) / ((k : ℝ) - 2) := div_nonneg (by linarith) (by linarith)
  calc (((k : ℝ) - 1) / ((k : ℝ) - 2)) ^ 4 ≤ (3 / 2) ^ 4 := pow_le_pow_left₀ h0 h1 4
    _ ≤ 81 / 16 := by norm_num

end Outerplanar.Wecc
