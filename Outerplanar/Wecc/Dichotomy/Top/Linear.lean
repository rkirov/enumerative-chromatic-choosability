/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Top.Insert
import Outerplanar.Wecc.Dichotomy.Top.Lower

/-!
# A linear threshold for ordinary minors

* `wecc_of_not_minor_linear`: graphs without a `K₂,ₜ` **minor** are weighted `k`-ECC for all
  `k ≥ 10 ^ 13 * (t + 1)`.
* `eccAt_of_not_minor_linear`: in particular they are `k`-ECC.
* `threshold_linear`: together with `le_threshold` in `Lower.lean`, a uniform threshold for these graphs is at
  least `(t - 2) / 2` and need not be larger than `10 ^ 13 * (t + 1)`.

For topological minors a linear threshold is impossible (`exists_not_eccAt_of_log` in `Ordered.lean`).

The proof compares the least partition average for the given lists with the one for equal lists. The matrices of
`ListMat.lean` need no common labelling of all lists. `insertion` transforms the lists into equal ones with a loss
of `O(t / k) * D / k ^ 2`, where `D` is the total number of colours missing along the edges. The gain in entropy
from the missing colours is `D / (16 * k ^ 2)`, as before.

## Provenance

The linear bound was proposed by Codex in `Outerplanar/Wecc/LinearMinor.md` and `Outerplanar/Wecc/PairPieces.md`,
with a different proof (local expansions along the separating pairs), which was not checked in full. The proof given
here is by Claude and is described in `Outerplanar/Wecc/LinearThreshold.md`. It uses the elimination order and the
bounds of `ConnectedBoundary.md` (Codex). Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset Filter Topology
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k] {G : SimpleGraph V} {t : ℕ}
  {E : Finset (V × V)}

/-! ### Preparations -/

/-- The matrix of two equal lists. -/
theorem cm_val (i j : Fin k) :
    cm (fun i : Fin k => (i : ℕ)) (fun i : Fin k => (i : ℕ)) i j = swM ∅ i j := by
  rw [swM_empty, cm]
  by_cases h : i = j
  · subst h; simp
  · have h1 : ¬ ((i : ℕ) = (j : ℕ)) := fun e => h (Fin.ext e)
    have h2 : (i : ℕ) ∈ univ.image fun i : Fin k => (i : ℕ) :=
      mem_image_of_mem (fun i : Fin k => (i : ℕ)) (mem_univ i)
    rw [ite_eq_right h1, ite_eq_right h, ite_eq_right fun h' => h'.1 h2]

/-- The matrix with a switch is close to the matrix of the two lists. -/
theorem sum_abs_edgeM_cm_le (hk : 64 ≤ k) {l₁ l₂ : Fin k → ℕ} (h₁ : Function.Injective l₁)
    (h₂ : Function.Injective l₂) {ψ : Equiv.Perm (Fin k)}
    (hψ : ∀ i, l₁ i ∈ univ.image l₂ → l₂ (ψ i) = l₁ i) :
    ∑ i, ∑ j, |cm l₁ l₂ i j - edgeM ψ (univ.filter fun i => l₁ i ∉ univ.image l₂) i j|
      ≤ 3 * ((univ.image l₁ \ univ.image l₂).card : ℝ) := by
  rw [← card_ms h₁]
  change ∑ i, ∑ j, |cm l₁ l₂ i j - edgeM ψ (ms l₁ l₂) i j| ≤ _
  set S := ms l₁ l₂ with hS
  set A := (k : ℝ) / (k - 1) with hA
  have hA1 : 1 ≤ A := one_le_ratio hk
  have hA2 : A ≤ 64 / 63 := ratio_le' hk
  have hcs := card_ms_comm h₁ h₂
  have p1 : ∀ i j, |cm l₁ l₂ i j - edgeM ψ S i j| ≤ |swM S i (ψ.symm j) - swM ∅ i (ψ.symm j)|
      + A * ind S i * (ind (ms l₂ l₁) j / S.card + if j = ψ i then 1 else 0) := by
    intro i j
    have h1 : |cm l₁ l₂ i j - swM ∅ i (ψ.symm j)|
        ≤ A * ind S i * (ind (ms l₂ l₁) j / S.card + if j = ψ i then 1 else 0) := by
      have e1 : (i = ψ.symm j) ↔ j = ψ i := by
        rw [Equiv.eq_symm_apply]; exact eq_comm
      rw [cm_eq h₁ h₂, swM_empty, if_congr e1 rfl rfl, ← hA, ← hS]
      by_cases hi : i ∈ S
      · have h2 : l₁ i ≠ l₂ j := fun e => mem_ms.mp hi (e ▸ mem_image_of_mem _ (mem_univ j))
        have h3 : 0 ≤ ind (ms l₂ l₁) j / (S.card : ℝ) := div_nonneg (ind_nonneg _ _) (Nat.cast_nonneg _)
        have h4 := mul_nonneg (show 0 ≤ A by linarith) h3
        rw [ite_eq_right h2, show ind S i = 1 from ite_eq_left hi, one_mul, mul_one, sub_zero, abs_le]
        generalize ind (ms l₂ l₁) j / (S.card : ℝ) = x at h3 h4 ⊢
        split_ifs <;> constructor <;> linarith
      · have h2 : l₁ i ∈ univ.image l₂ := not_not.mp fun h => hi (mem_ms.mpr h)
        have h3 : (l₁ i = l₂ j) ↔ j = ψ i := by
          rw [← hψ i h2]; exact ⟨fun h => (h₂ h).symm, fun h => by rw [h]⟩
        rw [if_congr h3 rfl rfl, show ind S i = 0 from ite_eq_right hi]
        split_ifs <;> simp
    refine (abs_sub_le _ (swM ∅ i (ψ.symm j)) _).trans ?_
    rw [abs_sub_comm (swM ∅ i (ψ.symm j))]
    change _ + |swM S i (ψ.symm j) - _| ≤ _
    linarith
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => p1 i j).trans ?_
  have e2 : ∑ i, ∑ j, |swM S i (ψ.symm j) - swM ∅ i (ψ.symm j)| = ∑ i, ∑ l, |swM S i l - swM ∅ i l| :=
    sum_congr rfl fun i _ => Equiv.sum_comp ψ.symm fun l => |swM S i l - swM ∅ i l|
  simp only [sum_add_distrib, e2, ← mul_sum, ← sum_div, sum_ind, sum_ite_eq', mem_univ, ite_true,
    ← sum_mul]
  rw [← hcs]
  have h3 := sum_abs_swM_sub_le hk S
  have h4 : (S.card : ℝ) / S.card ≤ 1 := div_self_le_one _
  have h5 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have h6 := mul_le_mul_of_nonneg_left (show (S.card : ℝ) / S.card + 1 ≤ 2 by linarith)
    (mul_nonneg (show 0 ≤ A by linarith) h5)
  have h7 := mul_le_mul_of_nonneg_right hA2 h5
  linarith

/-- A smaller graph `K₂,ₜ`. -/
theorem isMinor_K2t_of_le {s t : ℕ} (h : s ≤ t)
    (hm : IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G) :
    IsMinor (completeBipartiteGraph (Fin 2) (Fin s)) G := by
  obtain ⟨X, h1, h2, h3, h4⟩ := hm
  let f : Fin 2 ⊕ Fin s → Fin 2 ⊕ Fin t := Sum.map id (Fin.castLE h)
  have hf : Function.Injective f := Function.Injective.sumMap Function.injective_id
    (Fin.castLE_injective h)
  refine ⟨fun a => X (f a), fun a => h1 _, fun a b hab => h2 _ _ (hf.ne hab), fun a => h3 _,
    fun a b hab => h4 _ _ ?_⟩
  rcases a with a | a <;> rcases b with b | b <;> simp_all [f]

/-! ### The theorem -/

theorem continuous_sys {C : Type} [DecidableEq C] (ℓ : V → Fin k → C) (a : V → Fin k → ℝ) :
    Continuous fun η : ℝ => Zf E (sys η ℓ) a := by
  unfold Zf gibbs edgeProd sys pm
  simp only [Fintype.expect_eq_sum_div_card]
  fun_prop

/-- **The comparison with equal lists**, for the matrices of the lists. -/
theorem Zf_ordinary_le (hG : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G) (ht : 1 ≤ t)
    (hN : Num k t (3 * t + 3)) (hO : Orients G E) (hk : 64 ≤ k) {L : V → Finset ℕ} {lab : V → Fin k → ℕ}
    (hinj : ∀ v, Function.Injective (lab v)) (himg : ∀ v, univ.image (lab v) = L v)
    (hcard : ∀ v, (L v).card = k) {c : ℝ} (hc : 0 ≤ c) (hE : EdgeEstimate E k c)
    {a : V → Fin k → ℝ} (ha : Balanced E (fun e => cm (lab e.1) (lab e.2)) a) :
    Zf E (fun _ => swM (∅ : Finset (Fin k))) (0 : V → Fin k → ℝ)
      ≤ Zf E (fun e => cm (lab e.1) (lab e.2)) a
        * Real.exp (2 * (6 / (k : ℝ) ^ 2 * xi k t + c / k * (5 / (k : ℝ) ^ 2))
          * ∑ e ∈ E, ((L e.1 \ L e.2).card : ℝ)) := by
  set K := 2 * (6 / (k : ℝ) ^ 2 * xi k t + c / k * (5 / (k : ℝ) ^ 2))
    * ∑ e ∈ E, ((L e.1 \ L e.2).card : ℝ)
  let vl : V → Fin k → ℕ := fun _ i => i
  have hvl : ∀ v, Function.Injective (vl v) := fun _ => Fin.val_injective
  have key : ∀ η : ℝ, 0 < η → η ≤ 1 → Zf E (sys η vl) 0 ≤ Zf E (sys η lab) a * Real.exp K := by
    intro η h0 h1
    have pos : ∀ {ℓ : V → Fin k → ℕ} (_ : ∀ v, Function.Injective (ℓ v)) (b : V → Fin k → ℝ),
        0 < Zf E (sys η ℓ) b := fun hℓ b => expect_pos (fun x _ => mul_pos (Real.exp_pos _)
      (prod_pos fun e _ => pm_pos hk h0 h1 (hℓ _) (hℓ _) _ _)) univ_nonempty
    have b0 : Balanced E (sys η vl) (0 : V → Fin k → ℝ) := by
      refine balanced_of_shift (fun e _ c i j => ?_) (pos hvl 0)
      simp only [sys, pm]
      change (1 - η) * cm (fun i : Fin k => (i : ℕ)) (fun i : Fin k => (i : ℕ)) _ _ + η
        = (1 - η) * cm (fun i : Fin k => (i : ℕ)) (fun i : Fin k => (i : ℕ)) _ _ + η
      rw [cm_val, cm_val, swM_empty, swM_empty]
      simp only [add_left_inj]
    have h2 := insertion hG ht hN hO hk h0 h1 hinj himg hcard hc hE
    have h3 : FF E (sys η vl) = Real.log (Zf E (sys η vl) 0) :=
      FF_eq (fun e _ => pm_adm hk h0.le h1 (hvl e.1) (hvl e.2)) b0
    have h4 : FF E (sys η lab) ≤ Real.log (Zf E (sys η lab) a) :=
      FF_le (fun e _ => pm_adm hk h0.le h1 (hinj _) (hinj _))
        (fun e _ => pm_pos hk h0 h1 (hinj _) (hinj _)) ha.centred
    have h5 : Real.log (Zf E (sys η vl) 0) ≤ Real.log (Zf E (sys η lab) a) + K := by
      rw [← h3]; exact h2.trans (by linarith)
    rw [← Real.log_exp K, ← Real.log_mul (pos hinj a).ne' (Real.exp_pos _).ne'] at h5
    exact (Real.log_le_log_iff (pos hvl 0) (mul_pos (pos hinj a) (Real.exp_pos _))).mp h5
  -- the limit
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hε0 : ∀ n, 0 < ε n := fun n => by positivity
  have hε1 : ∀ n, ε n ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have e1 : sys (0 : ℝ) vl = (fun _ => swM (∅ : Finset (Fin k)) : V × V → _) := by
    funext e i j
    simp only [sys, pm, sub_zero, one_mul, add_zero]
    exact cm_val i j
  have e2 : sys (0 : ℝ) lab = fun e : V × V => cm (lab e.1) (lab e.2) := by
    funext e i j; simp [sys, pm]
  have l1 := ((continuous_sys (E := E) vl 0).tendsto 0).comp hε
  have l2 := (((continuous_sys (E := E) lab a).tendsto 0).comp hε).mul_const (Real.exp K)
  rw [e1] at l1
  rw [e2] at l2
  exact le_of_tendsto_of_tendsto' l1 l2 fun n => key _ (hε0 n) (hε1 n)

/-- The numbers: the loss is at most the gain. -/
theorem loss_le {s : ℕ} {D : ℝ} (hD : 0 ≤ D) (hk : 5 * 10 ^ 12 * ((s : ℝ) + 1) ≤ k) :
    minC s / k * (3 * D / (k : ℝ) ^ 2)
      + 2 * (6 / (k : ℝ) ^ 2 * xi k s + minC s / k * (5 / (k : ℝ) ^ 2)) * D ≤ D / 16 / (k : ℝ) ^ 2 := by
  have hk0 : (0 : ℝ) < k := k_pos
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have e1 : minC s / k * (3 * D / (k : ℝ) ^ 2)
      + 2 * (6 / (k : ℝ) ^ 2 * xi k s + minC s / k * (5 / (k : ℝ) ^ 2)) * D
      = D / (k : ℝ) ^ 2 * (12 * xi k s + 13 * (minC s / k)) := by ring
  rw [e1]
  have h5 : 12 * xi k s + 13 * (minC s / k) ≤ 1 / 16 := by
    have : 12 * xi k s + 13 * (minC s / k)
        = (12 * (14 * 10 ^ 7) * 48 * (3 * s + 3) + 13 * (200000 * (3 * s + 2))) / k := by
      unfold xi minC Quadratic.rate; push_cast; ring
    rw [this, div_le_div_iff₀ hk0 (by norm_num)]
    linarith
  refine (mul_le_mul_of_nonneg_left h5 (div_nonneg hD (sq_nonneg _))).trans (le_of_eq (by ring))

/-- **Graphs without a `K₂,ₜ` minor are weighted `k`-ECC for `k` linear in `t`.** -/
theorem wecc_of_not_minor_linear [DecidableRel G.Adj]
    (hG : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G)
    (hk : 10 ^ 13 * ((t : ℝ) + 1) ≤ k) : WECC G k := by
  classical
  -- it is enough to consider `t ≥ 1`
  obtain ⟨s, hs1, hGs, hks⟩ : ∃ s : ℕ, 1 ≤ s ∧
      ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin s)) G ∧ 5 * 10 ^ 12 * ((s : ℝ) + 1) ≤ k := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · refine ⟨1, le_rfl, fun h => hG (isMinor_K2t_of_le (Nat.zero_le _) h), ?_⟩
      push_cast at hk ⊢; linarith
    · have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      exact ⟨t, ht, hG, by linarith⟩
  obtain ⟨E, hO⟩ := exists_orients G
  have hk0 : (0 : ℝ) < k := k_pos
  have hs0 : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hk64 : 64 ≤ k := by
    have : (64 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hN : Num k s (3 * s + 3) := by
    refine ⟨by omega, ?_⟩
    rw [Quadratic.rate, div_mul_eq_mul_div, div_le_div_iff₀ hk0 (by norm_num)]
    push_cast; linarith
  have hE : EdgeEstimate E k (minC s) := edgeEstimate_of_not_minor hGs (by unfold minC; linarith) hO
  have hC1 := one_le_minC s
  refine wecc_of_loss hO hk64 (by rw [div_le_iff₀ hk0]; unfold minC; linarith) hE fun L hL => ?_
  -- any labelling
  let lab : V → Fin k → ℕ := fun v => (L v).orderEmbOfFin (hL v)
  have hinj : ∀ v, Function.Injective (lab v) := fun v => ((L v).orderEmbOfFin (hL v)).injective
  have himg : ∀ v, univ.image (lab v) = L v := fun v => by
    rw [← coe_inj, coe_image, coe_univ, Set.image_univ]
    exact range_orderEmbOfFin (L v) (hL v)
  refine ⟨lab, hinj, himg, fun P hP a ha _ => ?_⟩
  have hadm : ∀ e ∈ E, Adm k (P e) := fun e _ => (hP e).adm
  have hadc : ∀ e ∈ E, Adm k (cm (lab e.1) (lab e.2)) := fun e _ => cm_adm hk64 (hinj _) (hinj _)
  obtain ⟨b, hb⟩ := hE.exists_balanced (P := fun e => cm (lab e.1) (lab e.2)) hadc
  set D := ∑ e ∈ E, ((L e.1 \ L e.2).card : ℝ) with hD
  have hD0 : 0 ≤ D := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h1 := Zf_ordinary_le hGs hs1 hN hO hk64 hinj himg hL (by linarith) hE hb
  -- the switches
  have h2 := hE.Zf_le_exp hadm hadc ha hb
  have h3 : ∑ e ∈ E, avg₂ (fun i j => |cm (lab e.1) (lab e.2) i j - P e i j|) ≤ 3 * D / (k : ℝ) ^ 2 := by
    rw [hD, mul_sum, sum_div]
    refine sum_le_sum fun e _ => ?_
    rw [avg₂_eq_sum]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    obtain ⟨ψ, hψ, hM⟩ := (hP e).shape
    rw [hM]
    have := sum_abs_edgeM_cm_le hk64 (hinj e.1) (hinj e.2) hψ
    rwa [show univ.image (lab e.1) \ univ.image (lab e.2) = L e.1 \ L e.2 by rw [himg, himg]] at this
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ minC s / k by positivity)
  refine h1.trans ((mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans ?_)
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ha.pos.le
  exact (add_le_add_left h4 _).trans (loss_le hD0 hks)

/-- **Graphs without a `K₂,ₜ` minor are `k`-ECC for all `k ≥ 10 ^ 13 * (t + 1)`.** -/
theorem eccAt_of_not_minor_linear [DecidableRel G.Adj]
    (hG : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G) (hk : 10 ^ 13 * (t + 1) ≤ k) :
    G.ECCAt k := by
  refine (wecc_of_not_minor_linear hG ?_).eccAt
  exact_mod_cast hk

omit [NeZero k] in
/-- **The order of the threshold is `t`.** The class of the graphs without a `K₂,ₜ` minor is `k`-ECC for all
`k ≥ 10 ^ 13 * (t + 1)`, and if it is `k`-ECC for all `k ≥ K`, `K ≥ 1`, then `t ≤ 2 * K + 2`. -/
theorem threshold_linear (t : ℕ) :
    (∀ k ≥ 10 ^ 13 * (t + 1), ClassECCAt
      (fun G => ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G) k) ∧
    ∀ K ≥ 1, (∀ k ≥ K, ClassECCAt
      (fun G => ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G) k) → t ≤ 2 * K + 2 := by
  refine ⟨fun k hk => ?_, fun K hK h => le_threshold hK h⟩
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk
  have : NeZero k := ⟨hk0.ne'⟩
  intro V _ _ G _ hG
  exact eccAt_of_not_minor_linear hG hk

end Outerplanar.Wecc.Dichotomy

#print axioms Outerplanar.Wecc.Dichotomy.wecc_of_not_minor_linear
#print axioms Outerplanar.Wecc.Dichotomy.eccAt_of_not_minor_linear
#print axioms Outerplanar.Wecc.Dichotomy.threshold_linear
