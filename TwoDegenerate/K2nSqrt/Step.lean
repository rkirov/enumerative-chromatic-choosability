/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import TwoDegenerate.K2nSqrt.Endpoints

/-!
# Extending a counterexample by a hub list

The mixed-pair class estimate in Classes.lean suffices to prove the
one-step construction. In the large-width range its two rectangles
together pay twice the entire off-diagonal decrease of the target.
-/

namespace SimpleGraph.TwoDegenerate.K2nSqrt

open Real Finset

variable {k n : ℕ} {A B : Finset ℕ} {T : Fin n → Finset ℕ}

private lemma mixed_large {r w : ℝ} (hk : 6 ≤ k) (hr : 1 ≤ r)
    (hs : 2 ≤ (k:ℝ)-r) (hw : 0 ≤ w) (hn : 2*((k:ℝ)-1)^2 ≤ (n:ℝ))
    (h : lowerG k r (n*ell k) (n*del k) (del k/ell k) w <
      target k (n*ell k) (n*del k)) :
    2*k*((k:ℝ)-1)*exp (-(n*ell k)-n*del k) ≤
      2*r*(k-r)*exp (-(n*ell k/2)-n*del k+(1-r/(2*(k-r)))*w) := by
  have hk' : (6:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < (k:ℝ)-r := by linarith
  have hd : r * exp w ≤ (k:ℝ) + 1/8 := by
    refine le_trans ?_ (h.le.trans (target_tail hk hn))
    unfold lowerG
    have : 0 ≤ r-1 := by linarith
    exact le_trans (le_trans (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_right (by positivity))) (le_add_of_nonneg_right (by positivity))
  have hw' : r/(2*(k-r))*w ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left (add_one_le_exp w) hr0.le, hd, hs]
  have hx : (k:ℝ)-2 ≤ n*ell k/2 := by
    have hz := mul_le_mul_of_nonneg_left (ell_ge (by omega : 3 ≤ k)) (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    refine le_trans ?_ (div_le_div_of_nonneg_right hz (by norm_num))
    field_simp
    nlinarith
  have he : (k:ℝ) ≤ exp (n*ell k/2 + (1-r/(2*(k-r)))*w) := by
    refine le_trans ?_ (exp_le_exp.mpr (show (k:ℝ)-3 ≤ _ by linarith))
    rw [show (k:ℝ)-3 = (k-3)/2+(k-3)/2 by ring, exp_add]
    have ht := add_one_le_exp (((k:ℝ)-3)/2)
    nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ ((k:ℝ)-3)/2+1) ht]
  have hmul : (k:ℝ)-1 ≤ r*(k-r) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show (0:ℝ) ≤ k-r-1 by linarith)]
  rw [show -(n*ell k/2)-n*del k+(1-r/(2*(k-r)))*w =
    (n*ell k/2+(1-r/(2*(k-r)))*w)+ (-(n*ell k)-n*del k) by ring, exp_add,
    ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  nlinarith only [mul_le_mul hmul he hk0.le (mul_nonneg hr0.le hs0.le)]

private lemma near_target {r w : ℝ} (hk : 6 ≤ k) (hr : 1 ≤ r)
    (hs : 2 ≤ (k:ℝ)-r) (hw : 0 ≤ w)
    (hn : (n:ℝ)+7 ≤ 4*log 2*((k:ℝ)-1)^2) :
    target k (n*ell k) (n*del k) ≤ lowerG k r (n*ell k) (n*del k) (del k/ell k) w := by
  have h : (6:ℝ) ≤ k := by exact_mod_cast hk
  have hk3 : 3 ≤ k := by omega
  have hk0 : (0:ℝ) < k := by linarith
  have hk2 : (0:ℝ) < k-2 := by linarith
  have ha := (rate_bounds hk).1
  have ha0 := div_nonneg (del_nonneg hk3) (ell_pos hk3).le
  by_cases hsmall : (n:ℝ) ≤ 2*((k:ℝ)-1)^2
  · exact two_endpoints hk (Nat.cast_nonneg _) (.inr hr) hs hw
      (by rw [ite_eq_right (by linarith : r ≠ 0)]; exact hsmall)
  have hd : del k/ell k ≤ 1/((k:ℝ)-2) := by
    rw [div_le_iff₀ (ell_pos hk3)]
    refine (del_le hk3).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (ell_ge hk3)
      (by positivity : 0 ≤ 1/((k:ℝ)-2))))
    exact le_of_eq (by field_simp)
  have he : (1+3*(del k/ell k)/4-1)^2 ≤ 1/((k:ℝ)*(k-2)) := by
    refine (pow_le_pow_left₀ (by linarith : 0 ≤ 1+3*(del k/ell k)/4-1)
      (by linarith : 1+3*(del k/ell k)/4-1 ≤ 3*(1/((k:ℝ)-2))/4) 2).trans ?_
    field_simp
    linarith
  have hy : (n:ℝ)*del k/4 + 1/((k:ℝ)*(k-2)) ≤ log 2 := by
    refine le_trans (add_le_add_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (del_le hk3) (Nat.cast_nonneg n)) (by norm_num : (0:ℝ) ≤ 4)) _) ?_
    field_simp
    linarith [log_two_lt_d9]
  have hp := private_bound (r := r) (w := w) (y := n*del k/4) hs (by linarith)
    (by linarith : 1 ≤ 1+3*(del k/ell k)/4) (by linarith) (le_refl (0:ℝ)) (by linarith)
  by_contra! hf
  have hm := mixed_large hk hr hs hw (le_of_not_ge hsmall) hf
  have ho := mul_nonneg (mul_nonneg (show 0 ≤ r by linarith) (sub_nonneg.mpr hr))
    (exp_pos (-(n*ell k)-n*del k+(2+del k/ell k)*w)).le
  have ht : 0 ≤ (k:ℝ)*(k-1)*exp (-(n*ell k)-n*del k) :=
    mul_nonneg (mul_nonneg hk0.le (by linarith)) (exp_pos _).le
  unfold target lowerG at hf
  linarith only [hp,hm,ho,hf,ht]

/-- The real comparison used to bridge ECC and fibre products. -/
noncomputable def ordinary (k n : ℕ) : ℝ :=
  (k:ℝ)*(k-1)^n + k*((k:ℝ)-1)*(k-2)^n

lemma ordinary_cast (hk : 2 ≤ k) (n : ℕ) :
    (((completeBipartiteGraph (Fin 2) (Fin n)).colConst k : ℕ) : ℝ) = ordinary k n := by
  rw [K2n.colConst_K2n, ordinary]
  push_cast [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub hk]
  rfl

lemma ecc_fibres (hk : 2 ≤ k) :
    (completeBipartiteGraph (Fin 2) (Fin n)).ECCAt k ↔
    ∀ A B : Finset ℕ, ∀ T : Fin n → Finset ℕ, A.card = k → B.card = k →
      (∀ w, (T w).card = k) → ordinary k n ≤ ∑ a ∈ A, ∑ b ∈ B, pf T a b := by
  constructor
  · intro h A B T hA hB hT
    let L : ListAssignment (Fin 2 ⊕ Fin n) :=
      Sum.elim (fun i => if i = 0 then A else B) T
    have hc := h L (by
      rintro (i|w)
      · simp only [L, Sum.elim_inl]; split <;> assumption
      · exact hT w)
    rw [col_completeBipartite_two_right] at hc
    simp only [L, Sum.elim_inl, Sum.elim_inr, ↓reduceIte, one_ne_zero] at hc
    rw [← ordinary_cast hk]
    unfold pf
    exact_mod_cast hc
  · intro h L hL
    have hc := h (L (.inl 0)) (L (.inl 1)) (fun w => L (.inr w)) (hL _) (hL _) (fun w => hL _)
    rw [← ordinary_cast hk] at hc
    unfold pf at hc
    rw [col_completeBipartite_two_right]
    exact_mod_cast hc

/-- Extension by A discounts all of (A ∖ B) × (A ∩ B). -/
private lemma rectangle (hk : 6 ≤ k) (hA : A.card = k) (hB : B.card = k)
    (hT : ∀ w, (T w).card = k)
    (hfail : (∑ a ∈ A, ∑ b ∈ B, pf T a b) < ordinary k n)
    (he : (completeBipartiteGraph (Fin 2) (Fin (n+1))).ECCAt k) :
    (∑ a ∈ A \ B, ∑ b ∈ A ∩ B, pf T a b) < (k:ℝ)*(k-1)*(k-2)^n := by
  let U : Fin (n+1) → Finset ℕ := Fin.cons A T
  have hU : ∀ w, (U w).card = k := by
    intro w
    cases w using Fin.cases with
    | zero => simpa [U] using hA
    | succ w => simpa [U] using hT w
  have he' := (ecc_fibres (by omega : 2 ≤ k)).mp he A B U hA hB hU
  have bound : (∑ a ∈ A, ∑ b ∈ B, pf U a b) +
      (∑ a ∈ A \ B, ∑ b ∈ A ∩ B, pf T a b) ≤
      ((k:ℝ)-1)*(∑ a ∈ A, ∑ b ∈ B, pf T a b) := by
    have sub : ∑ a ∈ A \ B, ∑ b ∈ A ∩ B, pf T a b =
        ∑ a ∈ A, ∑ b ∈ B, if a ∉ B ∧ b ∈ A then pf T a b else 0 := by
      rw [← filter_notMem_eq_sdiff, inter_comm A B, ← filter_mem_eq_inter]
      simp only [sum_filter, ite_and]
      refine sum_congr rfl fun a _ => ?_
      by_cases ha : a ∈ B <;> simp [ha]
    rw [sub, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun a ha => ?_
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun b hb => ?_
    have hp := pf_pos (by omega : 3 ≤ k) hT a b
    have hu : pf U a b = ((A \ {a,b}).card : ℝ) * pf T a b := by
      unfold pf
      rw [Fin.prod_univ_succ]
      simp [U]
    rw [hu]
    by_cases hab : a = b
    · subst b
      rw [card_sdiff_single_real hA, ind_mem _ ha, ite_eq_right (by simp [hb])]
      linarith
    rw [card_sdiff_pair_real hA hab, ind_mem _ ha]
    by_cases hb' : b ∈ A
    · rw [ind_mem _ hb']
      split <;> nlinarith
    · rw [ind_not_mem _ hb', ite_eq_right (by simp [hb'])]
      linarith
  have hm : (0:ℝ) < k-1 := by
    have : (6:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hlt := mul_lt_mul_of_pos_left hfail hm
  unfold ordinary at he' hlt
  rw [pow_succ, pow_succ] at he'
  linarith only [he', hlt, bound]


private lemma overlap_step (hk : 6 ≤ k) (hA : A.card = k) (hB : B.card = k)
    (hTsub : ∀ w, T w ⊆ A ∪ B) (hT : ∀ w, (T w).card = k)
    (hr : 1 ≤ (A ∩ B).card) (hrk : (A ∩ B).card + 1 < k)
    (he : (completeBipartiteGraph (Fin 2) (Fin (n+1))).ECCAt k)
    (hn : 2*((k:ℝ)-1)^2 ≤ (n:ℝ)) :
    ordinary k n ≤ ∑ a ∈ A, ∑ b ∈ B, pf T a b := by
  by_contra! hfail
  have hk3 : 3 ≤ k := by omega
  have hk' : (6:ℝ) ≤ k := by exact_mod_cast hk
  have hm : (0:ℝ) < k-1 := by linarith
  have h₁ := rectangle hk hA hB hT hfail he
  have flip (X Y : Finset ℕ) : ∑ a ∈ X, ∑ b ∈ Y, pf T a b =
      ∑ b ∈ Y, ∑ a ∈ X, pf T b a := by
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by
      unfold pf
      rw [pair_comm]
  have h₂ := rectangle hk hB hA hT ((flip A B) ▸ hfail) he
  rw [inter_comm B A, flip] at h₂
  unfold ordinary at hfail
  rw [← pow_mul_target hk3] at hfail
  have hnorm := lt_of_mul_lt_mul_left
    ((lowerG_le_sum hk3 hA hB hTsub hT hr hrk.le).trans_lt hfail) (pow_nonneg hm.le n)
  have hs : 2 ≤ (k:ℝ)-(A ∩ B).card := by
    have : ((A ∩ B).card:ℝ)+1+1 ≤ k := by exact_mod_cast hrk
    linarith
  have hr1 : (1 : ℝ) ≤ (A ∩ B).card := by exact_mod_cast hr
  have hs1 : (1 : ℝ) ≤ k - (A ∩ B).card := by linarith
  have hPc : ((A \ B).card : ℝ) = k - (A ∩ B).card := by
    have := card_sdiff_add_card_inter A B
    rw [hA] at this
    have h2 : ((A \ B).card : ℝ) + (A ∩ B).card = k := by exact_mod_cast this
    linarith
  have hQc : ((B \ A).card : ℝ) = k - (A ∩ B).card := by
    have := card_sdiff_add_card_inter B A
    rw [hB, inter_comm] at this
    have h2 : ((B \ A).card : ℝ) + (A ∩ B).card = k := by exact_mod_cast this
    linarith
  have hsum3 : ∀ w, ((A ∩ B ∩ T w).card : ℝ) + ((A \ B ∩ T w).card : ℝ) +
      ((B \ A ∩ T w).card : ℝ) = k := fun w => by
    exact_mod_cast card_parts (hTsub w) (hT w)
  have hir : ∀ w, ((A ∩ B ∩ T w).card : ℝ) ≤ (A ∩ B).card := fun w => by
    exact_mod_cast card_le_card inter_subset_left
  have hjs : ∀ w, ((A \ B ∩ T w).card : ℝ) ≤ k - (A ∩ B).card := fun w => by
    rw [← hPc]; exact_mod_cast card_le_card inter_subset_left
  have hls : ∀ w, ((B \ A ∩ T w).card : ℝ) ≤ k - (A ∩ B).card := fun w => by
    rw [← hQc]; exact_mod_cast card_le_card inter_subset_left
  have hM := termM hk3 hT hr1 hs1 rfl hPc hQc hsum3 (by ring) hir hjs hls
  have hw : 0 ≤ ell k * (n * (A ∩ B).card - ∑ w, ((A ∩ B ∩ T w).card : ℝ)) / (A ∩ B).card := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply mul_nonneg (ell_pos hk3).le
    have h := sum_le_sum (s := univ) (fun w _ => hir w)
    rw [sum_const_fin] at h
    linarith
  have hmix := (mul_le_mul_of_nonneg_left (mixed_large hk hr1 hs hw hn hnorm)
    (pow_nonneg hm.le n)).trans hM
  have heq := pow_mul_target (n := n) hk3
  unfold target at heq
  linarith only [heq,hmix,h₁,h₂]

/-- Either the width is small or we have the comparison one step later.
The disjoint case needs only the width bound. -/
theorem comparison (hk : 6 ≤ k) (hlim : (n:ℝ) ≤ 4*((k:ℝ)-1)^2)
    (hstep : ((n:ℝ) ≤ 2*((k:ℝ)-1)^2 ∨ (n:ℝ)+7 ≤ 4*log 2*((k:ℝ)-1)^2) ∨
      (completeBipartiteGraph (Fin 2) (Fin (n+1))).ECCAt k) :
    (completeBipartiteGraph (Fin 2) (Fin n)).ECCAt k := by
  have hk3 : 3 ≤ k := by omega
  have hk' : (6:ℝ) ≤ k := by exact_mod_cast hk
  rw [ecc_fibres (by omega : 2 ≤ k)]
  intro A B V hA hB hV
  choose T hTsub hT hle using fun w => K2n.exists_push (B := B) hA (hV w)
  refine le_trans (b := ∑ a ∈ A, ∑ b ∈ B, pf T a b) ?_ (sum_le_sum fun a ha =>
    sum_le_sum fun b hb => by
      have h := Finset.prod_le_prod (s := univ) (fun w _ => hle w a ha b hb)
      unfold pf
      exact_mod_cast h)
  unfold ordinary
  have hrk : (A ∩ B).card ≤ k := hA ▸ card_le_card inter_subset_left
  rw [← pow_mul_target hk3]
  have hpow0 : (0 : ℝ) ≤ ((k : ℝ) - 1) ^ n := pow_nonneg (by linarith) n
  rcases Nat.eq_zero_or_pos (A ∩ B).card with h0 | h1
  · -- `r = 0`: all of `A × B` is private.
    have hAB : A ∩ B = ∅ := card_eq_zero.mp h0
    have hPc : ((A \ B).card : ℝ) = k := by
      rw [Finset.sdiff_eq_self_iff_disjoint.mpr (Finset.disjoint_iff_inter_eq_empty.mpr hAB), hA]
    have hQc : ((B \ A).card : ℝ) = k := by
      rw [Finset.sdiff_eq_self_iff_disjoint.mpr
        (Finset.disjoint_iff_inter_eq_empty.mpr (inter_comm B A ▸ hAB)), hB]
    have hsum3 : ∀ w, ((A ∩ B ∩ T w).card : ℝ) + ((A \ B ∩ T w).card : ℝ) +
        ((B \ A ∩ T w).card : ℝ) = k := fun w => by
      exact_mod_cast card_parts (hTsub w) (hT w)
    have hPQ := termPQ (r := 0) hk3 hT (by linarith) hPc hQc hsum3 (by ring)
      (fun w => by rw [hAB, empty_inter, card_empty, Nat.cast_zero])
      (fun w => by rw [← hPc]; exact_mod_cast card_le_card inter_subset_left)
      (fun w => by rw [← hQc]; exact_mod_cast card_le_card inter_subset_left)
    simp only [zero_div, zero_mul, sub_zero, div_zero, mul_zero] at hPQ
    have hsplit := sum_split A B (pf T)
    rw [hAB] at hsplit
    simp only [sum_empty, offDiag_empty, zero_add, sum_const_zero] at hsplit
    rw [hsplit]
    have hz := two_endpoints (r := 0) (n := n) (w := 0) hk (Nat.cast_nonneg n)
      (.inl rfl) (by linarith) le_rfl (by simpa using hlim)
    simp only [lowerG, zero_mul, zero_div, sub_zero, mul_zero, add_zero, zero_add] at hz
    calc ((k : ℝ) - 1) ^ n * target k (n * ell k) (n * del k)
        ≤ ((k : ℝ) - 1) ^ n * ((k : ℝ) ^ 2 * exp (-(n * del k / 4))) :=
          mul_le_mul_of_nonneg_left hz hpow0
      _ ≤ _ := by
          exact hPQ
  rcases Nat.lt_or_ge ((A ∩ B).card + 1) k with h2 | h2
  · -- `1 ≤ r ≤ k - 2`.
    have hr : (1:ℝ) ≤ (A ∩ B).card := by exact_mod_cast h1
    have hs : 2 ≤ (k:ℝ)-(A ∩ B).card := by
      have : ((A ∩ B).card:ℝ)+1+1 ≤ k := by exact_mod_cast h2
      linarith
    let w := ell k * (n * (A ∩ B).card - ∑ w, ((A ∩ B ∩ T w).card : ℝ)) / (A ∩ B).card
    have hw : 0 ≤ w := by
      apply div_nonneg _ (Nat.cast_nonneg _)
      apply mul_nonneg (ell_pos hk3).le
      have : ∑ w, ((A ∩ B ∩ T w).card : ℝ) ≤ ∑ _w : Fin n, ((A ∩ B).card : ℝ) :=
        sum_le_sum fun w _ => by exact_mod_cast card_le_card inter_subset_left
      rw [sum_const_fin] at this
      linarith
    by_cases hn : (n:ℝ) ≤ 2*((k:ℝ)-1)^2
    · have hle := two_endpoints (n := n) hk (Nat.cast_nonneg n) (.inr hr) hs hw
        (by rw [ite_eq_right (by linarith : ((A ∩ B).card:ℝ) ≠ 0)]; exact hn)
      exact (mul_le_mul_of_nonneg_left hle hpow0).trans
        (lowerG_le_sum hk3 hA hB hTsub hT h1 h2.le)
    rcases hstep with hnear|he
    case inr =>
      rw [pow_mul_target hk3]
      exact overlap_step hk hA hB hTsub hT h1 h2 he (le_of_not_ge hn)
    have hle := near_target hk hr hs hw (hnear.resolve_left hn)
    exact (mul_le_mul_of_nonneg_left hle hpow0).trans
      (lowerG_le_sum hk3 hA hB hTsub hT h1 h2.le)
  rcases Nat.lt_or_ge (A ∩ B).card k with h3 | h3
  · -- `r = k - 1`: Kaul et al. Lemma 6.
    rw [pow_mul_target hk3]
    exact lemma6 hk3 hA hB hTsub hT (by omega)
  · -- `r = k`: every list is `A`.
    rw [pow_mul_target hk3]
    have hr : (A ∩ B).card = k := le_antisymm hrk h3
    have h := sum_ge_diag_add (T := T) hk3 hA hB hT
    have hD : ((k : ℝ)) * ((k : ℝ) - 1) ^ n ≤ ∑ a ∈ A ∩ B, pf T a a := by
      have : ∑ _a ∈ A ∩ B, ((k : ℝ) - 1) ^ n ≤ ∑ a ∈ A ∩ B, pf T a a :=
        sum_le_sum fun a _ => pf_diag_ge hk3 hT a
      rw [sum_const, hr, nsmul_eq_mul] at this; exact this
    rw [hr] at h
    nlinarith

/-- A wider positive range by concavity in the ordinary fibre ratio.
Developed in this project from the four-class AM–GM bound. -/
theorem completeBipartite_two_eccAt_twice_sq (hk : 6 ≤ k) (hn : n ≤ 2*(k-1)^2) :
    (completeBipartiteGraph (Fin 2) (Fin n)).ECCAt k := by
  have h : (n:ℝ) ≤ 2*((k:ℝ)-1)^2 := by
    have h' : (n:ℝ) ≤ 2*((k-1:ℕ):ℝ)^2 := by exact_mod_cast hn
    rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at h'
  exact comparison hk (by linarith [sq_nonneg ((k:ℝ)-1)]) (.inl (.inl h))

/-- A constant additive error on the positive side of the transition,
from the two-endpoint proof and mixed-class estimate developed here. -/
theorem eccAt_near (hk : 6 ≤ k) (hn : (n:ℝ)+7 ≤ 4*log 2*((k:ℝ)-1)^2) :
    (completeBipartiteGraph (Fin 2) (Fin n)).ECCAt k := by
  refine comparison hk ?_ (.inl (.inr hn))
  nlinarith [mul_le_mul_of_nonneg_right (show log 2 ≤ 1 by linarith [log_two_lt_d9])
    (sq_nonneg ((k:ℝ)-1))]

end SimpleGraph.TwoDegenerate.K2nSqrt
