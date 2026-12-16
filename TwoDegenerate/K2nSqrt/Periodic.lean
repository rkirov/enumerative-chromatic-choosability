/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import TwoDegenerate.K2nSqrt.Step

/-!
# A single witness for all large widths

Evaluate the four types of Kaul et al. (arXiv:2207.04831, Lemma 11)
at a multiple of four just above 4 log(2) (k−1)². The count there beats even the diagonal term of the
ordinary count, so each further right list can be a copy of the first hub.
The uniform estimate and extension argument are from this project.
-/

namespace SimpleGraph.TwoDegenerate.K2nSqrt

open Real Finset

variable {k n : ℕ}

/-- Once below the diagonal term, extension by one hub list suffices. -/
lemma below_diag (hk : 2 ≤ k) {A B : Finset ℕ} {T : Fin n → Finset ℕ}
    (hA : A.card = k) (hB : B.card = k) (hT : ∀ w, (T w).card = k)
    (hlt : (∑ a ∈ A, ∑ b ∈ B, pf T a b) < (k:ℝ)*(k-1)^n) :
    ∀ j ≥ n, ¬ (completeBipartiteGraph (Fin 2) (Fin j)).ECCAt k := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hi : ∀ j ≥ n, ∃ U : Fin j → Finset ℕ, (∀ w, (U w).card = k) ∧
      (∑ a ∈ A, ∑ b ∈ B, pf U a b) < (k:ℝ)*(k-1)^j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact ⟨T,hT,hlt⟩
    | succ j _ ih =>
      obtain ⟨U,hU,hlt'⟩ := ih
      refine ⟨Fin.cons A U, ?_, ?_⟩
      · intro w
        cases w using Fin.cases with
        | zero => simpa using hA
        | succ w => simpa using hU w
      rw [pow_succ, ← mul_assoc]
      refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right hlt' (by linarith))
      rw [sum_mul]
      refine sum_le_sum fun a ha => ?_
      rw [sum_mul]
      refine sum_le_sum fun b _ => ?_
      have hc : ((A \ {a,b}).card : ℝ) ≤ k-1 := by
        by_cases h : a = b
        · subst b
          rw [card_sdiff_single_real hA, ind_mem _ ha]
        rw [card_sdiff_pair_real hA h, ind_mem _ ha]
        unfold ind; split <;> linarith
      unfold pf
      rw [Fin.prod_univ_succ, mul_comm _ ((k:ℝ)-1)]
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
  intro j hj he
  obtain ⟨U,hU,hlt'⟩ := hi j hj
  have h := (ecc_fibres hk).mp he A B U hA hB hU
  unfold ordinary at h
  have : (0:ℝ) ≤ k-2 := by linarith
  have : (0:ℝ) ≤ k-1 := by linarith
  exact hlt'.not_ge ((le_add_of_nonneg_right (by positivity)).trans h)

private noncomputable def batch (U V W X : Finset ℕ) (a b : ℕ) : ℝ :=
  ((U \ {a,b}).card : ℝ) * (V \ {a,b}).card * (W \ {a,b}).card * (X \ {a,b}).card

private lemma repeat_batch {U V W X : Finset ℕ} (hU : U.card = k) (hV : V.card = k)
    (hW : W.card = k) (hX : X.card = k) (q : ℕ) :
    ∃ T : Fin (4*q) → Finset ℕ, (∀ w, (T w).card = k) ∧
      ∀ a b, pf T a b = (batch U V W X a b)^q := by
  induction q with
  | zero => exact ⟨fun _ => U, fun _ => hU, fun a b => by simp [pf]⟩
  | succ q ih =>
    obtain ⟨T,hT,h⟩ := ih
    rw [Nat.mul_succ]
    refine ⟨Fin.cons U (Fin.cons V (Fin.cons W (Fin.cons X T))), ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hU
      | succ i =>
        cases i using Fin.cases with
        | zero => simpa using hV
        | succ i =>
          cases i using Fin.cases with
          | zero => simpa only [Fin.cons_succ, Fin.cons_zero] using hW
          | succ i =>
            cases i using Fin.cases with
            | zero => simpa only [Fin.cons_succ, Fin.cons_zero] using hX
            | succ i => simpa only [Fin.cons_succ, Fin.cons_zero] using hT i
    intro a b
    rw [pow_succ, ← h]
    unfold pf batch
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring

private lemma batch_decay {m t : ℝ} (hm : 5 ≤ m) (ht : m^2*log 2+1 ≤ t) :
    ((m-1)^2+4*(m-1))*exp (-(2*t/m)) + 4*exp (-(t/m^2)) < 2 := by
  have hm0 : 0 < m := by linarith
  have h2 : 25 ≤ m^2 := by nlinarith
  have ht' : 11/8*m ≤ 2*t/m := by
    rw [le_div_iff₀ hm0]
    nlinarith only [ht, mul_le_mul_of_nonneg_left
      (show (11:ℝ)/16 ≤ log 2 by linarith [log_two_gt_d9]) (sq_nonneg m)]
  have he : 7/10*m^4 ≤ exp (2*t/m) := by
    have hu : 27/10*(11/32*m) ≤ exp (11/32*m) := by
      have h := exp_ge_tangent (11/32*m) 1
      nlinarith only [h,mul_le_mul_of_nonneg_right
        (show (27:ℝ)/10 ≤ exp 1 by linarith [exp_one_gt_d9]) hm0.le]
    refine le_trans ?_ (exp_le_exp.mpr ht')
    rw [show 11/8*m = (4:ℕ)*(11/32*m) by norm_num; ring, exp_nat_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hu 4)
    linarith only [show 0 ≤ m^4 by positivity]
  have ha : ((m-1)^2+4*(m-1))*exp (-(2*t/m)) < 2/(1+m^2) := by
    rw [exp_neg, ← div_eq_mul_inv, div_lt_div_iff₀ (exp_pos _) (by positivity)]
    have hc : (m-1)^2+4*(m-1) ≤ 4/3*m^2 := by nlinarith [sq_nonneg (m-3)]
    have hd := mul_le_mul_of_nonneg_right hc (show 0 ≤ 1+m^2 by positivity)
    nlinarith only [he,hd,mul_nonneg (sub_nonneg.mpr h2) (sq_nonneg m),h2]
  have hb : 4*exp (-(t/m^2)) ≤ 2*m^2/(1+m^2) := by
    have hq : log 2+1/m^2 ≤ t/m^2 := by field_simp; linarith
    have he' := exp_le_exp.mpr hq
    rw [exp_add, exp_log (by norm_num : (0:ℝ) < 2)] at he'
    rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (by positivity)]
    have h := add_one_le_exp (1/m^2)
    have h' := mul_le_mul_of_nonneg_left h (sq_nonneg m)
    rw [mul_add, mul_div_cancel₀ _ (by positivity : m^2 ≠ 0)] at h'
    linarith only [h',mul_le_mul_of_nonneg_left he' (sq_nonneg m)]
  refine lt_of_lt_of_eq (add_lt_add_of_lt_of_le ha hb) ?_
  field_simp

private lemma batch_estimate {m : ℝ} {q : ℕ} (hm : 5 ≤ m) (hq : m^2*log 2+1 ≤ q) :
    (m-1)*(m^4)^q + ((m-1)^2+4*(m-1))*(m^2*(m-1)^2)^q +
      4*(m^2*(m-1)*(m+1))^q < (m+1)*m^(4*q) := by
  have hm0 : 0 < m := by linarith
  have hm1 : 0 ≤ m-1 := by linarith
  have a : (m^2*(m-1)^2)^q ≤ (m^4)^q * exp (-(2*q/m)) := by
    have h : m-1 ≤ m * exp (-1/m) := by
      have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-1/m)) hm0.le
      rw [mul_add, mul_div_cancel₀ _ hm0.ne'] at h
      linarith
    have h' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm1 h 2) (sq_nonneg m)
    have e : (m^4 * exp (2*(-1/m)))^q = (m^4)^q * exp (-(2*q/m)) := by
      rw [mul_pow, ← exp_nat_mul, show (q:ℝ)*(2*(-1/m)) = -(2*q/m) by ring]
    rw [← e]
    apply pow_le_pow_left₀ (by positivity)
    rw [two_mul, exp_add]
    linarith
  have b : (m^2*(m-1)*(m+1))^q ≤ (m^4)^q * exp (-(q/m^2)) := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-1/m^2)) (show 0 ≤ m^4 by positivity)
    have h' : m^2*(m-1)*(m+1) ≤ m^4*exp (-1/m^2) := by
      refine le_trans (le_of_eq ?_) h
      field_simp
      ring
    have hb := pow_le_pow_left₀ (by positivity) h' q
    rw [mul_pow (m^4), ← exp_nat_mul, show (q:ℝ)*(-1/m^2) = -(q/m^2) by ring] at hb
    exact hb
  rw [pow_mul]
  have hp : 0 < (m^4)^q := by positivity
  linarith only [mul_le_mul_of_nonneg_left a
    (show 0 ≤ (m-1)^2+4*(m-1) by positivity), b,
    mul_lt_mul_of_pos_left (batch_decay hm hq) hp]

private lemma batch_sum {I : Finset ℕ} {u v x y : ℕ} (hk : 6 ≤ k)
    (hc : I.card + 2 = k) (hu : u ∉ I) (hv : v ∉ I) (hx : x ∉ I) (hy : y ∉ I)
    (huv : u ≠ v) (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y)
    (hxy : x ≠ y) (q : ℕ) (hq : ((k:ℝ)-1)^2*log 2+1 ≤ q) :
    (∑ a ∈ insert u (insert v I), ∑ b ∈ insert x (insert y I),
      (batch (insert u (insert x I)) (insert v (insert y I))
        (insert u (insert y I)) (insert v (insert x I)) a b)^q) <
        (k:ℝ)*(k-1)^(4*q) := by
  let U := insert u (insert x I)
  let V := insert v (insert y I)
  let W := insert u (insert y I)
  let X := insert v (insert x I)
  have hU : U.card = k := by simp [U,hux,hu,hx]; omega
  have hV : V.card = k := by simp [V,hvy,hv,hy]; omega
  have hW : W.card = k := by simp [W,huy,hu,hy]; omega
  have hX : X.card = k := by simp [X,hvx,hv,hx]; omega
  let m : ℝ := k-1
  let F (a b : ℕ) := (batch U V W X a b)^q
  let R := (m^2*(m-1)^2)^q
  let P := (m^2*(m-1)*(m+1))^q
  have hk' : (6:ℝ) ≤ k := by exact_mod_cast hk
  have hm : 5 ≤ m := by unfold m; linarith
  have hr : (I.card:ℝ) = m-1 := by
    have : (I.card:ℝ) + 2 = k := by exact_mod_cast hc
    unfold m; linarith
  have hm0 : 0 ≤ m-1 := by linarith
  have hR : 0 ≤ R := by unfold R; positivity
  have hII : (∑ a ∈ I, ∑ b ∈ I, F a b) ≤ (m-1)*(m^4)^q+(m-1)^2*R := by
    have hb : ∀ a ∈ I, ∑ b ∈ I, F a b ≤ (m^4)^q + I.card * R := by
      intro a ha
      calc ∑ b ∈ I, F a b
          ≤ ∑ b ∈ I, ((if b = a then (m^4)^q else 0) + R) := by
            refine sum_le_sum fun b hb => ?_
            by_cases e : b = a
            · subst b
              have eq : F a a = (m^4)^q := by
                unfold F batch
                rw [card_sdiff_single_real hU, card_sdiff_single_real hV,
                  card_sdiff_single_real hW, card_sdiff_single_real hX]
                simp [ind,U,V,W,X,ha,m]
                ring
              rw [eq, ite_eq_left rfl]; linarith
            rw [ite_eq_right e, zero_add]
            have eq : F a b = ((m-1)^4)^q := by
              unfold F batch
              rw [card_sdiff_pair_real hU (Ne.symm e), card_sdiff_pair_real hV (Ne.symm e),
                card_sdiff_pair_real hW (Ne.symm e), card_sdiff_pair_real hX (Ne.symm e)]
              simp [ind,U,V,W,X,ha,hb,m]
              ring
            rw [eq]
            exact pow_le_pow_left₀ (by positivity) (by
              nlinarith [mul_le_mul_of_nonneg_right (show (m-1)^2 ≤ m^2 by nlinarith)
                (sq_nonneg (m-1))]) q
        _ = _ := by simp [sum_add_distrib, ha, nsmul_eq_mul]
    refine (sum_le_sum hb).trans ?_
    rw [sum_const, nsmul_eq_mul, hr]
    exact le_of_eq (by ring)
  have fub (b : ℕ) (h : b ∈ I) : F u b = R := by
    have e : u ≠ b := fun e => hu (e.symm ▸ h)
    unfold F batch R
    rw [card_sdiff_pair_real hU e, card_sdiff_pair_real hV e,
      card_sdiff_pair_real hW e, card_sdiff_pair_real hX e]
    simp only [ind, U, V, W, X, mem_insert, m]
    simp [h, hu, huv, hux, huy]
    ring
  have fvb (b : ℕ) (h : b ∈ I) : F v b = R := by
    have e : v ≠ b := fun e => hv (e.symm ▸ h)
    unfold F batch R
    rw [card_sdiff_pair_real hU e, card_sdiff_pair_real hV e,
      card_sdiff_pair_real hW e, card_sdiff_pair_real hX e]
    simp only [ind, U, V, W, X, mem_insert, m]
    simp [h, hv, hvx, hvy, Ne.symm huv]
    ring
  have fax (a : ℕ) (h : a ∈ I) : F a x = R := by
    have e : a ≠ x := fun e => hx (e ▸ h)
    unfold F batch R
    rw [card_sdiff_pair_real hU e, card_sdiff_pair_real hV e,
      card_sdiff_pair_real hW e, card_sdiff_pair_real hX e]
    simp only [ind, U, V, W, X, mem_insert, m]
    simp [h, hx, hxy, Ne.symm hux, Ne.symm hvx]
    ring
  have fay (a : ℕ) (h : a ∈ I) : F a y = R := by
    have e : a ≠ y := fun e => hy (e ▸ h)
    unfold F batch R
    rw [card_sdiff_pair_real hU e, card_sdiff_pair_real hV e,
      card_sdiff_pair_real hW e, card_sdiff_pair_real hX e]
    simp only [ind, U, V, W, X, mem_insert, m]
    simp [h, hy, Ne.symm huy, Ne.symm hvy, Ne.symm hxy]
    ring
  have fux : F u x = P := by
    have e : u ≠ x := hux
    unfold F batch P
    rw [card_sdiff_pair_real hU e, card_sdiff_pair_real hV e,
      card_sdiff_pair_real hW e, card_sdiff_pair_real hX e]
    simp only [ind, U, V, W, X, mem_insert, m]
    simp [hu, hx, huv, hux, huy, hxy, Ne.symm hux, Ne.symm hvx]
    ring
  have fuy : F u y = P := by
    have e : u ≠ y := huy
    unfold F batch P
    rw [card_sdiff_pair_real hU e, card_sdiff_pair_real hV e,
      card_sdiff_pair_real hW e, card_sdiff_pair_real hX e]
    simp only [ind, U, V, W, X, mem_insert, m]
    simp [hu, hy, huv, hux, huy, Ne.symm huy, Ne.symm hvy, Ne.symm hxy]
    ring
  have fvx : F v x = P := by
    have e : v ≠ x := hvx
    unfold F batch P
    rw [card_sdiff_pair_real hU e, card_sdiff_pair_real hV e,
      card_sdiff_pair_real hW e, card_sdiff_pair_real hX e]
    simp only [ind, U, V, W, X, mem_insert, m]
    simp [hv, hx, hvx, hvy, hxy, Ne.symm huv, Ne.symm hux, Ne.symm hvx]
    ring
  have fvy : F v y = P := by
    have e : v ≠ y := hvy
    unfold F batch P
    rw [card_sdiff_pair_real hU e, card_sdiff_pair_real hV e,
      card_sdiff_pair_real hW e, card_sdiff_pair_real hX e]
    simp only [ind, U, V, W, X, mem_insert, m]
    simp [hv, hy, hvx, hvy, Ne.symm huv, Ne.symm huy, Ne.symm hvy, Ne.symm hxy]
    ring
  change (∑ a ∈ insert u (insert v I), ∑ b ∈ insert x (insert y I), F a b) < _
  simp only [sum_insert (show u ∉ insert v I by simp [huv,hu]), sum_insert hv,
    sum_insert (show x ∉ insert y I by simp [hxy,hx]), sum_insert hy, sum_add_distrib,
    fux,fuy,fvx,fvy]
  rw [sum_congr rfl fub, sum_congr rfl fvb, sum_congr rfl fax, sum_congr rfl fay,
    sum_const, nsmul_eq_mul, hr]
  have h := batch_estimate hm hq
  change _ + _ * R + 4 * P < _ at h
  rw [show (k:ℝ)=m+1 by unfold m; ring, add_sub_cancel_right]
  linarith only [hII,h]

private lemma periodic_fail {q : ℕ} (hk : 6 ≤ k)
    (hq : ((k:ℝ)-1)^2*log 2+1 ≤ q) (hn : 4*q ≤ n) :
    ¬ (completeBipartiteGraph (Fin 2) (Fin n)).ECCAt k := by
  let I := range (k-2)
  have hc : I.card+2 = k := by simp [I]; omega
  have ho (i j : ℕ) (h : i < j) :
      (insert (k+i) (insert (k+j) I)).card = k := by
    rw [card_insert_of_notMem (by simp [I]; omega), card_insert_of_notMem (by simp [I]; omega)]
    omega
  obtain ⟨T,hT,h⟩ := repeat_batch (ho 0 2 (by decide)) (ho 1 3 (by decide))
    (ho 0 3 (by decide)) (ho 1 2 (by decide)) q
  refine below_diag (by omega : 2 ≤ k) (ho 0 1 (by decide)) (ho 2 3 (by decide)) hT ?_ n hn
  simp only [h]
  refine batch_sum hk hc ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ q hq
  all_goals first | omega | (simp [I]; done) | (simp [I]; omega)

/-- The Kaul et al. four types evaluated just past the estimated transition.
The constant additive error estimate is from this project. -/
theorem not_eccAt_near (hk : 6 ≤ k) (hn : 4*log 2*((k:ℝ)-1)^2+7 ≤ n) :
    ¬ (completeBipartiteGraph (Fin 2) (Fin n)).ECCAt k := by
  refine periodic_fail (q := n/4) hk ?_ (by omega)
  have h : (n:ℝ) ≤ 4*((n/4:ℕ):ℝ)+3 := by
    exact_mod_cast (show n ≤ 4*(n/4)+3 by omega)
  linarith

/-- A simpler polynomial consequence of the estimate for the periodic witness. -/
theorem not_eccAt_four_sq (hk : 6 ≤ k) (hn : 4*(k-1)^2 ≤ n) :
    ¬ (completeBipartiteGraph (Fin 2) (Fin n)).ECCAt k := by
  refine not_eccAt_near hk ?_
  have h : (6:ℝ) ≤ k := by exact_mod_cast hk
  have he : 4*((k-1:ℕ):ℝ)^2 ≤ n := by exact_mod_cast hn
  rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at he
  nlinarith [mul_le_mul_of_nonneg_left (show log 2 ≤ 3/4 by linarith [log_two_lt_d9])
    (sq_nonneg ((k:ℝ)-1))]

end SimpleGraph.TwoDegenerate.K2nSqrt
