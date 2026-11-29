/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.Sq0Data1
import Outerplanar.Square

/-!
# Squares with D1 and DX sides (milestone M5, component C2)

**`sq0_closed`**: a square whose three path sides are D1 or DX gives D1, DX, S(3) or W
(`AutoCls WSq`) on its root edge. This is component C2 of the full outerplanar 3-ECC proof (agy,
2026-11-28 interactive session; `ai_research_notes/OUTERPLANAR_FULL_3ECC_2026-11-28.md`); the bare
squares that fail are exactly the W codes (`R10-ref-squares`).

The lists are enumerated in normal form (`exists_aligned` around the square), the sides are bounded
below by their scaled minima (`edge_tag`), the output by `cntX` (`out_ge`), and the finite check
`sliceB_all` (`Outerplanar/Full/Sq0Data0.lean`, `Sq0Data1.lean`) gives the verdict, which is turned
into the class by the index-form translations of `Outerplanar/Full/Index.lean`.

Formal statements new to this project; formalized by Claude.
-/

namespace Outerplanar.Full

open Finset

/-! ### The finite check, assembled -/

theorem slices_of {d0 d1 : Fin 3 → Bool} (h : (codes3.all fun d2 => sliceB d0 d1 d2) = true)
    (d2 : Fin 3 → Bool) : sliceB d0 d1 d2 = true :=
  List.all_eq_true.mp h d2 (mem_codes3 d2)

theorem sliceB_all (d0 d1 d2 : Fin 3 → Bool) : sliceB d0 d1 d2 = true := by
  have h0 := mem_codes3 d0
  have h1 := mem_codes3 d1
  simp only [codes3, List.mem_cons, List.not_mem_nil, or_false] at h0 h1
  rcases h0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [slices_of s00 d2, slices_of s01 d2, slices_of s02 d2, slices_of s03 d2,
    slices_of s04 d2, slices_of s05 d2, slices_of s06 d2, slices_of s07 d2,
    slices_of s10 d2, slices_of s11 d2, slices_of s12 d2, slices_of s13 d2,
    slices_of s14 d2, slices_of s15 d2, slices_of s16 d2, slices_of s17 d2,
    slices_of s20 d2, slices_of s21 d2, slices_of s22 d2, slices_of s23 d2,
    slices_of s24 d2, slices_of s25 d2, slices_of s26 d2, slices_of s27 d2,
    slices_of s30 d2, slices_of s31 d2, slices_of s32 d2, slices_of s33 d2,
    slices_of s34 d2, slices_of s35 d2, slices_of s36 d2, slices_of s37 d2,
    slices_of s40 d2, slices_of s41 d2, slices_of s42 d2, slices_of s43 d2,
    slices_of s44 d2, slices_of s45 d2, slices_of s46 d2, slices_of s47 d2,
    slices_of s50 d2, slices_of s51 d2, slices_of s52 d2, slices_of s53 d2,
    slices_of s54 d2, slices_of s55 d2, slices_of s56 d2, slices_of s57 d2,
    slices_of s60 d2, slices_of s61 d2, slices_of s62 d2, slices_of s63 d2,
    slices_of s64 d2, slices_of s65 d2, slices_of s66 d2, slices_of s67 d2,
    slices_of s70 d2, slices_of s71 d2, slices_of s72 d2, slices_of s73 d2,
    slices_of s74 d2, slices_of s75 d2, slices_of s76 d2, slices_of s77 d2]

/-! ### Aligned enumerations -/

/-- The code of two aligned enumerations. -/
def codeOf (ζ ζ' : Fin 3 → ℕ) : Fin 3 → Bool := fun a => decide (ζ a = ζ' a)

theorem eqPat_aligned {ζ ζ' : Fin 3 → ℕ} (hal : ∀ s a, ζ' s = ζ a → a = s) :
    eqPat ζ ζ' = diagP (codeOf ζ ζ') := by
  funext a s
  unfold eqPat diagP codeOf
  by_cases h : a = s
  · subst h; simp
  · have : ζ a ≠ ζ' s := fun e => h (hal s a e.symm)
    simp [h, this]

theorem rowHit_diagP (d : Fin 3 → Bool) (s : Fin 3) : rowHit (diagP d) s = d s := by
  fin_cases s <;> simp [rowHit, diagP]

theorem colHit_diagP (d : Fin 3 → Bool) (s : Fin 3) : colHit (diagP d) s = d s := by
  fin_cases s <;> simp [colHit, diagP]

theorem false_mem_tags (d : Fin 3 → Bool) : false ∈ tags d := by
  unfold tags; split_ifs <;> simp

theorem m12_false (d : Fin 3 → Bool) (s u : Fin 3) :
    m12 false d s u = if s = u ∧ d s = true then 0 else 12 := by
  unfold m12; split_ifs <;> simp_all

theorem m12_true_le (d : Fin 3 → Bool) {s u : Fin 3} (h : ¬ (s = u ∧ d s = true)) :
    (m12 true d s u : ℝ) ≤ 12 * dxIdx (diagP d) s u := by
  unfold m12 dxIdx
  simp only [rowHit_diagP, colHit_diagP]
  split_ifs <;> first | contradiction | norm_num

theorem diagP_false_of {d : Fin 3 → Bool} {s u : Fin 3} (h : ¬ (s = u ∧ d s = true)) :
    diagP d s u = false := by
  unfold diagP
  by_cases hsu : s = u
  · subst hsu
    cases hds : d s
    · simp
    · exact absurd ⟨rfl, hds⟩ h
  · simp [hsu]

/-- **A side in D1 or DX** has a tag and is bounded below by its scaled minimum. -/
theorem edge_tag {S T : Finset ℕ} {W : ℕ → ℕ → ℝ} {A : ℝ} (hS : S.card = 3) (hT : T.card = 3)
    {ζ ζ' : Fin 3 → ℕ} (hζ : Function.Injective ζ) (hζ' : Function.Injective ζ')
    (hζm : ∀ a, ζ a ∈ S) (hζm' : ∀ b, ζ' b ∈ T) (hal : ∀ s a, ζ' s = ζ a → a = s) (hA : 0 ≤ A)
    (hW0 : ∀ x y, 0 ≤ W x y) (h : Dominant S T W A ∨ DomX S T W A) :
    ∃ t ∈ tags (codeOf ζ ζ'), (t = false → Dominant S T W A) ∧
      ∀ s u, A * (m12 t (codeOf ζ ζ') s u : ℝ) / 12 ≤ W (ζ s) (ζ' u) := by
  have hp := eqPat_aligned hal
  set d := codeOf ζ ζ'
  rcases h with h | h
  · refine ⟨false, false_mem_tags d, fun _ => h, fun s u => ?_⟩
    rw [m12_false]
    split_ifs with h1
    · simpa using hW0 _ _
    · have hne : eqPat ζ ζ' s u = false := by rw [hp]; exact diagP_false_of h1
      have := Dominant.idx h hζm hζm' s u hne
      norm_num
      exact this
  · have hX := DomX.idx h hS hT hζ hζ' hζm hζm'
    rw [hp] at hX
    have h2 : nTrue d = 2 := by
      have := hX.1
      simp only [rowHit_diagP] at this
      rwa [card_filter_eq_nTrue] at this
    refine ⟨true, by simp [tags, h2], fun h => absurd h (by decide), fun s u => ?_⟩
    by_cases h1 : s = u ∧ d s = true
    · have : m12 true d s u = 0 := by unfold m12; rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
      rw [this]; simpa using hW0 _ _
    · have k1 := m12_true_le d h1
      have k2 := hX.2 s u (diagP_false_of h1)
      calc A * (m12 true d s u : ℝ) / 12 ≤ A * (12 * dxIdx (diagP d) s u) / 12 := by gcongr
        _ = A * dxIdx (diagP d) s u := by ring
        _ ≤ _ := k2

/-- **The output of a square against its scaled minima.** -/
theorem out_ge {Li : Fin 2 → Finset ℕ} (hLi : ∀ j, (Li j).card = 3) {α γ0 γ1 β : Fin 3 → ℕ}
    (hγ0 : Function.Injective γ0) (hγ1 : Function.Injective γ1) (hγ0m : ∀ s, γ0 s ∈ Li 0)
    (hγ1m : ∀ s, γ1 s ∈ Li 1) {E : Fin 3 → ℕ → ℕ → ℝ} {A : Fin 3 → ℝ} (hA : ∀ j, 0 ≤ A j)
    {M0 M1 M2 : Fin 3 → Fin 3 → ℕ}
    (h0 : ∀ s u, A 0 * (M0 s u : ℝ) / 12 ≤ E 0 (α s) (γ0 u))
    (h1 : ∀ s u, A 1 * (M1 s u : ℝ) / 12 ≤ E 1 (γ0 s) (γ1 u))
    (h2 : ∀ s u, A 2 * (M2 s u : ℝ) / 12 ≤ E 2 (γ1 s) (β u)) (a b : Fin 3) :
    (∏ j, A j) / 1728 * (cntX M0 M1 M2 a b : ℝ) ≤ faceSum Li (fun _ _ => 1) E (α a) (β b) := by
  rw [faceSum_two, sum_enum (hLi 0) hγ0 hγ0m]
  simp only [sum_enum (hLi 1) hγ1 hγ1m]
  rw [cntX_eq]
  push_cast
  rw [mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun u _ => ?_
  have n0 : 0 ≤ A 0 * (M0 a s : ℝ) / 12 := by have := hA 0; positivity
  have n1 : 0 ≤ A 1 * (M1 s u : ℝ) / 12 := by have := hA 1; positivity
  have n2 : 0 ≤ A 2 * (M2 u b : ℝ) / 12 := by have := hA 2; positivity
  calc (∏ j, A j) / 1728 * ((M0 a s : ℝ) * M1 s u * M2 u b)
      = (A 0 * (M0 a s : ℝ) / 12) * (A 1 * (M1 s u : ℝ) / 12) * (A 2 * (M2 u b : ℝ) / 12) := by
        rw [Fin.prod_univ_three]; ring
    _ ≤ E 0 (α a) (γ0 s) * E 1 (γ0 s) (γ1 u) * E 2 (γ1 u) (β b) :=
        mul_le_mul (mul_le_mul (h0 a s) (h1 s u) n1 (n0.trans (h0 a s))) (h2 u b) n2
          (mul_nonneg (n0.trans (h0 a s)) (n1.trans (h1 s u)))

theorem dx12_eq (E : BMat) (a b : Fin 3) : (dx12 E a b : ℝ) = 12 * dxIdx E a b := by
  unfold dx12 dxIdx
  split_ifs <;> norm_num

theorem pinj_bool {p q r : Bool} (h1 : p = true → q = true → False)
    (h2 : p = true → r = true → False) : (!(p && q) && !(p && r)) = true := by
  cases p <;> cases q <;> cases r <;> simp_all

theorem imp_bool {p q r t : Bool} {s : Prop} [Decidable s]
    (h : p = true → q = true → r = true → s ∧ t = true) :
    (!(p && q && r) || (decide s && t)) = true := by
  cases p <;> cases q <;> cases r <;> simp_all

theorem imp3_bool {p q r w : Bool} (h : p = true → q = true → r = true → w = true) :
    (!(p && q && r) || w) = true := by
  cases p <;> cases q <;> cases r <;> simp_all

theorem vS3_spec {E : BMat} {C : Fin 3 → Fin 3 → ℕ} (h : vS3 E C = true) (j : Fin 6)
    (hj : compatB (perms6 j) E = true) : 3 * 5184 ^ 6 ≤ prod6 C (perms6 j) := by
  unfold vS3 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  rcases j with ⟨_ | _ | _ | _ | _ | _ | n, hn⟩
  · have hj' : compatB (perms6 0) E = true := hj
    rw [hj'] at h0; simpa using h0
  · have hj' : compatB (perms6 1) E = true := hj
    rw [hj'] at h1; simpa using h1
  · have hj' : compatB (perms6 2) E = true := hj
    rw [hj'] at h2; simpa using h2
  · have hj' : compatB (perms6 3) E = true := hj
    rw [hj'] at h3; simpa using h3
  · have hj' : compatB (perms6 4) E = true := hj
    rw [hj'] at h4; simpa using h4
  · have hj' : compatB (perms6 5) E = true := hj
    rw [hj'] at h5; simpa using h5
  · omega

/-! ### The theorem -/

/-- **Component C2: a square with D1 and DX sides gives D1, DX, S(3) or W.** -/
theorem sq0_closed (Lu Lv : Finset ℕ) (Li : Fin 2 → Finset ℕ) (hLu : Lu.card = 3)
    (hLv : Lv.card = 3) (hLi : ∀ j, (Li j).card = 3) (E : Fin 3 → ℕ → ℕ → ℝ)
    (hE0 : ∀ j c d, 0 ≤ E j c d) (A : Fin 3 → ℝ) (hA : ∀ j, 0 < A j)
    (hE : ∀ j, Dominant (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j) ∨
      DomX (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j)) :
    AutoCls WSq Lu Lv (faceSum Li (fun _ _ => 1) E) (faceConst3 2 * ∏ j, A j) := by
  obtain ⟨l0, l1, l2, l3, l4, l5⟩ := pathList_two Lu Lv Li
  have e0 := hE 0; rw [l0, l1] at e0
  have e1 := hE 1; rw [l2, l3] at e1
  have e2 := hE 2; rw [l4, l5] at e2
  -- enumerations in normal form
  obtain ⟨α, hα, hαm⟩ := exists_enum hLu
  obtain ⟨γ0, hγ0, hγ0m, hγ0a⟩ := exists_aligned (hLi 0) hα
  obtain ⟨γ1, hγ1, hγ1m, hγ1a⟩ := exists_aligned (hLi 1) hγ0
  obtain ⟨β, hβ, hβm, hβa⟩ := exists_aligned hLv hγ1
  set d0 := codeOf α γ0 with hd0
  set d1 := codeOf γ0 γ1 with hd1
  set d2 := codeOf γ1 β with hd2
  set Ep := eqPat α β with hEp
  obtain ⟨t0, ht0, hD0, hb0⟩ := edge_tag hLu (hLi 0) hα hγ0 hαm hγ0m hγ0a (hA 0).le (hE0 0) e0
  obtain ⟨t1, ht1, hD1, hb1⟩ := edge_tag (hLi 0) (hLi 1) hγ0 hγ1 hγ0m hγ1m hγ1a (hA 1).le
    (hE0 1) e1
  obtain ⟨t2, ht2, hD2, hb2⟩ := edge_tag (hLi 1) hLv hγ1 hβ hγ1m hβm hβa (hA 2).le (hE0 2) e2
  -- the root pattern is admissible
  have hne1 : ∀ b : Fin 3, b ≠ b + 1 := by decide
  have tE : ∀ a b, Ep a b = true ↔ α a = β b := fun a b => by simp [hEp, eqPat]
  have t0' : ∀ a, d0 a = true ↔ α a = γ0 a := fun a => by simp [hd0, codeOf]
  have t1' : ∀ a, d1 a = true ↔ γ0 a = γ1 a := fun a => by simp [hd1, codeOf]
  have t2' : ∀ a, d2 a = true ↔ γ1 a = β a := fun a => by simp [hd2, codeOf]
  have hcons : consB d0 d1 d2 Ep = true := by
    unfold consB
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨all9_intro fun a b => pinj_bool (fun h1 h2 => hne1 b ?_) (fun h1 h3 => hne1 a ?_),
      all9_intro fun a b => imp_bool fun h1 h2 h3 => ?_⟩, all9_intro fun a b => imp_bool
      fun h1 h2 h3 => ?_⟩, all9_intro fun a b => imp_bool fun h1 h2 h3 => ?_⟩,
      imp3_bool fun h1 h2 h3 => ?_⟩, imp3_bool fun h1 h2 h3 => ?_⟩, imp3_bool fun h1 h2 h3 => ?_⟩
    · rw [tE] at h1 h2; exact hβ (h1.symm.trans h2)
    · rw [tE] at h1 h3; exact hα (h1.trans h3.symm)
    · rw [tE] at h1; rw [t2'] at h2; rw [t1'] at h3
      have hab : a = b := hγ0a b a (h3.trans (h2.trans h1.symm))
      subst hab
      exact ⟨rfl, (t0' a).mpr (h3.trans (h2.trans h1.symm)).symm⟩
    · rw [tE] at h1; rw [t0'] at h2; rw [t1'] at h3
      have hab : a = b := hβa b a (h1.symm.trans (h2.trans h3))
      subst hab
      exact ⟨rfl, (t2' a).mpr ((h2.trans h3).symm.trans h1)⟩
    · rw [tE] at h1; rw [t0'] at h2; rw [t2'] at h3
      have hab : a = b := hγ1a b a (h3.trans (h1.symm.trans h2))
      subst hab
      exact ⟨rfl, (t1' a).mpr (h2.symm.trans (h1.trans h3.symm))⟩
    all_goals
      rw [t0'] at h1; rw [t1'] at h2; rw [t2'] at h3
      exact (tE _ _).mpr ((h1.trans h2).trans h3)
  -- the verdict
  have hs := allBMat_spec (sliceB_all d0 d1 d2) Ep
  rw [hcons] at hs
  simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at hs
  have hv := hs t0 ht0 t1 ht1 t2 ht2
  set C := cntX (m12 t0 d0) (m12 t1 d1) (m12 t2 d2) with hC
  have hlow : ∀ a b, (∏ j, A j) / 1728 * (C a b : ℝ) ≤ faceSum Li (fun _ _ => 1) E (α a) (β b) :=
    out_ge hLi hγ0 hγ1 hγ0m hγ1m (fun j => (hA j).le) hb0 hb1 hb2
  have h3 : faceConst3 2 = 3 := by norm_num [faceConst3]
  rw [h3]
  have hP : 0 < ∏ j, A j := prod_pos fun j _ => hA j
  unfold verdictC at hv
  simp only [Bool.or_eq_true] at hv
  rcases hv with ((hd | hx) | hh) | hw
  · -- D1
    left
    refine dominant_of_idx hLu hLv hα hβ hαm hβm fun a b hab => ?_
    have := all9_spec hd a b
    have hab' : Ep a b = false := hab
    rw [hab', Bool.false_or, Nat.ble_eq] at this
    have h5 : (5184 : ℝ) ≤ C a b := by exact_mod_cast this
    calc 3 * ∏ j, A j = (∏ j, A j) / 1728 * 5184 := by ring
      _ ≤ (∏ j, A j) / 1728 * C a b := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ ≤ _ := hlow a b
  · -- DX
    right; left
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    obtain ⟨hn, hc⟩ := hx
    refine domX_of_idx hLu hLv hα hβ hαm hβm ⟨by rw [card_filter_eq_nTrue]; exact hn,
      fun a b hab => ?_⟩
    have := all9_spec hc a b
    have hab' : Ep a b = false := hab
    rw [hab', Bool.false_or, Nat.ble_eq] at this
    have h5 : (5184 : ℝ) * dx12 Ep a b ≤ 12 * C a b := by exact_mod_cast this
    rw [dx12_eq] at h5
    calc 3 * (∏ j, A j) * dxIdx Ep a b = (∏ j, A j) / 1728 * (5184 * (12 * dxIdx Ep a b)) / 12 := by
          ring
      _ ≤ (∏ j, A j) / 1728 * (12 * C a b) / 12 := by
          gcongr
      _ = (∏ j, A j) / 1728 * C a b := by ring
      _ ≤ _ := hlow a b
  · -- S(3)
    right; right; right
    refine hexB_of_idx hLu hLv hα hβ hαm hβm fun σ hσ => ?_
    obtain ⟨j, rfl⟩ := exists_perms6 σ hσ.1
    have hcB : compatB (perms6 j) Ep = true :=
      all9_intro fun c d => by
        cases hcd : Ep c d
        · rfl
        · simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq]
          exact hσ.2 c d hcd
    have hpr : 3 * 5184 ^ 6 ≤ prod6 C (perms6 j) := vS3_spec hh j hcB
    rw [prod6_eq] at hpr
    have hpr' : (3 * 5184 ^ 6 : ℝ) ≤ ∏ k, (C (gp (perms6 j) k).1 (gp (perms6 j) k).2 : ℝ) := by
      exact_mod_cast hpr
    have hk : ∀ k, (∏ j, A j) / 1728 * (C (gp (perms6 j) k).1 (gp (perms6 j) k).2 : ℝ)
        ≤ (fun a b => faceSum Li (fun _ _ => 1) E (α a) (β b)) (gp (perms6 j) k).1
          (gp (perms6 j) k).2 := fun k => hlow _ _
    calc 3 * (3 * ∏ j, A j) ^ 6 = ((∏ j, A j) / 1728) ^ 6 * (3 * 5184 ^ 6) := by ring
      _ ≤ ((∏ j, A j) / 1728) ^ 6 * ∏ k, (C (gp (perms6 j) k).1 (gp (perms6 j) k).2 : ℝ) :=
          mul_le_mul_of_nonneg_left hpr' (by positivity)
      _ = ∏ k, (∏ j, A j) / 1728 * (C (gp (perms6 j) k).1 (gp (perms6 j) k).2 : ℝ) := by
          rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
      _ ≤ _ := prod_le_prod₀ (fun k _ => by positivity) fun k _ => hk k
  · -- W
    right; right; left
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw
    obtain ⟨⟨⟨ht0f, ht1f⟩, ht2f⟩, hin⟩ := hw
    unfold inWB at hin
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hin
    obtain ⟨c, hc, ⟨⟨hc0, hc1⟩, hc2⟩, hcE⟩ := hin
    have hDom0 := hD0 ht0f
    have hDom1 := hD1 ht1f
    have hDom2 := hD2 ht2f
    refine ⟨c, Li 0, Li 1, α, γ0, γ1, β, E 1, A 1, hc, hLu, hLv, hα, hβ, hαm, hβm, hcE.symm, hγ0,
      hγ1, hγ0m, hγ1m, by rw [hc1]; exact eqPat_aligned hγ1a, hA 1, hE0 1, Or.inl hDom1,
      fun a b _ => ?_⟩
    -- the outer sides at their D1 minimum
    have k0 : ∀ s, A 0 * (nbd c.d0 a s : ℝ) ≤ E 0 (α a) (γ0 s) := fun s => by
      rw [hc0]
      have hb := hb0 a s
      rw [ht0f, m12_false] at hb
      unfold nbd
      by_cases h : a = s ∧ d0 a = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; simpa using hE0 0 (α a) (γ0 s)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h)] at hb ⊢; norm_num at hb ⊢; linarith
    have k2 : ∀ u, A 2 * (nbd c.d2 u b : ℝ) ≤ E 2 (γ1 u) (β b) := fun u => by
      rw [hc2]
      have hb := hb2 u b
      rw [ht2f, m12_false] at hb
      unfold nbd
      by_cases h : u = b ∧ d2 u = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; simpa using hE0 2 (γ1 u) (β b)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h)] at hb ⊢; norm_num at hb ⊢; linarith
    rw [faceSum_two, sum_enum (hLi 0) hγ0 hγ0m]
    simp only [sum_enum (hLi 1) hγ1 hγ1m]
    unfold wsum
    rw [mul_sum]
    refine sum_le_sum fun s _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun u _ => ?_
    have n0 : (0 : ℝ) ≤ A 0 * nbd c.d0 a s := by have := (hA 0).le; positivity
    have n2 : (0 : ℝ) ≤ A 2 * nbd c.d2 u b := by have := (hA 2).le; positivity
    have hA1 := (hA 1).ne'
    calc 3 * (∏ j, A j) / (3 * A 1) * ((nbd c.d0 a s : ℝ) * E 1 (γ0 s) (γ1 u) * nbd c.d2 u b)
        = (A 0 * nbd c.d0 a s) * E 1 (γ0 s) (γ1 u) * (A 2 * nbd c.d2 u b) := by
          rw [Fin.prod_univ_three]; field_simp
      _ ≤ E 0 (α a) (γ0 s) * E 1 (γ0 s) (γ1 u) * E 2 (γ1 u) (β b) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (k0 s) (hE0 _ _ _)) (k2 u) n2
            (mul_nonneg (n0.trans (k0 s)) (hE0 _ _ _))

end Outerplanar.Full
