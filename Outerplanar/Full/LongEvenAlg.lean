/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.LongClosed
import Outerplanar.Full.LongEvenDefs

/-!
# Even long faces with D1 and DX sides: the lemmas (milestone M9)

The lemmas of component C8.2 of the automaton proof for even faces with `m ≥ 4` interior vertices
whose sides are all D1 or DX, following the long-face blueprint
(`ai_research_notes/OUTERPLANAR_LONG_FACES_LEAN_BLUEPRINT_2026-11-28.md`, L9.1–L9.8, round R14;
refereed correct in round R15).

* **A DX side** (L9.1–L9.4): in aligned enumerations a DX side dominates `mDX c = K + xDX c`
  (`DomX.aligned_min`); with `path_w` the face dominates `K^p (K + xDX c) K^q`, whose diagonal gains
  at least `1` over `K^{m+1}` (`diag_dx_ge`, the `diag(K^p X K^q) ≥ 1` of round R11), so the face is
  D1 (`evenDX_dom`).
* **All sides D1** (L9.5–L9.8): the `amat` algebra (`amat_append`, `amat_zeros`, `amat_four`),
  the structure of a deficient aligned diagonal cell (`defic_split`, from `amat_single`), and the
  soundness of the finite check (`verdict82_sound`).

The automaton proof is agy's (2026-11-28 interactive session); the `K`-power form and the DX
diagonal bound are the R11-gaps worker's; the structure lemma and the linear tests are new in the
R14 blueprint. Formalized by Claude.
-/

namespace Outerplanar.Full

open Finset

/-! ### Powers of `K` (L9.2) -/

theorem kpow_add_two (r : ℕ) (a b : Fin 3) : kpow (r + 2) a b = kpow r a b + 2 ^ r := by
  simp only [kpow, pow_succ]; ring

theorem kpow_ge_one {r : ℕ} (hr : 2 ≤ r) (a b : Fin 3) : 1 ≤ kpow r a b := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
  rw [kpow_add_two]
  have := kpow_nonneg r' a b
  have : (1 : ℝ) ≤ 2 ^ r' := one_le_pow₀ (by norm_num)
  linarith

theorem kpow_ge_two {r : ℕ} (hr : 3 ≤ r) (a b : Fin 3) : 2 ≤ kpow r a b := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
  rw [kpow_add_two]
  have := kpow_nonneg r' a b
  have : (2 : ℝ) ≤ 2 ^ r' := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r' := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

theorem kpow_ge_four {r : ℕ} (hr : 4 ≤ r) (a b : Fin 3) : 4 ≤ kpow r a b := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
  rw [kpow_add_two]
  have := kpow_ge_one (r := r') (by omega) a b
  have : (4 : ℝ) ≤ 2 ^ r' := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ r' := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

theorem kpow_mul : ∀ (p q : ℕ) (a b : Fin 3), ∑ s, kpow p a s * kpow q s b = kpow (p + q) a b
  | 0, q, a, b => by
    simp only [kpow_zero, zero_add, Fin.sum_univ_three]
    fin_cases a <;> simp
  | p + 1, q, a, b => by
    rw [show p + 1 + q = (p + q) + 1 by ring, kpow_succ]
    simp only [kpow_succ, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [← kpow_mul p q s b, Finset.mul_sum]
    exact sum_congr rfl fun x _ => by ring

theorem kpow_cnt : ∀ (n : ℕ) (a b : Fin 3), kpow n a b = (cnt n a b : ℝ)
  | 0, a, b => by
    rw [kpow_zero, cnt_zero]; split_ifs <;> simp
  | n + 1, a, b => by
    rw [kpow_succ, cnt_succ, Nat.cast_add, ← kpow_cnt n, ← kpow_cnt n, Fin.sum_univ_three]
    fin_cases a <;> simp [add_comm]

theorem kpow_val (p : ℕ) (a b : Fin 3) :
    kpow p a b = if a = b then kpow p 0 0 else kpow p 0 1 := by
  unfold kpow; split_ifs <;> simp_all

/-! ### The DX side (L9.1, L9.3, L9.4) -/

/-- The aligned minimum of a DX side whose changed index is `c`. -/
noncomputable def mDX (c : Fin 3) (a b : Fin 3) : ℝ :=
  if a = b then (if a = c then 2 / 3 else 0) else if a ≠ c ∧ b ≠ c then 5 / 4 else 1

/-- The excess of `mDX c` over `K`. -/
noncomputable def xDX (c : Fin 3) (x y : Fin 3) : ℝ :=
  if x = y then (if x = c then 2 / 3 else 0) else if x ≠ c ∧ y ≠ c then 1 / 4 else 0

theorem mDX_nonneg (c : Fin 3) (a b : Fin 3) : 0 ≤ mDX c a b := by
  unfold mDX; split_ifs <;> norm_num

theorem xDX_nonneg (c : Fin 3) (a b : Fin 3) : 0 ≤ xDX c a b := by
  unfold xDX; split_ifs <;> norm_num

theorem mDX_eq (c x y : Fin 3) : mDX c x y = (if x = y then 0 else 1) + xDX c x y := by
  unfold mDX xDX; split_ifs <;> norm_num

theorem nTrue_two : ∀ d : Fin 3 → Bool, nTrue d = 2 → ∃ c, d c = false ∧ ∀ a, a ≠ c → d a = true := by
  decide

/-- **L9.1.** A DX side in aligned enumerations dominates `mDX c`, `c` its changed index. -/
theorem DomX.aligned_min {S T : Finset ℕ} {W : ℕ → ℕ → ℝ} {A : ℝ} (hS : S.card = 3)
    (hT : T.card = 3) (h : DomX S T W A) (hA : 0 ≤ A) (hW0 : ∀ c d, 0 ≤ W c d)
    {ζ ζ' : Fin 3 → ℕ} (hζ : Function.Injective ζ) (hζ' : Function.Injective ζ')
    (hζm : ∀ a, ζ a ∈ S) (hζm' : ∀ b, ζ' b ∈ T) (hal : ∀ b a, ζ' b = ζ a → a = b) :
    ∃ c : Fin 3, ∀ a b, A * mDX c a b ≤ W (ζ a) (ζ' b) := by
  have hcard := card_rowHit hS hT hζ hζ' hζm hζm'
  rw [h.1, card_filter_eq_nTrue] at hcard
  obtain ⟨c, hc, hkeep⟩ := nTrue_two _ hcard
  have hT' : ∀ a, rowHit (eqPat ζ ζ') a = true ↔ ζ a ∈ T := rowHit_iff hT hζ' hζm'
  have hkept : ∀ a, a ≠ c → ζ a = ζ' a := fun a ha => by
    obtain ⟨b, hb⟩ := exists_idx hT hζ' hζm' ((hT' a).mp (hkeep a ha))
    have := hal b a hb
    subst this; exact hb.symm
  have hcT : ζ c ∉ T := fun hm => by
    rw [← hT' c, hc] at hm; exact Bool.false_ne_true hm
  have hne : ∀ a b, a ≠ b → ζ a ≠ ζ' b := fun a b hab e => hab (hal b a e.symm)
  refine ⟨c, fun a b => ?_⟩
  unfold mDX
  by_cases hab : a = b
  · subst hab
    by_cases hac : a = c
    · subst hac
      rw [ite_eq_left rfl, ite_eq_left rfl]
      have hne' : ζ a ≠ ζ' a := fun e => hcT (e ▸ hζm' a)
      exact le_trans (mul_le_mul_of_nonneg_left dxMin_ge hA) (h.2 _ (hζm a) _ (hζm' a) hne')
    · rw [ite_eq_left rfl, ite_eq_right hac, mul_zero]; exact hW0 _ _
  · rw [ite_eq_right hab]
    refine le_trans ?_ (h.2 _ (hζm a) _ (hζm' b) (hne a b hab))
    refine mul_le_mul_of_nonneg_left ?_ hA
    unfold dxMin
    by_cases hb : a ≠ c ∧ b ≠ c
    · have h1 : ζ a ∈ T := by rw [hkept a hb.1]; exact hζm' a
      have h2 : ζ' b ∈ S := by rw [← hkept b hb.2]; exact hζm b
      rw [ite_eq_left hb, ite_eq_left ⟨h1, h2⟩]
    · rw [ite_eq_right hb]
      have h7 : ¬ (ζ a ∉ T ∧ ζ' b ∉ S) := by
        rintro ⟨h1, h2⟩
        by_cases hac : a = c
        · have hbc : b ≠ c := fun e => hab (hac.trans e.symm)
          exact h2 (by rw [← hkept b hbc]; exact hζm b)
        · exact h1 (by rw [hkept a hac]; exact hζm' a)
      split_ifs <;> norm_num

theorem dx_sum_eq (p q : ℕ) (c i : Fin 3) :
    ∑ x, ∑ y, kpow p i x * xDX c x y * kpow q y i =
      if i = c then 2 / 3 * (kpow p 0 0 * kpow q 0 0) + 1 / 2 * (kpow p 0 1 * kpow q 0 1)
      else 2 / 3 * (kpow p 0 1 * kpow q 0 1) +
        1 / 4 * (kpow p 0 0 * kpow q 0 1 + kpow p 0 1 * kpow q 0 0) := by
  simp only [Fin.sum_univ_three]
  rw [kpow_val p i 0, kpow_val p i 1, kpow_val p i 2, kpow_val q 0 i, kpow_val q 1 i,
    kpow_val q 2 i]
  fin_cases c <;> fin_cases i <;> simp [xDX] <;> ring

/-- **L9.3** (the `diag(K^p X K^q) ≥ 1` of R11-gaps, Gap 1(a)): the excess of a DX side adds at
least `1` on the diagonal once `p + q ≥ 4`. -/
theorem diag_dx_ge (p q : ℕ) (hpq : 4 ≤ p + q) (c i : Fin 3) :
    1 ≤ ∑ x, ∑ y, kpow p i x * xDX c x y * kpow q y i := by
  rw [dx_sum_eq]
  have z00 : kpow 0 0 0 = 1 := by simp [kpow]
  have z01 : kpow 0 0 1 = 0 := by simp [kpow]
  have o00 : kpow 1 0 0 = 0 := by norm_num [kpow]
  have o01 : kpow 1 0 1 = 1 := by norm_num [kpow]
  rcases (by omega : p = 0 ∨ p = 1 ∨ 2 ≤ p) with hp | hp | hp <;>
    rcases (by omega : q = 0 ∨ q = 1 ∨ 2 ≤ q) with hq | hq | hq
  · omega
  · omega
  · subst hp
    have h1 := kpow_ge_four (r := q) (by omega) 0 0
    have h2 := kpow_ge_four (r := q) (by omega) 0 1
    rw [z00, z01]; split_ifs <;> nlinarith
  · omega
  · omega
  · subst hp
    have h1 := kpow_ge_two (r := q) (by omega) 0 0
    have h2 := kpow_ge_two (r := q) (by omega) 0 1
    rw [o00, o01]; split_ifs <;> nlinarith
  · subst hq
    have h1 := kpow_ge_four (r := p) (by omega) 0 0
    have h2 := kpow_ge_four (r := p) (by omega) 0 1
    rw [z00, z01]; split_ifs <;> nlinarith
  · subst hq
    have h1 := kpow_ge_two (r := p) (by omega) 0 0
    have h2 := kpow_ge_two (r := p) (by omega) 0 1
    rw [o00, o01]; split_ifs <;> nlinarith
  · have h1 := kpow_ge_one hp 0 0
    have h2 := kpow_ge_one hp 0 1
    have h3 := kpow_ge_one hq 0 0
    have h4 := kpow_ge_one hq 0 1
    have e1 := one_le_mul_of_one_le_of_one_le h1 h3
    have e2 := one_le_mul_of_one_le_of_one_le h2 h4
    have e3 := one_le_mul_of_one_le_of_one_le h1 h4
    have e4 := one_le_mul_of_one_le_of_one_le h2 h3
    split_ifs <;> linarith

theorem wpath_mDX (p q : ℕ) (c a b : Fin 3) :
    wpath p q (mDX c) a b =
      kpow (p + q + 1) a b + ∑ x, ∑ y, kpow p a x * xDX c x y * kpow q y b := by
  unfold wpath
  have e : ∀ x y, kpow p a x * mDX c x y * kpow q y b =
      kpow p a x * (if x = y then 0 else 1) * kpow q y b + kpow p a x * xDX c x y * kpow q y b :=
    fun x y => by rw [mDX_eq]; ring
  simp_rw [e, sum_add_distrib]
  congr 1
  rw [show p + q + 1 = p + (q + 1) by ring, ← kpow_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [kpow_succ, mul_sum]
  exact sum_congr rfl fun y _ => by ring

/-- The DX path bound: every entry of `K^p · mDX c · K^q` is at least `d_{p+q+1}` (odd). -/
theorem wpath_mDX_ge (p q : ℕ) (hpq : 4 ≤ p + q) (hodd : Odd (p + q + 1)) (c a b : Fin 3) :
    (dN (p + q + 1) : ℝ) ≤ wpath p q (mDX c) a b := by
  rw [wpath_mDX, kpow_cnt]
  have hpar := (sN_dN_parity (p + q + 1)).2 hodd
  unfold cnt
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl]
    have := diag_dx_ge p q hpq c a
    have e : (dN (p + q + 1) : ℝ) = sN (p + q + 1) + 1 := by exact_mod_cast hpar
    rw [e]; linarith
  · rw [ite_eq_right hab]
    have : 0 ≤ ∑ x, ∑ y, kpow p a x * xDX c x y * kpow q y b :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        mul_nonneg (mul_nonneg (kpow_nonneg _ _ _) (xDX_nonneg _ _ _)) (kpow_nonneg _ _ _)
    linarith

/-- **L9.4 (C8.2(a)): an even face with a DX side and all sides D1 or DX is D1.** -/
theorem evenDX_dom {m : ℕ} (hm : Even m) (hm4 : 4 ≤ m) (Lu Lv : Finset ℕ) (Li : Fin m → Finset ℕ)
    (hLu : Lu.card = 3) (hLv : Lv.card = 3) (hLi : ∀ j, (Li j).card = 3)
    (E : Fin (m + 1) → ℕ → ℕ → ℝ) (hE0 : ∀ j c d, 0 ≤ E j c d) (A : Fin (m + 1) → ℝ)
    (hA : ∀ j, 0 < A j)
    (hE : ∀ j, Dominant (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j) ∨
      DomX (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j))
    (k : Fin (m + 1))
    (hk : DomX (pathList Lu Lv Li k.castSucc) (pathList Lu Lv Li k.succ) (E k) (A k)) :
    Dominant Lu Lv (faceSum Li (fun _ _ => 1) E) (faceConst3 m * ∏ j, A j) := by
  have hc := pathList_card3 hLu hLv hLi
  obtain ⟨ζ, hζ, hζm⟩ := exists_enum (hc k.castSucc)
  obtain ⟨ζ', hζ', hζm', hal⟩ := exists_aligned (hc k.succ) hζ
  obtain ⟨c, hcell⟩ := DomX.aligned_min (hc _) (hc _) hk (hA k).le (hE0 k) hζ hζ' hζm hζm' hal
  obtain ⟨α, β, hα, hβ, hαm, hβm, hb⟩ := path_w m Lu Lv Li hLu hLv hLi E hE0 A
    (fun j => (hA j).le) k (mDX c) (mDX_nonneg c) ζ ζ' hζ hζ' hζm hζm' hcell
    fun j _ => kDom_of_unloaded (hc _) (hc _) (hA j).le (hE j)
  refine dominant_of_idx hLu hLv hα hβ hαm hβm fun a b _ => le_trans ?_ (hb a b)
  have hkm : k.val + (m - k.val) = m := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp k.isLt)
  have hodd : Odd (k.val + (m - k.val) + 1) := by rw [hkm]; exact hm.add_one
  have h := wpath_mDX_ge k.val (m - k.val) (by omega) hodd c a b
  rw [hkm] at h
  rw [faceConst3_eq_dN, mul_comm]
  exact mul_le_mul_of_nonneg_left h (prod_nonneg fun j _ => (hA j).le)

/-! ### The `amat` algebra (L9.5) -/

theorem amat_append : ∀ (p q : List (Fin 3 → Bool)) (i l : Fin 3),
    amat (p ++ q) i l = ∑ s, amat p i s * amat q s l
  | [], q, i, l => by
    simp only [List.nil_append, amat, Fin.sum_univ_three]
    fin_cases i <;> simp
  | δ :: p, q, i, l => by
    simp only [List.cons_append, amat]
    rw [amat_append p q (i + 1) l, amat_append p q (i + 2) l, amat_append p q i l]
    simp only [Fin.sum_univ_three]
    split_ifs <;> ring

theorem amat_zeros : ∀ (k : ℕ) (i l : Fin 3),
    amat (List.replicate k (fun _ => false)) i l = cnt k i l
  | 0, i, l => by simp [amat, cnt_zero]
  | k + 1, i, l => by
    rw [List.replicate_succ]
    simp only [amat]
    rw [amat_zeros k, amat_zeros k, cnt_succ]
    simp

theorem dN_add_four (k : ℕ) (hk : Odd k) : dN (k + 4) + 5 = 16 * dN k := by
  have h := (sN_dN_parity k).2 hk
  have h4 : dN (k + 4) = dN (k + 3) + 2 * dN (k + 2) := dN_add_two (k + 2)
  have h3 : dN (k + 3) = dN (k + 2) + 2 * dN (k + 1) := dN_add_two (k + 1)
  have h2 : dN (k + 2) = dN (k + 1) + 2 * dN k := dN_add_two k
  have h1 := dN_succ k
  omega

/-- **L9.7**: with only the four outer masks nonzero, `amat = A t − B`. -/
theorem amat_four (a b c d : Fin 3 → Bool) (k : ℕ) (hk : Odd k) (i l : Fin 3) :
    amat (a :: b :: (List.replicate k (fun _ => false) ++ [c, d])) i l
      + capB (amat2 a b) (amat2 c d) i l = capA (amat2 a b) (amat2 c d) i l * dN k := by
  have e : a :: b :: (List.replicate k (fun _ => false) ++ [c, d])
      = [a, b] ++ (List.replicate k (fun _ => false) ++ [c, d]) := rfl
  have h1 : ∀ s, amat (List.replicate k (fun _ => false) ++ [c, d]) s l
      = ∑ u, cnt k s u * amat2 c d u l := fun s => by
    rw [amat_append]; simp only [amat_zeros, amat2]
  rw [e, amat_append]
  simp only [h1]
  have hpar := (sN_dN_parity k).2 hk
  unfold capA capB cnt
  rw [hpar]
  simp only [Fin.sum_univ_three, amat2]
  simp
  ring

/-! ### The structure of a deficient cell (L9.6) -/

/-- **L9.6, split form.** If the aligned diagonal cell `(x, x)` is deficient, a change at index
`l` sits at the second or second-to-last step when `l = x`, at the first or last step otherwise. -/
theorem defic_split (pre post : List (Fin 3 → Bool)) (δ : Fin 3 → Bool) (x l : Fin 3)
    (hodd : Odd (pre.length + 1 + post.length))
    (hlt : amat (pre ++ δ :: post) x x < dN (pre.length + 1 + post.length)) (hl : δ l = true) :
    (l = x → pre.length = 1 ∨ post.length = 1) ∧ (l ≠ x → pre.length = 0 ∨ post.length = 0) := by
  have hs := amat_single pre δ post l hl x x
  have hpar := (sN_dN_parity _).2 hodd
  have hxx : cnt (pre.length + 1 + post.length) x x = sN (pre.length + 1 + post.length) := by
    simp [cnt]
  rw [hxx] at hs
  have hzero : cnt pre.length x l * cnt post.length l x = 0 := by omega
  refine ⟨fun hlx => ?_, fun hlx => ?_⟩
  · subst hlx
    simp only [cnt, ite_true] at hzero
    rcases Nat.mul_eq_zero.mp hzero with h | h
    · by_contra hc; push Not at hc; exact absurd h (sN_pos_of_ne_one _ hc.1).ne'
    · by_contra hc; push Not at hc; exact absurd h (sN_pos_of_ne_one _ hc.2).ne'
  · have e1 : cnt pre.length x l = dN pre.length := by simp [cnt, Ne.symm hlx]
    have e2 : cnt post.length l x = dN post.length := by simp [cnt, hlx]
    rw [e1, e2] at hzero
    rcases Nat.mul_eq_zero.mp hzero with h | h
    · left
      by_contra hc
      obtain ⟨k, hk⟩ : ∃ k, pre.length = k + 1 := ⟨pre.length - 1, by omega⟩
      rw [hk] at h; exact absurd h (dN_pos k).ne'
    · right
      by_contra hc
      obtain ⟨k, hk⟩ : ∃ k, post.length = k + 1 := ⟨post.length - 1, by omega⟩
      rw [hk] at h; exact absurd h (dN_pos k).ne'

/-- A list of length at least four, by its two first and two last entries. -/
theorem list_four {α : Type*} (L : List α) (h : 4 ≤ L.length) :
    ∃ (a b c d : α) (mid : List α), L = a :: b :: (mid ++ [c, d]) ∧ mid.length = L.length - 4 := by
  match L, h with
  | a :: b :: rest, h =>
    rcases List.eq_nil_or_concat' rest with h1 | ⟨r1, d, rfl⟩
    · subst h1; simp at h
    · rcases List.eq_nil_or_concat' r1 with h2 | ⟨mid, c, rfl⟩
      · subst h2; simp at h
      · refine ⟨a, b, c, d, mid, by simp, ?_⟩
        simp

/-! ### Soundness of the finite check (L9.8) -/

theorem lin_key {A B μ t : ℝ} (h1 : 16 * μ ≤ 12 * A) (h2 : 11 * μ + 12 * B ≤ 12 * A)
    (ht : 1 ≤ t) : μ / 12 * (16 * t - 5) ≤ A * t - B := by
  nlinarith [mul_nonneg (show 0 ≤ A - 16 * μ / 12 by linarith) (show 0 ≤ t - 1 by linarith)]

theorem lin12_spec {A B μ : ℕ} (h : lin12 A B μ = true) {t : ℝ} (ht : 1 ≤ t) :
    (μ : ℝ) / 12 * (16 * t - 5) ≤ A * t - B := by
  simp only [lin12, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h1, h2⟩ := h
  exact lin_key (by exact_mod_cast h1) (by exact_mod_cast h2) ht

theorem mu176_spec {A B : ℕ} (hBA : B ≤ A) {t : ℝ} (ht : 1 ≤ t) :
    (mu176 A B : ℝ) / 176 * (16 * t - 5) ≤ A * t - B := by
  have h1 : mu176 A B ≤ 11 * A := min_le_left _ _
  have h2 : mu176 A B ≤ 16 * (A - B) := min_le_right _ _
  have h1' : (mu176 A B : ℝ) ≤ 11 * A := by exact_mod_cast h1
  have h2' : (mu176 A B : ℝ) ≤ 16 * ((A : ℝ) - B) := by
    have := (Nat.cast_le (α := ℝ)).mpr h2
    push_cast [Nat.cast_sub hBA] at this
    exact this
  have := lin_key (A := A) (B := B) (μ := 12 * (mu176 A B : ℝ) / 176) (t := t) (by linarith)
    (by linarith) ht
  calc (mu176 A B : ℝ) / 176 * (16 * t - 5) = 12 * (mu176 A B : ℝ) / 176 / 12 * (16 * t - 5) := by
        ring
    _ ≤ _ := this

theorem vS3m_spec {E : BMat} {C : Fin 3 → Fin 3 → ℕ} (h : vS3m E C = true) (j : Fin 6)
    (hj : compatB (perms6 j) E = true) : 3 * 176 ^ 6 ≤ prod6 C (perms6 j) := by
  unfold vS3m at h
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

/-- **L9.8, soundness of the verdict**: entries `A t − B` (scaled by `c`) give D1, DX or S(3)
with constant `c (16 t − 5)`, for every real `t ≥ 1`. -/
theorem verdict82_sound {E : BMat} {A B : Fin 3 → Fin 3 → ℕ} (h : verdict82 E A B = true)
    {w : Fin 3 → Fin 3 → ℝ} {c t : ℝ} (hc : 0 ≤ c) (ht : 1 ≤ t)
    (hw : ∀ a b, E a b = false → c * ((A a b : ℝ) * t - B a b) ≤ w a b) :
    DomIdx E w (c * (16 * t - 5)) ∨ DomXIdx E w (c * (16 * t - 5)) ∨
      HexBIdx E w (c * (16 * t - 5)) 3 := by
  unfold verdict82 at h
  simp only [Bool.or_eq_true] at h
  rcases h with (hd | hx) | hs
  · left
    intro a b hab
    have := all9_spec hd a b
    rw [hab, Bool.false_or] at this
    have k := lin12_spec this ht
    calc c * (16 * t - 5) = c * (((12 : ℕ) : ℝ) / 12 * (16 * t - 5)) := by norm_num
      _ ≤ c * (A a b * t - B a b) := mul_le_mul_of_nonneg_left k hc
      _ ≤ w a b := hw a b hab
  · right; left
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    obtain ⟨hn, hc'⟩ := hx
    refine ⟨by rw [card_filter_eq_nTrue]; exact hn, fun a b hab => ?_⟩
    have := all9_spec hc' a b
    rw [hab, Bool.false_or] at this
    have k := lin12_spec this ht
    rw [dx12_eq] at k
    calc c * (16 * t - 5) * dxIdx E a b = c * (12 * dxIdx E a b / 12 * (16 * t - 5)) := by ring
      _ ≤ c * (A a b * t - B a b) := mul_le_mul_of_nonneg_left k hc
      _ ≤ w a b := hw a b hab
  · right; right
    simp only [Bool.and_eq_true] at hs
    obtain ⟨hBA, hv⟩ := hs
    intro σ hσ
    obtain ⟨j, rfl⟩ := exists_perms6 σ hσ.1
    have hcB : compatB (perms6 j) E = true :=
      all9_intro fun c d => by
        cases hcd : E c d
        · rfl
        · simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq]
          exact hσ.2 c d hcd
    have hpr := vS3m_spec hv j hcB
    rw [prod6_eq] at hpr
    set g := gp (perms6 j) with hg
    have hpr' : (3 * 176 ^ 6 : ℝ) ≤ ∏ k, (mu176 (A (g k).1 (g k).2) (B (g k).1 (g k).2) : ℝ) := by
      exact_mod_cast hpr
    have hprop : ∀ k, E (g k).1 (g k).2 = false := fun k => by
      cases hk : E (g k).1 (g k).2
      · rfl
      · exact absurd (hσ.1 (hσ.2 _ _ hk)) (offPair_ne k)
    have hct : 0 ≤ c * (16 * t - 5) / 176 := by
      have : 0 ≤ 16 * t - 5 := by linarith
      positivity
    have hk : ∀ k, c * (16 * t - 5) / 176 * (mu176 (A (g k).1 (g k).2) (B (g k).1 (g k).2) : ℝ)
        ≤ w (g k).1 (g k).2 := fun k => by
      have hb := all9_spec hBA (g k).1 (g k).2
      rw [Nat.ble_eq] at hb
      have := mu176_spec hb ht
      calc c * (16 * t - 5) / 176 * (mu176 (A (g k).1 (g k).2) (B (g k).1 (g k).2) : ℝ)
          = c * ((mu176 (A (g k).1 (g k).2) (B (g k).1 (g k).2) : ℝ) / 176 * (16 * t - 5)) := by
            ring
        _ ≤ c * (A (g k).1 (g k).2 * t - B (g k).1 (g k).2) := mul_le_mul_of_nonneg_left this hc
        _ ≤ _ := hw _ _ (hprop k)
    calc 3 * (c * (16 * t - 5)) ^ 6 = (c * (16 * t - 5) / 176) ^ 6 * (3 * 176 ^ 6) := by ring
      _ ≤ (c * (16 * t - 5) / 176) ^ 6 *
          ∏ k, (mu176 (A (g k).1 (g k).2) (B (g k).1 (g k).2) : ℝ) :=
          mul_le_mul_of_nonneg_left hpr' (pow_nonneg hct 6)
      _ = ∏ k, c * (16 * t - 5) / 176 * (mu176 (A (g k).1 (g k).2) (B (g k).1 (g k).2) : ℝ) := by
          rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
      _ ≤ _ := prod_le_prod₀ (fun k _ => mul_nonneg hct (Nat.cast_nonneg _)) fun k _ => hk k

end Outerplanar.Full
