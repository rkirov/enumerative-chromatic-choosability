/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.TriLaw
import Outerplanar.Wecc.PathProfile
import Outerplanar.Statements

/-!
# A path coned over a triangle

A *coned path* over a triangle `{h, p, q}` is a path `u₀ … u_m` all of whose vertices are adjacent
to `h`, with `u₀ ~ p` and `u_m ~ q`. Given the colour `b` of `h`, its profile is the path profile
`pathW m` with the lists `L uⱼ ∖ {b}`. This file proves the inequality (∗) of the note: averaged
over the triangle law of `Outerplanar/Wecc/TriLaw.lean`, the logarithm of the profile is at least
that of the constant-list count `A′_m = pA (k - 1) m` plus the logarithms of the geometric means.

* `pathW_mono` — the profile grows with the lists;
* `pathW_eq_faceSum` — the profile is the face sum with bare edges (`Outerplanar/FaceDefs.lean`);
* `pathW_const_of` — for one constant list `K` of size `n` and unit weights it is `pD n m` on the
  diagonal and `pA n m` off it;
* `offdiag_path` — **(O)**: for a bijection `σ : S → T` fixing `S ∩ T`, the sum of the logarithms
  of the profile over the pairs `d ≠ σ c` is at least `k (k - 1) (log pA k m + Σ log gmean)`, for
  every `k ≥ 3`: by the face closure (`cl_four_le`, `cl_three`) when the path has two or more
  vertices, by the one-vertex strip inequality at `R = 0` (`si_one`) otherwise;
* `cone_sum` — **(∗)**: the average over a triangle law, for lists of size `k ≥ 4`.

## Provenance

`ai_research_notes/k24free/FABLE_CASE3.md`, §3 (proof of Theorem A: the inequality (∗) and the
off-diagonal sum (O) at list size `k - 1`), refereed in
`ai_research_notes/k24free/REFEREE_CASE3.md`,
§2.1 (with its wording fixes (a), (b): `CL k′ (m + 1)` for the face closure, Lemma 2 at `R = 0` for
a one-vertex path at list size 3) (2026-11 AI research collaboration on this repository).

Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc

open Finset

/-! ### The profile -/

/-- **The profile grows with the lists.** -/
theorem pathW_mono (m : ℕ) {L L' : Fin (m + 1) → Finset ℕ} (hLL : ∀ j, L j ⊆ L' j)
    {ω : Fin (m + 1) → ℕ → ℝ} (hω : ∀ j, ∀ e ∈ L' j, 0 ≤ ω j e) (c d : ℕ) :
    pathW m L ω c d ≤ pathW m L' ω c d := by
  rw [← sum_pathCols, ← sum_pathCols]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun g hg => ?_) fun g hg _ => ?_
  · simp only [pathCols, mem_filter, Fintype.mem_piFinset] at hg ⊢
    exact ⟨fun j => hLL j (hg.1 j), hg.2⟩
  · simp only [pathCols, mem_filter, Fintype.mem_piFinset] at hg
    exact Finset.prod_nonneg fun j _ => hω j _ (hg.1 j)

theorem pathCol_ne_iff {m : ℕ} (c d : ℕ) (g : Fin (m + 1) → ℕ) :
    (∀ j : Fin (m + 2), pathCol c d g j.castSucc ≠ pathCol c d g j.succ) ↔
      g 0 ≠ c ∧ g (Fin.last m) ≠ d ∧ ∀ j : Fin m, g j.castSucc ≠ g j.succ := by
  have e0 : ∀ j : Fin (m + 3), j.val = 0 → pathCol c d g j = c := fun j h =>
    consSnoc_zero _ _ _ _ h
  have eL : ∀ j : Fin (m + 3), j.val = m + 2 → pathCol c d g j = d := fun j h =>
    consSnoc_last _ _ _ _ h
  have eM : ∀ (j : Fin (m + 3)) (i : Fin (m + 1)), j.val = i.val + 1 → pathCol c d g j = g i :=
    fun j i h => consSnoc_mid _ _ _ _ _ h
  constructor
  · intro H
    refine ⟨fun h => H 0 ?_, fun h => H (Fin.last (m + 1)) ?_,
      fun i h => H ⟨i.val + 1, by omega⟩ ?_⟩
    · rw [e0 _ (by simp), eM _ 0 (by simp), h]
    · rw [eM _ (Fin.last m) (by simp), eL _ (by simp), h]
    · rw [eM _ i.castSucc (by simp), eM _ i.succ (by simp), h]
  · rintro ⟨h0, hL, hM⟩ j
    by_cases hj0 : j.val = 0
    · rw [e0 _ (by simp [hj0]), eM _ 0 (by simp [hj0])]
      exact Ne.symm h0
    by_cases hjL : j.val = m + 1
    · rw [eM _ (Fin.last m) (by simp [hjL]), eL _ (by simp [hjL])]
      exact hL
    · have h1 := hM ⟨j.val - 1, by omega⟩
      rw [eM _ ⟨j.val - 1, by omega⟩ (by simp; omega), eM _ ⟨j.val, by omega⟩ (by simp)]
      convert h1 using 2
      · ext; simp
      · ext; simp; omega

/-- **The profile is a face sum** with bare edges. -/
theorem pathW_eq_faceSum (m : ℕ) (L : Fin (m + 1) → Finset ℕ) (ω : Fin (m + 1) → ℕ → ℝ)
    (c d : ℕ) :
    pathW m L ω c d = faceSum L ω (fun _ c d => if c ≠ d then 1 else 0) c d := by
  rw [← sum_pathCols, faceSum, pathCols, Finset.sum_filter]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.prod_boole]
  simp only [mem_univ, true_implies]
  by_cases H : g 0 ≠ c ∧ g (Fin.last m) ≠ d ∧ ∀ j : Fin m, g j.castSucc ≠ g j.succ
  · simp only [eq_true H, eq_true ((pathCol_ne_iff c d g).mpr H), ↓reduceIte, mul_one]
  · simp only [eq_false H, eq_false (fun H' => H ((pathCol_ne_iff c d g).mp H')), ↓reduceIte,
      mul_zero]

/-- The constant profile for an arbitrary list. -/
theorem pathW_const_of {K : Finset ℕ} {n : ℕ} (hK : K.card = n) (hn : 2 ≤ n) :
    ∀ (m : ℕ) {c d : ℕ}, c ∈ K → d ∈ K →
      pathW m (fun _ => K) (fun _ _ => 1) c d = if c = d then pD n m else pA n m
  | 0, c, d, hc, hd => by
    rw [pathW_zero, pD_zero, pA_zero, oneW, Finset.sum_const, nsmul_eq_mul, mul_one]
    split_ifs with hcd
    · subst hcd
      have : K.filter (fun e => e ≠ c ∧ e ≠ c) = K.erase c := by
        ext e; simp [and_comm]
      rw [this, card_erase_of_mem hc, hK, Nat.cast_sub (by omega)]
      simp
    · have : K.filter (fun e => e ≠ c ∧ e ≠ d) = (K.erase c).erase d := by
        ext e; simp only [mem_filter, mem_erase]; tauto
      rw [this, card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hcd, hd⟩), card_erase_of_mem hc, hK,
        Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
  | m + 1, c, d, hc, hd => by
    rw [pathW_succ]
    have h : ∀ e ∈ K.filter (fun e => e ≠ d),
        pathW m (fun _ => K) (fun _ _ => (1 : ℝ)) c e * 1
          = (if e = c then pD n m else pA n m) := by
      intro e he
      rw [mul_one, pathW_const_of hK hn m hc (mem_filter.mp he).1]
      by_cases hce : c = e
      · subst hce; simp
      · rw [ite_eq_right hce, ite_eq_right (Ne.symm hce)]
    rw [Finset.sum_congr rfl h, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, pD_succ, pA_succ]
    by_cases hcd : c = d
    · subst hcd
      rw [ite_eq_left rfl]
      have e1 : (K.filter (fun e => e ≠ c)).filter (fun e => e = c) = ∅ := by
        ext e; simp only [mem_filter, Finset.notMem_empty, iff_false]; tauto
      have e2 : (K.filter (fun e => e ≠ c)).filter (fun e => ¬ e = c) = K.erase c := by
        ext e; simp only [mem_filter, mem_erase]; tauto
      rw [e1, e2, card_erase_of_mem hc, hK, card_empty, Nat.cast_sub (by omega)]
      push_cast; ring
    · rw [ite_eq_right hcd]
      have e1 : (K.filter (fun e => e ≠ d)).filter (fun e => e = c) = {c} := by
        ext e; simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro rfl; exact ⟨⟨hc, hcd⟩, rfl⟩
      have e2 : (K.filter (fun e => e ≠ d)).filter (fun e => ¬ e = c) = (K.erase d).erase c := by
        ext e; simp only [mem_filter, mem_erase]; tauto
      rw [e1, e2, card_erase_of_mem (mem_erase.mpr ⟨hcd, hc⟩), card_erase_of_mem hd, hK,
        card_singleton, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring

/-- The off-diagonal constant in closed form. -/
theorem pA_closed (k : ℕ) : ∀ m, (k : ℝ) * pA k m = ((k : ℝ) - 1) ^ (m + 2) - (-1) ^ (m + 2)
  | 0 => by rw [pA_zero]; ring
  | m + 1 => by
    have h1 := pA_closed k m
    have h2 := pD_sub_pA k m
    rw [pA_succ, pow_succ _ (m + 2), pow_succ (-1 : ℝ) (m + 2)]
    have e : pD k m = pA k m + (-1) ^ m := by linarith
    rw [e]
    have e2 : ((-1 : ℝ) ^ (m + 2)) = (-1) ^ m := by rw [pow_add]; norm_num
    rw [e2] at h1 ⊢
    linear_combination ((k : ℝ) - 1) * h1

/-! ### The off-diagonal sum (O) -/

theorem log_gmean_sum {S : Finset ℕ} {k : ℕ} (hS : S.card = k) (hk : 1 ≤ k) (v : ℕ → ℝ) :
    ∑ c ∈ S, Real.log (v c) = (k : ℝ) * Real.log (gmean S v) := by
  rw [log_gmean, hS, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- **(O)**: the off-diagonal sum of the logarithms of a path profile, for every `k ≥ 3`. -/
theorem offdiag_path {k : ℕ} (hk : 3 ≤ k) (m : ℕ) {S T : Finset ℕ} (hS : S.card = k)
    (hT : T.card = k) {σ : ℕ → ℕ} (hσ : Set.BijOn σ S T) (hfix : ∀ c ∈ S, c ∈ T → σ c = c)
    (L : Fin (m + 1) → Finset ℕ) (hL : ∀ j, (L j).card = k) (ω : Fin (m + 1) → ℕ → ℝ)
    (hω : ∀ j, ∀ e ∈ L j, 0 < ω j e) :
    (k : ℝ) * ((k : ℝ) - 1) * (Real.log (pA k m) + ∑ j, Real.log (gmean (L j) (ω j)))
      ≤ ∑ c ∈ S, ∑ d ∈ T with d ≠ σ c, Real.log (pathW m L ω c d) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- one vertex: the strip inequality at `R = 0`
    have h := si_one (k := k) (R := 0) (Or.inl ⟨hk, by norm_num⟩) le_rfl hS hT (hL 0) σ hσ hfix
      (hω 0)
    simp only [zero_mul, mul_zero, zero_add] at h
    rw [Fin.sum_univ_one, pA_zero]
    simp only [pathW_zero]
    have hden : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
    have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
    have e : (k : ℝ) * ((k : ℝ) - 1) * (1 / ((k : ℝ) * ((k : ℝ) - 1))) = 1 := by field_simp
    rw [e, one_mul] at h
    have h2 := mul_le_mul_of_nonneg_left h hden.le
    rw [← mul_assoc, e, one_mul] at h2
    exact h2
  · -- the face closure
    have hCL : CL k (m + 1 + 1) := by
      rcases Nat.lt_or_ge k 4 with h4 | h4
      · have : k = 3 := by omega
        subst this
        exact cl_three _ (by omega)
      · exact cl_four_le h4 _ (by omega)
    have hface := faceClosed_of_cl (by omega) (by omega) hCL S T L hS hT hL ω hω
      (fun _ c d => if c ≠ d then 1 else 0) (fun _ c d => by split_ifs <;> norm_num)
      (fun _ => 1) (fun _ => one_pos) (fun j => hasPot_ne _ _)
    obtain ⟨a, b, ha, hb, hpa, hpb, hW⟩ := hface
    set K := (((k : ℝ) - 1) ^ (m + 1 + 1) - (-1) ^ (m + 1 + 1)) / k
      * (∏ _j : Fin (m + 1 + 1), (1 : ℝ)) * ∏ j, gmean (L j) (ω j) with hK
    have hKe : K = pA k m * ∏ j, gmean (L j) (ω j) := by
      rw [hK, Finset.prod_const_one, mul_one, ← pA_closed k m]
      field_simp
    have hKpos : 0 < K := by
      rw [hKe]; exact mul_pos (pA_pos hk m) (Finset.prod_pos fun j _ => gmean_pos _ _)
    have hlogK : Real.log K = Real.log (pA k m) + ∑ j, Real.log (gmean (L j) (ω j)) := by
      rw [hKe, Real.log_mul (pA_pos hk m).ne' (Finset.prod_pos fun j _ => gmean_pos _ _).ne',
        Real.log_prod (fun j _ => (gmean_pos _ _).ne')]
    have hpt : ∀ c ∈ S, ∀ d ∈ T, d ≠ σ c →
        Real.log K + Real.log (a c) + Real.log (b d) ≤ Real.log (pathW m L ω c d) := by
      intro c hc d hd hdc
      have hcd : c ≠ d := fun e => hdc (by rw [hfix c hc (e ▸ hd), e])
      have h1 : K * (a c * b d) ≤ faceSum L ω (fun _ c d => if c ≠ d then 1 else 0) c d :=
        hW c hc d hd hcd
      rw [← pathW_eq_faceSum] at h1
      have hp : 0 < K * (a c * b d) := mul_pos hKpos (mul_pos (ha c hc) (hb d hd))
      rw [← Real.log_mul hKpos.ne' (ha c hc).ne', ← Real.log_mul (mul_pos hKpos (ha c hc)).ne'
        (hb d hd).ne', mul_assoc]
      exact Real.log_le_log hp h1
    refine le_trans ?_ (Finset.sum_le_sum fun c hc => Finset.sum_le_sum fun d hd =>
      hpt c hc d (mem_filter.mp hd).1 (mem_filter.mp hd).2)
    have hsa : ∑ c ∈ S, Real.log (a c) = 0 := by
      rw [← Real.log_prod (fun c hc => (ha c hc).ne'), hpa, Real.log_one]
    have hsb : ∑ d ∈ T, Real.log (b d) = 0 := by
      rw [← Real.log_prod (fun d hd => (hb d hd).ne'), hpb, Real.log_one]
    have hsbσ : ∑ c ∈ S, Real.log (b (σ c)) = 0 := by
      rw [← hsb]
      exact Finset.sum_nbij σ (fun c hc => hσ.mapsTo hc) (fun c hc c' hc' h => hσ.injOn hc hc' h)
        (fun d hd => by obtain ⟨c, hc, rfl⟩ := hσ.surjOn hd; exact ⟨c, hc, rfl⟩)
        (fun _ _ => rfl)
    have hrow : ∀ c ∈ S, ∑ d ∈ T with d ≠ σ c, (Real.log K + Real.log (a c) + Real.log (b d))
        = ((k : ℝ) - 1) * (Real.log K + Real.log (a c)) - Real.log (b (σ c)) := by
      intro c hc
      have hm := hσ.mapsTo hc
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.filter_ne',
        card_erase_of_mem hm, hT, Nat.cast_sub (by omega), Nat.cast_one,
        Finset.sum_erase_eq_sub hm, hsb]
      ring
    rw [Finset.sum_congr rfl hrow, Finset.sum_sub_distrib, hsbσ, ← Finset.mul_sum,
      Finset.sum_add_distrib, hsa, Finset.sum_const, hS, nsmul_eq_mul, hlogK]
    ring_nf
    exact le_rfl

/-! ### The average over a triangle law -/

/-- **(∗)**: the profile of a path coned over a triangle, averaged over a triangle law. -/
theorem cone_sum {k : ℕ} (hk : 4 ≤ k) {L₃ : Fin 3 → Finset ℕ} (hL₃ : ∀ i, (L₃ i).card = k)
    {T : Finset (Fin 3 → ℕ)} (hT : TriLaw k L₃ T) {h p q : Fin 3} (h1 : h ≠ p) (h2 : h ≠ q)
    (h3 : p ≠ q) (m : ℕ) (L : Fin (m + 1) → Finset ℕ) (hL : ∀ j, (L j).card = k)
    (ω : Fin (m + 1) → ℕ → ℝ) (hω : ∀ j, ∀ e ∈ L j, 0 < ω j e) :
    (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) *
        (Real.log (pA (k - 1) m) + ∑ j, Real.log (gmean (L j) (ω j)))
      ≤ ∑ t ∈ T, Real.log (pathW m (fun j => (L j).erase (t h)) ω (t p) (t q)) := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  -- the bijections `κ j : L₃ h → L j`
  have hκ : ∀ j, ∃ κ : ℕ → ℕ, Set.BijOn κ (L₃ h) (L j) ∧ ∀ c ∈ L₃ h, c ∈ L j → κ c = c :=
    fun j => exists_bij_fix ((hL₃ h).trans (hL j).symm)
  choose κ hκb hκf using hκ
  have hsub : ∀ b ∈ L₃ h, ∀ j, (L j).erase (κ j b) ⊆ (L j).erase b := by
    intro b hb j e he
    rw [mem_erase] at he ⊢
    refine ⟨fun hbe => he.1 ?_, he.2⟩
    rw [hbe, hκf j b hb (hbe ▸ he.2)]
  have hcard : ∀ b ∈ L₃ h, ∀ j, ((L j).erase (κ j b)).card = k - 1 := fun b hb j => by
    rw [card_erase_of_mem ((hκb j).mapsTo hb), hL]
  have hω' : ∀ b ∈ L₃ h, ∀ j, ∀ e ∈ (L j).erase (κ j b), 0 < ω j e := fun b _ j e he =>
    hω j e (mem_of_mem_erase he)
  have hpos : ∀ b ∈ L₃ h, ∀ a c, 0 < pathW m (fun j => (L j).erase (κ j b)) ω a c :=
    fun b hb a c => pathW_pos (by omega) m _ ω (hcard b hb) (hω' b hb) a c
  have hmono : ∀ b ∈ L₃ h, ∀ a c, Real.log (pathW m (fun j => (L j).erase (κ j b)) ω a c)
      ≤ Real.log (pathW m (fun j => (L j).erase b) ω a c) := fun b hb a c =>
    Real.log_le_log (hpos b hb a c) (pathW_mono m (hsub b hb)
      (fun j e he => (hω j e (mem_of_mem_erase he)).le) a c)
  -- the slices
  rw [hT.sum_hub h]
  have hslice : ∀ b ∈ L₃ h, ((k : ℝ) - 1) * ((k : ℝ) - 2) *
      (Real.log (pA (k - 1) m) + ∑ j, Real.log (gmean ((L j).erase (κ j b)) (ω j)))
      ≤ ∑ t ∈ T with t h = b, Real.log (pathW m (fun j => (L j).erase (t h)) ω (t p) (t q)) := by
    intro b hb
    obtain ⟨S₁, S₂, σ, -, -, c1, c2, hσ, hfix, e⟩ := hT.sum_slice h1 h2 h3 hb
      (fun b a c => Real.log (pathW m (fun j => (L j).erase b) ω a c))
    rw [e]
    have hO := offdiag_path (k := k - 1) (by omega) m c1 c2 hσ hfix _ (hcard b hb) ω (hω' b hb)
    rw [hk1, show (k : ℝ) - 1 - 1 = (k : ℝ) - 2 by ring] at hO
    exact hO.trans (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => hmono b hb a c)
  refine le_trans ?_ (Finset.sum_le_sum hslice)
  -- the average of the geometric means
  have havg : ∀ j, ∑ b ∈ L₃ h, Real.log (gmean ((L j).erase (κ j b)) (ω j))
      = (k : ℝ) * Real.log (gmean (L j) (ω j)) := by
    intro j
    rw [log_gmean_sum (hL₃ h) (by omega) (fun b => gmean ((L j).erase (κ j b)) (ω j)),
      gmean_gmean_erase (by omega) (hL₃ h) (hL j) (fun b hb => (hκb j).mapsTo hb)
        (hκb j).injOn]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, hL₃, nsmul_eq_mul,
    Finset.sum_comm, Finset.sum_congr rfl fun j _ => havg j, ← Finset.mul_sum]
  ring_nf
  exact le_rfl

end Outerplanar.Wecc
