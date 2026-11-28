/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.LongEvenAlg
import Outerplanar.Full.LongEvenCov
import Outerplanar.Full.LongM10a

/-!
# Even long faces with D1 and DX sides (milestone M9)

Component C8.2 of the automaton proof: an even face with `m ≥ 4` interior vertices whose sides are
all D1 or DX lands in D1, DX or S(3) (`LongEven0Hyp`). Long-face blueprint
(`ai_research_notes/OUTERPLANAR_LONG_FACES_LEAN_BLUEPRINT_2026-11-28.md`, L9.9–L9.10, round R14;
refereed correct in round R15).

* **`evenBare_auto`** (L9.9) — all sides D1: in the aligned frames of `psum_aligned` either every
  proper aligned cell reaches `d_{m+1}` (D1), or a deficient diagonal cell `(x, x)` forces the four
  outer masks (`defic_split`), the entries are `A t − B` (`amat_four`), and the finite check F9
  (`slice82_ok`, `verdict82_sound`) decides D1, DX or S(3);
* **`longEven0`** (L9.10) — `LongEven0Hyp`, with `evenDX_dom` for a DX side;
* **`ecc_three_of_blocks_m10b`** — every graph with a block decomposition is 3-ECC, given the one
  remaining hypothesis `LongEvenOneSHyp` (C8.3 with one S(3) side on an even face, M10b).

The automaton proof is agy's (2026-11-28 interactive session); the six-families are
Bradshaw–Masařík–Stacho (J. Graph Theory 2022, Theorem 3.2); the bare-face `amat` frames are from a
ChatGPT session (`Outerplanar/GainBare.lean`). The structure lemma and the finite check are new in
the R14 blueprint. Formalized by Claude.
-/

namespace Outerplanar.Full

open Finset

private theorem bool_or4 {p q r s e : Bool} (h : p = false → q = false → r = false → s = false →
    e = true) : (p || q || r || s || e) = true := by
  cases p <;> cases q <;> cases r <;> cases s <;> simp_all

private theorem onlyX_intro {x : Fin 3} {d : Fin 3 → Bool} (h : ∀ l, d l = true → l = x) :
    onlyX x d = true := by
  have h' : ∀ l, (decide (l = x) || !d l) = true := fun l => by
    cases hd : d l
    · simp
    · simp [h l hd]
  simp only [onlyX, Bool.and_eq_true]
  exact ⟨⟨h' 0, h' 1⟩, h' 2⟩

/-- **L9.9 (C8.2(b)): an even face with all sides D1 lands in D1, DX or S(3).** -/
theorem evenBare_auto {m : ℕ} (hm : Even m) (hm4 : 4 ≤ m) (Lu Lv : Finset ℕ)
    (Li : Fin m → Finset ℕ) (hLu : Lu.card = 3) (hLv : Lv.card = 3) (hLi : ∀ j, (Li j).card = 3)
    (E : Fin (m + 1) → ℕ → ℕ → ℝ) (hE0 : ∀ j c d, 0 ≤ E j c d) (A : Fin (m + 1) → ℝ)
    (hA : ∀ j, 0 < A j)
    (hE : ∀ j, Dominant (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j)) :
    Dominant Lu Lv (faceSum Li (fun _ _ => 1) E) (faceConst3 m * ∏ j, A j) ∨
    DomX Lu Lv (faceSum Li (fun _ _ => 1) E) (faceConst3 m * ∏ j, A j) ∨
    HexB Lu Lv (faceSum Li (fun _ _ => 1) E) (faceConst3 m * ∏ j, A j) 3 := by
  have hP0 : 0 ≤ ∏ j, A j := Finset.prod_nonneg fun j _ => (hA j).le
  have hcount : ∀ c ∈ Lu, ∀ d ∈ Lv, (∏ j, A j) * psum (List.ofFn Li ++ [Lv]) (nes (m + 1)) c d
      ≤ faceSum Li (fun _ _ => 1) E c d := fun c hc d hd => by
    have h1 := faceSum_ge_bare Lu Lv Li E hE0 A (fun j => (hA j).le) hE hc hd
    have h2 : faceSum Li (fun _ _ => 1) (fun _ => neP) c d
        = psum (List.ofFn Li ++ [Lv]) (nes (m + 1)) c d := by
      rw [faceSum_eq_psum Li Lv _ c d hd, List.ofFn_const]
      rfl
    rwa [h2] at h1
  have hcard : ∀ L ∈ List.ofFn Li, L.card = 3 := fun L hL => by
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hL
    exact hLi i
  obtain ⟨ψ, hψ, hψm⟩ := exists_enum hLv
  obtain ⟨φ, δs, hφ, hφm, hlen, hle, hkeep⟩ :=
    psum_aligned (List.ofFn Li) Lv ψ hcard hψ hψm Lu hLu
  rw [List.length_ofFn] at hlen hle
  -- the root entries through the aligned matrix
  have hlow : ∀ i l, (∏ j, A j) * (amat δs i l : ℝ) ≤ faceSum Li (fun _ _ => 1) E (φ i) (ψ l) :=
    fun i l => le_trans (mul_le_mul_of_nonneg_left (hle i l) hP0) (hcount _ (hφm i) _ (hψm l))
  have hfc : faceConst3 m * ∏ j, A j = (∏ j, A j) * dN (m + 1) := by
    rw [faceConst3_eq_dN, mul_comm]
  set Ep := eqPat φ ψ with hEp
  have hEpf : ∀ a b, Ep a b = false ↔ φ a ≠ ψ b := fun a b => eqPat_false
  by_cases hdef : ∃ x, Ep x x = false ∧ amat δs x x < dN (m + 1)
  · -- a deficient diagonal cell: the structure of the masks
    obtain ⟨x, hxE, hlt⟩ := hdef
    have hn5 : 4 ≤ δs.length := by omega
    obtain ⟨a, b, c, d, mid, hδs, hmid⟩ := list_four δs hn5
    rw [hlen] at hmid
    have hodd : Odd (m + 1) := hm.add_one
    -- the split lemma at a given decomposition
    have split : ∀ (pre post : List (Fin 3 → Bool)) (δ : Fin 3 → Bool), δs = pre ++ δ :: post →
        ∀ l, δ l = true →
        (l = x → pre.length = 1 ∨ post.length = 1) ∧ (l ≠ x → pre.length = 0 ∨ post.length = 0) :=
      fun pre post δ e l hl => by
        have hL : pre.length + 1 + post.length = m + 1 := by
          rw [← hlen, e, List.length_append, List.length_cons]; ring
        rw [e] at hlt
        rw [← hL] at hlt hodd
        exact defic_split pre post δ x l hodd hlt hl
    have hmid0 : ∀ δ ∈ mid, ∀ l, δ l = false := by
      intro δ hδ l
      by_contra hc
      rw [Bool.not_eq_false] at hc
      obtain ⟨s, t, rfl⟩ := List.append_of_mem hδ
      have e : δs = (a :: b :: s) ++ δ :: (t ++ [c, d]) := by rw [hδs]; simp
      have h := split _ _ δ e l hc
      simp only [List.length_cons, List.length_append, List.length_nil] at h
      by_cases hlx : l = x
      · rcases h.1 hlx with h1 | h1 <;> omega
      · rcases h.2 hlx with h1 | h1 <;> omega
    have hmidR : mid = List.replicate (m + 1 - 4) (fun _ => false) :=
      List.eq_replicate_iff.mpr ⟨hmid, fun δ hδ => funext fun l => hmid0 δ hδ l⟩
    have ha : a x = false := by
      by_contra hc
      rw [Bool.not_eq_false] at hc
      have h := (split [] (b :: (mid ++ [c, d])) a (by rw [hδs]; rfl) x hc).1 rfl
      simp only [List.length_cons, List.length_append, List.length_nil] at h
      omega
    have hd : d x = false := by
      by_contra hc
      rw [Bool.not_eq_false] at hc
      have h := (split (a :: b :: (mid ++ [c])) [] d (by rw [hδs]; simp) x hc).1 rfl
      simp only [List.length_cons, List.length_append, List.length_nil] at h
      omega
    have hb : ∀ l, b l = true → l = x := fun l hl => by
      by_contra hlx
      have h := split [a] (mid ++ [c, d]) b (by rw [hδs]; rfl) l hl
      simp only [List.length_cons, List.length_append, List.length_nil] at h
      rcases h.2 hlx with h1 | h1 <;> omega
    have hc : ∀ l, c l = true → l = x := fun l hl => by
      by_contra hlx
      have h := split (a :: b :: mid) [d] c (by rw [hδs]; simp) l hl
      simp only [List.length_cons] at h
      rcases h.2 hlx with h1 | h1 <;> omega
    -- an index on which no mask is true keeps its colour
    have hkeep' : ∀ i, a i = false → b i = false → c i = false → d i = false → φ i = ψ i := by
      intro i h0 h1 h2 h3
      refine hkeep i fun δ hδ => ?_
      rw [hδs] at hδ
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hδ
      rcases hδ with rfl | rfl | hδ | rfl | rfl
      · exact h0
      · exact h1
      · exact hmid0 δ hδ i
      · exact h2
      · exact h3
    have hbc : (b x || c x) = true := by
      by_contra hn
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hn
      exact (hEpf x x).mp hxE (hkeep' x ha hn.1 hn.2 hd)
    have hne1 : ∀ z : Fin 3, z ≠ z + 1 := by decide
    have hkB : keepB x a b c d Ep = true := by
      simp only [keepB, Bool.and_eq_true]
      refine ⟨⟨⟨⟨all9_intro fun i j => pinj_bool (fun h1 h2 => hne1 j ?_) (fun h1 h3 => hne1 i ?_),
        by rw [hxE]; rfl⟩, ?_⟩, ?_⟩, ?_⟩
      · simp only [hEp, eqPat, decide_eq_true_eq] at h1 h2; exact hψ (h1.symm.trans h2)
      · simp only [hEp, eqPat, decide_eq_true_eq] at h1 h3; exact hφ (h1.trans h3.symm)
      all_goals
        refine bool_or4 fun h0 h1 h2 h3 => ?_
        simp only [hEp, eqPat, decide_eq_true_eq]
        exact hkeep' _ h0 h1 h2 h3
    -- the finite check
    have hs := slice82_ok x a d
    unfold slice82 at hs
    rw [ha, hd, Bool.false_or, Bool.false_or, List.all_eq_true] at hs
    have hs1 := hs b (mem_codes3 b)
    rw [List.all_eq_true] at hs1
    have hs2 := hs1 c (mem_codes3 c)
    rw [onlyX_intro hb, onlyX_intro hc, hbc] at hs2
    simp only [Bool.and_self, Bool.not_true, Bool.false_or] at hs2
    have hv := allBMat_spec hs2 Ep
    rw [hkB, Bool.not_true, Bool.false_or] at hv
    -- the entries `A t − B`
    have hk : Odd (m + 1 - 4) := by
      obtain ⟨r, hr⟩ := hm; exact ⟨r - 2, by omega⟩
    have hform : ∀ i l, (amat δs i l : ℝ) = (capA (amat2 a b) (amat2 c d) i l : ℝ) *
        (dN (m + 1 - 4) : ℝ) - capB (amat2 a b) (amat2 c d) i l := fun i l => by
      have := amat_four a b c d (m + 1 - 4) hk i l
      rw [← hmidR, ← hδs] at this
      have : ((amat δs i l + capB (amat2 a b) (amat2 c d) i l : ℕ) : ℝ)
          = ((capA (amat2 a b) (amat2 c d) i l * dN (m + 1 - 4) : ℕ) : ℝ) := by rw [this]
      simp only [Nat.cast_add, Nat.cast_mul] at this
      linarith
    have ht : (1 : ℝ) ≤ dN (m + 1 - 4) := by
      obtain ⟨k, hk'⟩ : ∃ k, m + 1 - 4 = k + 1 := ⟨m - 4, by omega⟩
      rw [hk']; exact_mod_cast dN_pos k
    have h16 : (16 : ℝ) * dN (m + 1 - 4) - 5 = dN (m + 1) := by
      have := dN_add_four (m + 1 - 4) hk
      rw [show m + 1 - 4 + 4 = m + 1 by omega] at this
      have : ((dN (m + 1) + 5 : ℕ) : ℝ) = ((16 * dN (m + 1 - 4) : ℕ) : ℝ) := by rw [this]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at this
      linarith
    have hres := verdict82_sound hv (w := fun i l => faceSum Li (fun _ _ => 1) E (φ i) (ψ l))
      hP0 ht fun i l _ => by rw [← hform]; exact hlow i l
    rw [h16, ← hfc] at hres
    rcases hres with h | h | h
    · exact Or.inl (dominant_of_idx hLu hLv hφ hψ hφm hψm h)
    · exact Or.inr (Or.inl (domX_of_idx hLu hLv hφ hψ hφm hψm h))
    · exact Or.inr (Or.inr (hexB_of_idx hLu hLv hφ hψ hφm hψm h))
  · -- no deficient cell: D1
    push Not at hdef
    left
    refine dominant_of_idx hLu hLv hφ hψ hφm hψm fun i l hil => ?_
    have h1 : dN (m + 1) ≤ amat δs i l := by
      by_cases e : i = l
      · subst e; exact hdef i hil
      · have := amat_ge δs i l
        rw [hlen] at this
        have e' : cnt (m + 1) i l = dN (m + 1) := by simp [cnt, e]
        omega
    have h1' : (dN (m + 1) : ℝ) ≤ amat δs i l := by exact_mod_cast h1
    rw [hfc]
    exact le_trans (mul_le_mul_of_nonneg_left h1' hP0) (hlow i l)

/-- **Milestone M9, component C8.2 (L9.10)**: `LongEven0Hyp`. -/
theorem longEven0 : LongEven0Hyp := by
  intro m hm hm4 Lu Lv Li hLu hLv hLi E hE0 A hA hE
  by_cases h : ∀ j,
      Dominant (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j)
  · exact evenBare_auto hm hm4 Lu Lv Li hLu hLv hLi E hE0 A hA h
  · push Not at h
    obtain ⟨j, hj⟩ := h
    exact Or.inl (evenDX_dom hm hm4 Lu Lv Li hLu hLv hLi E hE0 A hA hE j ((hE j).resolve_left hj))

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Graphs with a block decomposition are 3-ECC**, given the one remaining hypothesis C8.3 with
one S(3) side on an even face (`LongEvenOneSHyp`, milestone M10b). -/
theorem ecc_three_of_blocks_m10b (h10b : LongEvenOneSHyp) (D : BlockDecomp G ι) : G.ECCAt 3 :=
  ecc_three_of_blocks_long longEven0 longM10a h10b D

end Outerplanar.Full
