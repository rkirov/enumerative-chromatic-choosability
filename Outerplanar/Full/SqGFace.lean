/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.SqGSound

/-!
# Squares with loaded sides: from records to the face (milestone M6)

The face-level soundness of the pinned Gibbs records (`Outerplanar/Full/SqGDefs.lean`,
`SqGSound.lean`) for components C3–C5 of the full outerplanar 3-ECC proof (agy, 2026-11-28
interactive session; `ai_research_notes/OUTERPLANAR_FULL_3ECC_2026-11-28.md`).

* `sqG_tables` — a record bounds the output of a square from real side tables: unloaded sides above
  `A j · mm / 12`, loaded sides with six-family product at least `B j · A j⁶` on the pinned child
  matching; output `≥ (Rn / Rd) · ∏_{loaded} B j · (3 ∏ A)⁶` on the pinned root matching;
* `serves_spec`, `covKey_spec`, `covSlice_spec` — what the coverage checks give;
* `sq_normal` — normal-form enumerations of a square (aligned along the path) and the admissibility
  `consB` of their root pattern (as in `sq0_closed`);
* **`sq_loaded`** — for a loaded mask `ld`: unloaded sides in D1 or DX, loaded sides in S(B j), and
  records covering every code triple at ratio `Rn / Rd`. Then the output is in
  S((Rn / Rd) · ∏_{loaded} B j), or the square is an exception of the coverage (with the data of
  its normal form, for the W squares of C3).

The automaton proof is agy's; the six-families are Bradshaw–Masařík–Stacho 2022 (Theorem 3.2).
Formal statements new to this project; formalized by Claude.
-/

namespace Outerplanar.Full

open Finset

/-! ### From side tables to the record -/

/-- The tables of a square in normal form. -/
noncomputable def tbl3 (E : Fin 3 → ℕ → ℕ → ℝ) (α γ0 γ1 β : Fin 3 → ℕ) :
    Fin 3 → Fin 3 → Fin 3 → ℝ := fun j s u =>
  if j = 0 then E 0 (α s) (γ0 u) else if j = 1 then E 1 (γ0 s) (γ1 u) else E 2 (γ1 s) (β u)

theorem checkG_Rd {g : GRec} (h : checkG g = true) : 0 < g.Rd := by
  have h' : checkE g (unpack g.cnt g.pk) = true := h
  simp only [checkE, Bool.and_eq_true, decide_eq_true_eq] at h'
  exact h'.1.1.1.1.2

/-- **A record bounds a square, from its real side tables.** -/
theorem sqG_tables {g : GRec} (h : checkG g = true) (G : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (A B : Fin 3 → ℝ) (hA : ∀ j, 0 < A j) (hB : ∀ j, 0 ≤ B j) (hG0 : ∀ j s u, 0 ≤ G j s u)
    (hunl : ∀ j, g.ld j = false → ∀ s u, A j * (mm (g.md j) (g.cd j) s u : ℝ) / 12 ≤ G j s u)
    (hld : ∀ j, g.ld j = true → ∀ f, g.mu j f ≠ 0 →
      B j * A j ^ 6 ≤ ∏ k, G j (gp (perms6 f) k).1 (gp (perms6 f) k).2) :
    (g.Rn : ℝ) / g.Rd * (∏ j, if g.ld j = true then B j else 1) * (3 * ∏ j, A j) ^ 6 ≤
      ∏ k, sqH G (gp (perms6 g.s0) k).1 (gp (perms6 g.s0) k).2 := by
  set c : Fin 3 → ℝ := fun j => (scl g j : ℝ) / A j with hc
  have hc0 : ∀ j, 0 < c j := fun j => by
    simp only [hc, scl]; split_ifs <;> exact div_pos (by norm_num) (hA j)
  set H : Fin 3 → Fin 3 → Fin 3 → ℝ := fun j s u => c j * G j s u with hH
  have key := checkG_sound (H := H) h B (fun j s u => mul_nonneg (hc0 j).le (hG0 j s u)) hB
    (fun j hj s u => by
      have e := hunl j hj s u
      have hAj := hA j
      simp only [hH, hc, scl, hj, Bool.false_eq_true, if_false]
      rw [div_mul_eq_mul_div, le_div_iff₀ hAj]
      push_cast at e ⊢
      nlinarith)
    (fun j hj f hf => by
      have e := hld j hj f hf
      have hAj := hA j
      have e2 : ∏ k, H j (gp (perms6 f) k).1 (gp (perms6 f) k).2
          = (1 / A j) ^ 6 * ∏ k, G j (gp (perms6 f) k).1 (gp (perms6 f) k).2 := by
        simp only [hH, hc, scl, hj, if_true, Nat.cast_one]
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
      rw [e2]
      have h6 : (0 : ℝ) < A j ^ 6 := pow_pos hAj 6
      calc B j = (1 / A j) ^ 6 * (B j * A j ^ 6) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left e (by positivity))
  have eH : ∀ a b, sqH H a b = (c 0 * c 1 * c 2) * sqH G a b := fun a b => by
    simp only [sqH, hH, mul_sum]
    refine sum_congr rfl fun s _ => sum_congr rfl fun u _ => by ring
  simp only [eH, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at key
  have hC : 0 < c 0 ^ 6 * c 1 ^ 6 * c 2 ^ 6 := by
    have := hc0 0; have := hc0 1; have := hc0 2; positivity
  refine le_of_mul_le_mul_left (a := c 0 ^ 6 * c 1 ^ 6 * c 2 ^ 6) ?_ hC
  refine le_trans (le_of_eq ?_) key
  simp only [kc, hc, Fin.prod_univ_three]
  have h0 := (hA 0).ne'
  have h1 := (hA 1).ne'
  have h2 := (hA 2).ne'
  push_cast
  field_simp
  ring

/-! ### The coverage checks -/

theorem eq3_spec {f h : Fin 3 → Bool} (e : eq3 f h = true) : f = h := by
  simp only [eq3, Bool.and_eq_true, beq_iff_eq] at e
  obtain ⟨⟨e0, e1⟩, e2⟩ := e
  funext j; fin_cases j <;> assumption

theorem perms6_inj : ∀ i : Fin 6, Function.Injective (perms6 i) := by decide

theorem compatB_spec {σ : Fin 3 → Fin 3} {E : BMat} (h : compatB σ E = true) :
    ∀ c d, E c d = true → σ c = d := fun c d hcd => by
  have := all9_spec h c d
  simpa [hcd] using this

theorem compat_rootPat {s0 : Fin 6} {E : BMat} (h : Compat (perms6 s0) E) :
    E = rootPat s0 (fun a => E a (perms6 s0 a)) := by
  funext a b
  unfold rootPat
  by_cases hab : perms6 s0 a = b
  · subst hab; simp
  · cases hE : E a b
    · simp [hab]
    · exact absurd (h.2 a b hE) hab

/-- What a serving record satisfies. -/
theorem serves_spec {g : GRec} {ld : Fin 3 → Bool} {cd : Fin 3 → Fin 3 → Bool} {t : Fin 3 → Bool}
    {s0 : Fin 6} {Rn Rd : ℕ} (h : serves g ld cd t s0 Rn Rd = true) :
    g.ld = ld ∧ g.s0 = s0 ∧ Rn * g.Rd ≤ g.Rn * Rd ∧
      (∀ j, ld j = true → ∀ f, g.mu j f ≠ 0 → Compat (perms6 f) (diagP (cd j))) ∧
      ∀ j, ld j = false → g.cd j = cd j ∧ (g.md j = 2 ∨ (g.md j = 1 ↔ t j = true)) := by
  simp only [serves, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨hl, hs⟩, hR⟩, hj⟩ := h
  refine ⟨eq3_spec hl, hs, hR, fun j hj' f hf => ?_, fun j hj' => ?_⟩
  · have := allFin3_spec hj j
    rw [if_pos hj'] at this
    have h2 := allFin6_spec this f
    simp only [Bool.or_eq_true, beq_iff_eq] at h2
    exact ⟨perms6_inj _, compatB_spec (h2.resolve_left hf)⟩
  · have := allFin3_spec hj j
    rw [if_neg (by simp [hj'])] at this
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    refine ⟨eq3_spec this.1, ?_⟩
    rcases this.2 with h2 | h2
    · exact Or.inl h2
    · right
      cases ht : t j <;> simp_all

theorem covKey_spec {recs : List GRec} {ld : Fin 3 → Bool} {cd : Fin 3 → Fin 3 → Bool} {Rn Rd : ℕ}
    {exc : (Fin 3 → Bool) → BMat → Bool} (h : covKey recs ld cd Rn Rd exc = true)
    (t : Fin 3 → Bool) (ht : ∀ j, t j ∈ tagsOf ld cd j) (s0 : Fin 6) (m : Fin 3 → Bool)
    (hc : consB (cd 0) (cd 1) (cd 2) (rootPat s0 m) = true) (he : exc t (rootPat s0 m) = false) :
    ∃ g ∈ recs, serves g ld cd t s0 Rn Rd = true := by
  unfold covKey at h
  simp only [List.all_eq_true] at h
  have h' := allFin6_spec (h _ (ht 0) _ (ht 1) _ (ht 2)) s0
  have et : ![t 0, t 1, t 2] = t := by funext j; fin_cases j <;> rfl
  rw [et] at h'
  simp only [Bool.or_eq_true, List.all_eq_true] at h'
  rcases h' with h' | h'
  · unfold cover at h'
    exact List.any_eq_true.mp h'
  · have := h' m (mem_codes3 m)
    rw [hc, he] at this
    simp at this

theorem covSlice_spec {recs : List GRec} {ld fx : Fin 3 → Bool} {base : Fin 3 → Fin 3 → Bool}
    {Rn Rd : ℕ} {exc : (Fin 3 → Fin 3 → Bool) → (Fin 3 → Bool) → BMat → Bool}
    (h : covSlice recs ld fx base Rn Rd exc = true) (d : Fin 3 → Fin 3 → Bool)
    (hd : ∀ j, fx j = true → d j = base j) : covKey recs ld d Rn Rd (exc d) = true := by
  have hm : ∀ j, d j ∈ choices fx base j := fun j => by
    unfold choices
    split_ifs with hj
    · simp [hd j hj]
    · exact mem_codes3 _
  unfold covSlice at h
  simp only [List.all_eq_true] at h
  have := h _ (hm 0) _ (hm 1) _ (hm 2)
  have ed : cd3 (d 0) (d 1) (d 2) = d := by funext j; fin_cases j <;> rfl
  rwa [ed] at this

theorem sliceOK_spec {recs : List GRec} {ld fx : Fin 3 → Bool} {base : Fin 3 → Fin 3 → Bool}
    {Rn Rd : ℕ} {exc : (Fin 3 → Fin 3 → Bool) → (Fin 3 → Bool) → BMat → Bool}
    (h : sliceOK recs ld fx base Rn Rd exc = true) :
    (∀ g ∈ recs, checkG g = true) ∧ ∀ d : Fin 3 → Fin 3 → Bool,
      (∀ j, fx j = true → d j = base j) → covKey recs ld d Rn Rd (exc d) = true := by
  simp only [sliceOK, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨h.1, covSlice_spec h.2⟩

theorem mm_le_m12 : ∀ (md : Fin 3) (t : Bool) (d : Fin 3 → Bool) (s u : Fin 3),
    (md = 2 ∨ (md = 1 ↔ t = true)) → mm md d s u ≤ m12 t d s u := by decide

/-! ### Normal form -/

/-- **Normal-form enumerations of a square**: aligned along the path, with an admissible root
pattern (the argument of `sq0_closed`). -/
theorem sq_normal {Lu Lv : Finset ℕ} {Li : Fin 2 → Finset ℕ} (hLu : Lu.card = 3)
    (hLv : Lv.card = 3) (hLi : ∀ j, (Li j).card = 3) :
    ∃ α γ0 γ1 β : Fin 3 → ℕ, Function.Injective α ∧ Function.Injective γ0 ∧
      Function.Injective γ1 ∧ Function.Injective β ∧ (∀ a, α a ∈ Lu) ∧ (∀ s, γ0 s ∈ Li 0) ∧
      (∀ s, γ1 s ∈ Li 1) ∧ (∀ b, β b ∈ Lv) ∧ (∀ s a, γ0 s = α a → a = s) ∧
      (∀ s a, γ1 s = γ0 a → a = s) ∧ (∀ s a, β s = γ1 a → a = s) ∧
      consB (codeOf α γ0) (codeOf γ0 γ1) (codeOf γ1 β) (eqPat α β) = true := by
  obtain ⟨α, hα, hαm⟩ := exists_enum hLu
  obtain ⟨γ0, hγ0, hγ0m, hγ0a⟩ := exists_aligned (hLi 0) hα
  obtain ⟨γ1, hγ1, hγ1m, hγ1a⟩ := exists_aligned (hLi 1) hγ0
  obtain ⟨β, hβ, hβm, hβa⟩ := exists_aligned hLv hγ1
  refine ⟨α, γ0, γ1, β, hα, hγ0, hγ1, hβ, hαm, hγ0m, hγ1m, hβm, hγ0a, hγ1a, hβa, ?_⟩
  set d0 := codeOf α γ0 with hd0
  set d1 := codeOf γ0 γ1 with hd1
  set d2 := codeOf γ1 β with hd2
  set Ep := eqPat α β with hEp
  have hne1 : ∀ b : Fin 3, b ≠ b + 1 := by decide
  have tE : ∀ a b, Ep a b = true ↔ α a = β b := fun a b => by simp [hEp, eqPat]
  have t0' : ∀ a, d0 a = true ↔ α a = γ0 a := fun a => by simp [hd0, codeOf]
  have t1' : ∀ a, d1 a = true ↔ γ0 a = γ1 a := fun a => by simp [hd1, codeOf]
  have t2' : ∀ a, d2 a = true ↔ γ1 a = β a := fun a => by simp [hd2, codeOf]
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

/-! ### The sides of a square in normal form -/

/-- The four enumerations of a square. -/
def zeta4 (α γ0 γ1 β : Fin 3 → ℕ) : Fin 4 → Fin 3 → ℕ := ![α, γ0, γ1, β]

theorem tbl3_eq (E : Fin 3 → ℕ → ℕ → ℝ) (α γ0 γ1 β : Fin 3 → ℕ) :
    ∀ j s u, tbl3 E α γ0 γ1 β j s u
      = E j (zeta4 α γ0 γ1 β j.castSucc s) (zeta4 α γ0 γ1 β j.succ u) := by
  intro j s u; fin_cases j <;> rfl

theorem faceSum_tbl3 {Li : Fin 2 → Finset ℕ} (hLi : ∀ j, (Li j).card = 3)
    {α γ0 γ1 β : Fin 3 → ℕ} (hγ0 : Function.Injective γ0) (hγ1 : Function.Injective γ1)
    (hγ0m : ∀ s, γ0 s ∈ Li 0) (hγ1m : ∀ s, γ1 s ∈ Li 1) (E : Fin 3 → ℕ → ℕ → ℝ) (a b : Fin 3) :
    faceSum Li (fun _ _ => 1) E (α a) (β b) = sqH (tbl3 E α γ0 γ1 β) a b := by
  rw [faceSum_two, sum_enum (hLi 0) hγ0 hγ0m]
  simp only [sum_enum (hLi 1) hγ1 hγ1m]
  rfl

/-! ### The theorem -/

/-- **A square with loaded sides `ld`, in normal form, with covering records.** Either the output is
in S((Rn / Rd) · ∏_{loaded} B j), or the square is an exception of the coverage: then the data of
its normal form are returned, with tags `t` of its unloaded sides. -/
theorem sq_loaded (Lu Lv : Finset ℕ) (Li : Fin 2 → Finset ℕ) (hLu : Lu.card = 3)
    (hLv : Lv.card = 3) (hLi : ∀ j, (Li j).card = 3) (E : Fin 3 → ℕ → ℕ → ℝ)
    (hE0 : ∀ j c d, 0 ≤ E j c d) (A : Fin 3 → ℝ) (hA : ∀ j, 0 < A j) (B : Fin 3 → ℝ)
    (hB : ∀ j, 0 ≤ B j) (ld : Fin 3 → Bool) (Rn Rd : ℕ) (hRd : 0 < Rd)
    (exc : (Fin 3 → Fin 3 → Bool) → (Fin 3 → Bool) → BMat → Bool)
    (hcov : ∀ cd : Fin 3 → Fin 3 → Bool, ∃ recs : List GRec, (∀ g ∈ recs, checkG g = true) ∧
      covKey recs ld cd Rn Rd (exc cd) = true)
    (hunl : ∀ j, ld j = false →
      Dominant (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j) ∨
        DomX (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j))
    (hld : ∀ j, ld j = true →
      HexB (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j) (B j)) :
    HexB Lu Lv (faceSum Li (fun _ _ => 1) E) (faceConst3 2 * ∏ j, A j)
        ((Rn : ℝ) / Rd * ∏ j, if ld j = true then B j else 1) ∨
      ∃ (α γ0 γ1 β : Fin 3 → ℕ) (t : Fin 3 → Bool), Function.Injective α ∧
        Function.Injective γ0 ∧ Function.Injective γ1 ∧ Function.Injective β ∧ (∀ a, α a ∈ Lu) ∧
        (∀ s, γ0 s ∈ Li 0) ∧ (∀ s, γ1 s ∈ Li 1) ∧ (∀ b, β b ∈ Lv) ∧
        (∀ s a, γ1 s = γ0 a → a = s) ∧
        exc (cd3 (codeOf α γ0) (codeOf γ0 γ1) (codeOf γ1 β)) t (eqPat α β) = true ∧
        ∀ j, ld j = false → (t j = false →
          Dominant (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j)) ∧
          ∀ s u, A j * (m12 (t j) (cd3 (codeOf α γ0) (codeOf γ0 γ1) (codeOf γ1 β) j) s u : ℝ) / 12
            ≤ tbl3 E α γ0 γ1 β j s u := by
  obtain ⟨α, γ0, γ1, β, hα, hγ0, hγ1, hβ, hαm, hγ0m, hγ1m, hβm, hγ0a, hγ1a, hβa, hcons⟩ :=
    sq_normal hLu hLv hLi
  set cd := cd3 (codeOf α γ0) (codeOf γ0 γ1) (codeOf γ1 β) with hcd
  set ζ := zeta4 α γ0 γ1 β with hζ
  -- the sides
  have sinj : ∀ j : Fin 3, Function.Injective (ζ j.castSucc) ∧ Function.Injective (ζ j.succ) := by
    intro j; fin_cases j
    exacts [⟨hα, hγ0⟩, ⟨hγ0, hγ1⟩, ⟨hγ1, hβ⟩]
  obtain ⟨l0, l1, l2, l3, l4, l5⟩ := pathList_two Lu Lv Li
  have smem : ∀ j : Fin 3, (∀ s, ζ j.castSucc s ∈ pathList Lu Lv Li j.castSucc) ∧
      (∀ s, ζ j.succ s ∈ pathList Lu Lv Li j.succ) := by
    have m0 : (∀ s, ζ (0 : Fin 3).castSucc s ∈ pathList Lu Lv Li (0 : Fin 3).castSucc) ∧
        (∀ s, ζ (0 : Fin 3).succ s ∈ pathList Lu Lv Li (0 : Fin 3).succ) :=
      ⟨fun s => by rw [l0]; exact hαm s, fun s => by rw [l1]; exact hγ0m s⟩
    have m1 : (∀ s, ζ (1 : Fin 3).castSucc s ∈ pathList Lu Lv Li (1 : Fin 3).castSucc) ∧
        (∀ s, ζ (1 : Fin 3).succ s ∈ pathList Lu Lv Li (1 : Fin 3).succ) :=
      ⟨fun s => by rw [l2]; exact hγ0m s, fun s => by rw [l3]; exact hγ1m s⟩
    have m2 : (∀ s, ζ (2 : Fin 3).castSucc s ∈ pathList Lu Lv Li (2 : Fin 3).castSucc) ∧
        (∀ s, ζ (2 : Fin 3).succ s ∈ pathList Lu Lv Li (2 : Fin 3).succ) :=
      ⟨fun s => by rw [l4]; exact hγ1m s, fun s => by rw [l5]; exact hβm s⟩
    intro j; fin_cases j
    exacts [m0, m1, m2]
  have scard : ∀ j : Fin 3, (pathList Lu Lv Li j.castSucc).card = 3 ∧
      (pathList Lu Lv Li j.succ).card = 3 := by
    have k0 : (pathList Lu Lv Li (0 : Fin 3).castSucc).card = 3 ∧
        (pathList Lu Lv Li (0 : Fin 3).succ).card = 3 := ⟨by rw [l0]; exact hLu, by rw [l1]; exact hLi 0⟩
    have k1 : (pathList Lu Lv Li (1 : Fin 3).castSucc).card = 3 ∧
        (pathList Lu Lv Li (1 : Fin 3).succ).card = 3 :=
      ⟨by rw [l2]; exact hLi 0, by rw [l3]; exact hLi 1⟩
    have k2 : (pathList Lu Lv Li (2 : Fin 3).castSucc).card = 3 ∧
        (pathList Lu Lv Li (2 : Fin 3).succ).card = 3 := ⟨by rw [l4]; exact hLi 1, by rw [l5]; exact hLv⟩
    intro j; fin_cases j
    exacts [k0, k1, k2]
  have sal : ∀ j : Fin 3, ∀ s a, ζ j.succ s = ζ j.castSucc a → a = s := by
    intro j; fin_cases j
    exacts [hγ0a, hγ1a, hβa]
  have scode : ∀ j : Fin 3, codeOf (ζ j.castSucc) (ζ j.succ) = cd j := by
    intro j; fin_cases j <;> rfl
  have stbl : ∀ j s u, tbl3 E α γ0 γ1 β j s u = E j (ζ j.castSucc s) (ζ j.succ u) :=
    tbl3_eq E α γ0 γ1 β
  -- the tags
  have htag : ∀ j, ∃ tj ∈ tagsOf ld cd j, ld j = false →
      (tj = false →
        Dominant (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j)) ∧
      ∀ s u, A j * (m12 tj (cd j) s u : ℝ) / 12 ≤ tbl3 E α γ0 γ1 β j s u := by
    intro j
    by_cases hj : ld j = true
    · exact ⟨false, by simp [tagsOf, hj], fun h => absurd hj (by simp [h])⟩
    · have hj' : ld j = false := by simpa using hj
      obtain ⟨t, ht, hD, hb⟩ := edge_tag (scard j).1 (scard j).2 (sinj j).1 (sinj j).2
        (smem j).1 (smem j).2 (sal j) (hA j).le (hE0 j) (hunl j hj')
      rw [scode j] at ht hb
      refine ⟨t, by simp [tagsOf, hj', ht], fun _ => ⟨hD, fun s u => ?_⟩⟩
      rw [stbl]; exact hb s u
  choose t ht hT using htag
  by_cases hx : exc cd t (eqPat α β) = true
  · exact Or.inr ⟨α, γ0, γ1, β, t, hα, hγ0, hγ1, hβ, hαm, hγ0m, hγ1m, hβm, hγ1a, hx,
      fun j hj => hT j hj⟩
  left
  have hx' : exc cd t (eqPat α β) = false := by simpa using hx
  obtain ⟨recs, hrec, hck⟩ := hcov cd
  refine hexB_of_idx hLu hLv hα hβ hαm hβm fun σ hσ => ?_
  obtain ⟨s0, rfl⟩ := exists_perms6 σ hσ.1
  have hEp := compat_rootPat hσ
  obtain ⟨g, hg, hsv⟩ := covKey_spec hck t ht s0 _ (by rw [← hEp]; exact hcons)
    (by rw [← hEp]; exact hx')
  obtain ⟨hgl, hgs, hgR, hgc, hgu⟩ := serves_spec hsv
  have hG0 : ∀ j s u, 0 ≤ tbl3 E α γ0 γ1 β j s u := fun j s u => by rw [stbl]; exact hE0 _ _ _
  have key := sqG_tables (hrec g hg) (tbl3 E α γ0 γ1 β) A B hA hB hG0
    (fun j hj s u => by
      have hj' : ld j = false := hgl ▸ hj
      obtain ⟨hcdj, hmd⟩ := hgu j hj'
      have h1 := (hT j hj').2 s u
      have h2 : (mm (g.md j) (g.cd j) s u : ℝ) ≤ m12 (t j) (cd j) s u := by
        rw [hcdj]; exact_mod_cast mm_le_m12 _ _ _ _ _ hmd
      have hAj := (hA j).le
      calc A j * (mm (g.md j) (g.cd j) s u : ℝ) / 12 ≤ A j * (m12 (t j) (cd j) s u : ℝ) / 12 := by
            gcongr
        _ ≤ _ := h1)
    (fun j hj f hf => by
      have hj' : ld j = true := hgl ▸ hj
      have hX := (hld j hj').idx (sinj j).1 (sinj j).2 (smem j).1 (smem j).2
      rw [eqPat_aligned (sal j), scode j] at hX
      have := hX _ (hgc j hj' f hf)
      simpa only [stbl] using this)
  rw [hgs, hgl] at key
  have hg0 : 0 < g.Rd := checkG_Rd (hrec g hg)
  have hR : (Rn : ℝ) / Rd ≤ (g.Rn : ℝ) / g.Rd := by
    rw [div_le_div_iff₀ (by exact_mod_cast hRd) (by exact_mod_cast hg0)]
    exact_mod_cast hgR
  have hB'0 : 0 ≤ ∏ j, if ld j = true then B j else 1 :=
    prod_nonneg fun j _ => by split_ifs; exacts [hB j, zero_le_one]
  have h3 : faceConst3 2 = 3 := by norm_num [faceConst3]
  rw [h3]
  have hface : ∀ k, faceSum Li (fun _ _ => 1) E (α (gp (perms6 s0) k).1) (β (gp (perms6 s0) k).2)
      = sqH (tbl3 E α γ0 γ1 β) (gp (perms6 s0) k).1 (gp (perms6 s0) k).2 := fun k =>
    faceSum_tbl3 hLi hγ0 hγ1 hγ0m hγ1m E _ _
  simp only [hface]
  refine le_trans ?_ key
  have hP : 0 ≤ (3 * ∏ j, A j) ^ 6 := by
    have : 0 ≤ ∏ j, A j := prod_nonneg fun j _ => (hA j).le
    positivity
  calc (Rn : ℝ) / Rd * (∏ j, if ld j = true then B j else 1) * (3 * ∏ j, A j) ^ 6
      ≤ (g.Rn : ℝ) / g.Rd * (∏ j, if ld j = true then B j else 1) * (3 * ∏ j, A j) ^ 6 := by
        gcongr
    _ = _ := rfl

end Outerplanar.Full
