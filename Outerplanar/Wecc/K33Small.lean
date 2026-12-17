/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.K33Label

/-!
# Certificates for the one-vertex inequality

For a fixed `k` the one-vertex inequality `OVL k l` of a unit structure follows from one AM–GM
system: for every label triple `t` a probability vector `v t / D` on the colours allowed by `t`,
with all column sums of `Σ_t om t • v t` equal, and with enough entropy. With integer `v` the
entropy condition is an inequality between two natural numbers, so the whole certificate is
checked by kernel evaluation (`Cert.check`), without logarithms.

* `Cert.sound` — a checked certificate proves `OVL k l`;
* `OVL_of_full` — structures with free colours reduce to structures with exactly `k` colours (a
  free colour turns a unit `E` into `S`, or `Bf` into `Bef`);
* `gen`, `exists_mem_gen` — the list of all unit structures with `k` rows, up to order;
* `OVL_of_certs` — a checked list of certificates covering `gen` proves `OVL k l` for all `l`.

The lists for `k = 4` and `k = 5` are in `Outerplanar/Wecc/K33Certs.lean`.

## Provenance

`ai_research_notes/k24free/FABLE_R19B_K33.md`, §3.4 (certificates for `k = 4, 5`), refereed in
`ai_research_notes/k24free/REFEREE_R19B.md`, §3 (2026-12 AI research collaboration on this
repository). The integer form of the certificates is new here.

Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.ThreeRoot

open Finset

/-! ### Bounded loops -/

/-- `Σ_{i < n} f i`. -/
def sumN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumN f n + f n

/-- `∏_{i < n} f i`. -/
def prodN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => prodN f n * f n

/-- `f i` for all `i < n`. -/
def allN (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => allN f n && f n

theorem sumN_eq (f : ℕ → ℕ) : ∀ n, sumN f n = ∑ i : Fin n, f i
  | 0 => rfl
  | n + 1 => by rw [sumN, sumN_eq f n, Fin.sum_univ_castSucc]; rfl

theorem prodN_eq (f : ℕ → ℕ) : ∀ n, prodN f n = ∏ i : Fin n, f i
  | 0 => rfl
  | n + 1 => by rw [prodN, prodN_eq f n, Fin.prod_univ_castSucc]; rfl

theorem allN_iff (f : ℕ → Bool) : ∀ n, allN f n = true ↔ ∀ i < n, f i = true
  | 0 => by simp [allN]
  | n + 1 => by
    rw [allN, Bool.and_eq_true, allN_iff f n]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      exacts [h1 i h, h2]
    · exact fun h => ⟨fun i hi => h i (by omega), h n (by omega)⟩

/-! ### The numeric structure of a list of units -/

/-- The bit mask of the colours forbidden by row number `a` in position `i`. -/
def rmask : List U → Fin 3 → ℕ → ℕ
  | [], _, _ => 0
  | u :: l, i, a => if a < u.rows then u.mask i a else rmask l i (a - u.rows) <<< u.cols

/-- Number the rows. -/
def nR : ∀ l : List U, Rows l → ℕ
  | [], a => Fin.elim0 a
  | _ :: _, .inl a => a
  | u :: l, .inr a => u.rows + nR l a

/-- Number the colours. -/
def nC : ∀ l : List U, Cols l → ℕ
  | [], a => Fin.elim0 a
  | _ :: _, .inl a => a
  | u :: l, .inr a => u.cols + nC l a

theorem nR_lt : ∀ (l : List U) (a : Rows l), nR l a < nrows l
  | [], a => Fin.elim0 a
  | u :: l, .inl a => by
    have := a.2
    simp only [nR, nrows, List.map_cons, List.sum_cons]; omega
  | u :: l, .inr a => by
    have := nR_lt l a
    simp only [nR, nrows, List.map_cons, List.sum_cons] at this ⊢; omega

theorem nC_lt : ∀ (l : List U) (a : Cols l), nC l a < ncols l
  | [], a => Fin.elim0 a
  | u :: l, .inl a => by
    have := a.2
    simp only [nC, ncols, List.map_cons, List.sum_cons]; omega
  | u :: l, .inr a => by
    have := nC_lt l a
    simp only [nC, ncols, List.map_cons, List.sum_cons] at this ⊢; omega

theorem nR_inj : ∀ (l : List U) (a b : Rows l), nR l a = nR l b → a = b
  | [], a, _, _ => Fin.elim0 a
  | u :: l, .inl a, .inl b, h => by rw [Fin.ext h]
  | u :: l, .inl a, .inr b, h => by
    have := a.2
    simp only [nR] at h; omega
  | u :: l, .inr a, .inl b, h => by
    have := b.2
    simp only [nR] at h; omega
  | u :: l, .inr a, .inr b, h => by rw [nR_inj l a b (by simp only [nR] at h; omega)]

theorem nC_inj : ∀ (l : List U) (a b : Cols l), nC l a = nC l b → a = b
  | [], a, _, _ => Fin.elim0 a
  | u :: l, .inl a, .inl b, h => by rw [Fin.ext h]
  | u :: l, .inl a, .inr b, h => by
    have := a.2
    simp only [nC] at h; omega
  | u :: l, .inr a, .inl b, h => by
    have := b.2
    simp only [nC] at h; omega
  | u :: l, .inr a, .inr b, h => by rw [nC_inj l a b (by simp only [nC] at h; omega)]

theorem hit_rmask (i : Fin 3) : ∀ (l : List U) (a : Rows l) (c : Cols l), hit l i a c →
    (rmask l i (nR l a)).testBit (nC l c) = true
  | [], a, _, _ => Fin.elim0 a
  | u :: l, .inl a, .inl c, h => by
    simp only [rmask, nR, nC, a.2, ite_true]; exact h
  | u :: l, .inr a, .inr c, h => by
    have ih := hit_rmask i l a c h
    have e : rmask (u :: l) i (u.rows + nR l a) = rmask l i (nR l a) <<< u.cols := by
      simp [rmask]
    change (rmask (u :: l) i (u.rows + nR l a)).testBit (u.cols + nC l c) = true
    rw [e, Nat.testBit_shiftLeft]
    simp [ih]

/-! ### Certificates -/

/-- A certificate: the units, the denominator `D`, the packed row masks of the three positions
(`k` bits per row), and the packed table of the vectors (`8` bits per entry, indexed by the mask
of the forbidden colours and the colour). -/
structure Cert where
  l : List U
  D : ℕ
  R0 : ℕ
  R1 : ℕ
  R2 : ℕ
  tb : ℕ

namespace Cert

/-- Row `a` of a packed list of row masks. -/
def row (k R a : ℕ) : ℕ := (R >>> (k * a)) % 2 ^ k

/-- The mask of the colours forbidden by a triple. -/
def fm (C : Cert) (k a b c : ℕ) : ℕ := row k C.R0 a ||| row k C.R1 b ||| row k C.R2 c

/-- The table entry of the mask `m` and the colour `y`. -/
def val (C : Cert) (k m y : ℕ) : ℕ := (C.tb >>> (8 * (k * m + y))) % 256

/-- The packed rows are those of the list of units. -/
def okRows (C : Cert) (k : ℕ) : Bool :=
  allN (fun a => row k C.R0 a == rmask C.l 0 a && row k C.R1 a == rmask C.l 1 a
    && row k C.R2 a == rmask C.l 2 a) k

/-- The vectors are supported on the allowed colours and have sum `D`. -/
def okVec (C : Cert) (k : ℕ) : Bool :=
  allN (fun a => allN (fun b => allN (fun c =>
    allN (fun y => C.val k (C.fm k a b c) y == 0 || !(C.fm k a b c).testBit y) k
      && sumN (C.val k (C.fm k a b c)) k == C.D) k) k) k

/-- The total weight. -/
def tot (k : ℕ) : ℕ := sumN (fun a => sumN (fun b => sumN (fun c => mm k a b c ^ 3) k) k) k

/-- The column sums are equal. -/
def okCol (C : Cert) (k : ℕ) : Bool :=
  allN (fun y => k * sumN (fun a => sumN (fun b => sumN (fun c =>
    mm k a b c ^ 3 * C.val k (C.fm k a b c) y) k) k) k == C.D * tot k) k

/-- The entropy condition. -/
def okEnt (C : Cert) (k : ℕ) : Bool :=
  (prodN (fun a => prodN (fun b => prodN (fun c => mm k a b c ^ (C.D * mm k a b c ^ 3) *
    prodN (fun y => C.val k (C.fm k a b c) y ^ (mm k a b c ^ 3 * C.val k (C.fm k a b c) y)) k)
      k) k) k).ble (C.D ^ (C.D * tot k))

/-- The whole check. -/
def check (C : Cert) (k : ℕ) : Bool :=
  Nat.blt 0 C.D && (C.okRows k && (C.okVec k && (C.okCol k && C.okEnt k)))

end Cert

section Sound

variable {k : ℕ}

theorem mm_val (a b c : Fin k) : mm k (a : ℕ) b c = mm k a b c :=
  mm_map k Fin.val_injective a b c

theorem tot_eq : (Cert.tot k : ℝ) = PP k (Fin k) := by
  unfold Cert.tot PP om
  simp only [sumN_eq, Fintype.sum_prod_type, mm_val]
  push_cast
  rfl

/-- The abstract form of the certificate argument. -/
theorem OV_of_system (hk : 4 ≤ k) {h : Fin 3 → Fin k → Fin k → Prop} {D : ℕ} (hD : 0 < D)
    (v : Fin k × Fin k × Fin k → Fin k → ℕ) (h1 : ∀ t y, Hit h t y → v t y = 0)
    (h2 : ∀ t, ∑ y, v t y = D)
    (h3 : ∀ y, (k : ℝ) * ∑ t, om k t * v t y = D * PP k (Fin k))
    (h4 : ∑ t : Fin k × Fin k × Fin k, (D * (om k t * Real.log (mm k t.1 t.2.1 t.2.2))
      + ∑ y, om k t * (v t y * Real.log (v t y))) ≤ D * (PP k (Fin k) * Real.log D)) :
    OV k h := by
  classical
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hkr : (0 : ℝ) < k := by positivity
  have hne : ∀ t, ∃ y, ¬ Hit h t y := by
    intro t
    by_contra hcon
    push Not at hcon
    have := h2 t
    rw [Finset.sum_eq_zero fun y _ => h1 t y (hcon y)] at this
    omega
  refine ⟨hne, fun w hw => ?_⟩
  have hone : ∀ t, ∑ y, (v t y : ℝ) * Real.log (w y) + D * Real.log D
      - ∑ y, (v t y : ℝ) * Real.log (v t y) ≤ D * Real.log (allow h w t) := by
    intro t
    have hsum : ∑ y, (v t y : ℝ) = D := by exact_mod_cast h2 t
    have hg := gibbs univ (fun y => (v t y : ℝ) / D) (fun y => if Hit h t y then 0 else w y)
      (fun y _ => by positivity) (by rw [← Finset.sum_div, hsum, div_self hDr.ne'])
      (fun y _ hy => by
        by_cases hh : Hit h t y
        · rw [h1 t y hh] at hy; simp at hy
        · rw [ite_eq_right hh]; exact hw y)
      (fun y _ => by split_ifs; exacts [le_rfl, (hw y).le])
    have e : ∀ y ∈ univ, (v t y : ℝ) / D * Real.log ((if Hit h t y then 0 else w y)
        / ((v t y : ℝ) / D)) = ((v t y : ℝ) * Real.log (w y) + v t y * Real.log D
          - v t y * Real.log (v t y)) / D := by
      intro y _
      rcases Nat.eq_zero_or_pos (v t y) with h0 | h0
      · simp [h0]
      · have hv : (0 : ℝ) < v t y := by exact_mod_cast h0
        have hh : ¬ Hit h t y := fun hh => by rw [h1 t y hh] at h0; omega
        rw [ite_eq_right hh, Real.log_div (hw y).ne' (div_pos hv hDr).ne',
          Real.log_div hv.ne' hDr.ne']
        ring
    rw [Finset.sum_congr rfl e, ← Finset.sum_div, div_le_iff₀ hDr, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.sum_mul, hsum] at hg
    have : allow h w t = ∑ y, if Hit h t y then 0 else w y := rfl
    rw [this]
    linarith
  have hall := Finset.sum_le_sum fun t (_ : t ∈ univ) =>
    mul_le_mul_of_nonneg_left (hone t) (om_nonneg k t)
  have e1 : ∑ t, om k t * ∑ y, (v t y : ℝ) * Real.log (w y)
      = D * (PP k (Fin k) / k * ∑ y, Real.log (w y)) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have := h3 y
    have h5 : ∑ t, om k t * (v t y : ℝ) = D * PP k (Fin k) / k := by
      rw [← this]; field_simp
    calc ∑ t, om k t * ((v t y : ℝ) * Real.log (w y))
        = (∑ t, om k t * (v t y : ℝ)) * Real.log (w y) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun t _ => by ring
      _ = _ := by rw [h5]; ring
  have e2 : ∑ t : Fin k × Fin k × Fin k, om k t * (D * Real.log D)
      = D * (PP k (Fin k) * Real.log D) := by
    rw [← Finset.sum_mul]; unfold PP; ring
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hall
  rw [e1, e2] at hall
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h4
  have e3 : ∑ t, om k t * ∑ y, (v t y : ℝ) * Real.log (v t y)
      = ∑ t, ∑ y, om k t * ((v t y : ℝ) * Real.log (v t y)) :=
    Finset.sum_congr rfl fun t _ => Finset.mul_sum _ _ _
  have e4 : ∑ t, om k t * (D * Real.log (allow h w t))
      = D * ∑ t, om k t * Real.log (allow h w t) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [e3, e4] at hall
  refine le_of_mul_le_mul_left ?_ hDr
  rw [mul_add]
  linarith

/-- **A checked certificate proves the one-vertex inequality.** -/
theorem Cert.sound (hk : 4 ≤ k) (C : Cert) (hr : nrows C.l = k) (hc : ncols C.l = k)
    (hC : C.check k = true) : OVL k C.l := by
  classical
  simp only [Cert.check, Bool.and_eq_true] at hC
  obtain ⟨hD, hR, hV, hCol, hE⟩ := hC
  have hD : 0 < C.D := by simpa [Nat.blt_eq] using hD
  simp only [Cert.okRows, allN_iff, Bool.and_eq_true, beq_iff_eq] at hR
  simp only [Cert.okVec, allN_iff, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
    Bool.not_eq_true'] at hV
  simp only [Cert.okCol, allN_iff, beq_iff_eq] at hCol
  have hE := Nat.le_of_ble_eq_true hE
  set R : Fin 3 → ℕ := fun i => match i with | 0 => C.R0 | 1 => C.R1 | 2 => C.R2 with hRdef
  set v : Fin k × Fin k × Fin k → Fin k → ℕ :=
    fun t y => C.val k (C.fm k t.1 t.2.1 t.2.2) y with hv
  have hov : OV k (fun i (a y : Fin k) => (Cert.row k (R i) a).testBit y = true) := by
    refine OV_of_system hk hD v ?_ ?_ ?_ ?_
    · intro t y hh
      rcases (hV t.1 t.1.2 t.2.1 t.2.1.2 t.2.2 t.2.2.2).1 y y.2 with h | h
      · exact h
      · exfalso
        simp only [Cert.fm, Nat.testBit_or, Bool.or_eq_false_iff] at h
        rcases hh with hh | hh | hh
        · rw [h.1.1] at hh; exact Bool.noConfusion hh
        · rw [h.1.2] at hh; exact Bool.noConfusion hh
        · rw [h.2] at hh; exact Bool.noConfusion hh
    · intro t
      have := (hV t.1 t.1.2 t.2.1 t.2.1.2 t.2.2 t.2.2.2).2
      rw [sumN_eq] at this
      exact this
    · intro y
      have := hCol y y.2
      rw [← tot_eq]
      have h' : ((k * sumN (fun a => sumN (fun b => sumN (fun c =>
          mm k a b c ^ 3 * C.val k (C.fm k a b c) y) k) k) k : ℕ) : ℝ) = (C.D * Cert.tot k : ℕ) := by
        rw [this]
      simp only [sumN_eq, mm_val] at h'
      push_cast at h'
      rw [← h']
      simp only [Fintype.sum_prod_type, om, hv]
    · have hlog := Real.log_le_log (by
        have : 0 < prodN (fun a => prodN (fun b => prodN (fun c =>
          mm k a b c ^ (C.D * mm k a b c ^ 3) * prodN (fun y => C.val k (C.fm k a b c) y ^
            (mm k a b c ^ 3 * C.val k (C.fm k a b c) y)) k) k) k) k := by
          simp only [prodN_eq]
          refine Finset.prod_pos fun a _ => Finset.prod_pos fun b _ => Finset.prod_pos fun c _ =>
            Nat.mul_pos (Nat.pow_pos (mm_pos hk _ _ _)) (Finset.prod_pos fun y _ => ?_)
          rcases Nat.eq_zero_or_pos (C.val k (C.fm k a b c) y) with h0 | h0
          · rw [h0]; simp
          · exact Nat.pow_pos h0
        exact_mod_cast this : (0 : ℝ) < _) (Nat.cast_le (α := ℝ).mpr hE)
      simp only [prodN_eq, mm_val] at hlog
      push_cast at hlog
      have hpow : ∀ n m : ℕ, (n : ℝ) ^ (m * n) ≠ 0 := by
        intro n m
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · subst h0; simp
        · have : (0 : ℝ) < n := by exact_mod_cast h0
          positivity
      have hmm : ∀ a b c : Fin k, (mm k a b c : ℝ) ≠ 0 := fun a b c => by
        exact_mod_cast (mm_pos hk a b c).ne'
      have hin : ∀ a b c : Fin k, ((mm k a b c : ℝ) ^ (C.D * mm k a b c ^ 3) * ∏ y : Fin k,
          (C.val k (C.fm k a b c) y : ℝ) ^ (mm k a b c ^ 3 * C.val k (C.fm k a b c) y)) ≠ 0 :=
        fun a b c => mul_ne_zero (pow_ne_zero _ (hmm a b c))
          (Finset.prod_ne_zero_iff.mpr fun y _ => hpow _ _)
      rw [Real.log_prod fun a _ => Finset.prod_ne_zero_iff.mpr fun b _ =>
        Finset.prod_ne_zero_iff.mpr fun c _ => hin a b c, Real.log_pow] at hlog
      have hterm : ∀ a b c : Fin k, Real.log ((mm k a b c : ℝ) ^ (C.D * mm k a b c ^ 3) *
          ∏ y : Fin k, (C.val k (C.fm k a b c) y : ℝ) ^
            (mm k a b c ^ 3 * C.val k (C.fm k a b c) y))
          = C.D * (om k (a, b, c) * Real.log (mm k a b c)) + ∑ y, om k (a, b, c) *
            (v (a, b, c) y * Real.log (v (a, b, c) y)) := by
        intro a b c
        rw [Real.log_mul (pow_ne_zero _ (hmm a b c))
          (Finset.prod_ne_zero_iff.mpr fun y _ => hpow _ _), Real.log_pow,
          Real.log_prod fun y _ => hpow _ _]
        congr 1
        · simp only [om]; push_cast; ring
        · refine Finset.sum_congr rfl fun y _ => ?_
          rw [Real.log_pow]
          simp only [om, hv]; push_cast; ring
      rw [← tot_eq]
      simp only [Fintype.sum_prod_type]
      push_cast at hlog
      rw [← mul_assoc]
      refine le_trans (le_of_eq ?_) hlog
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Real.log_prod fun b _ => Finset.prod_ne_zero_iff.mpr fun c _ => hin a b c]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Real.log_prod fun c _ => hin a b c]
      exact Finset.sum_congr rfl fun c _ => (hterm a b c).symm
  intro F _ hF
  have hF0 : IsEmpty F := Fintype.card_eq_zero_iff.mp (by omega)
  let fR : Rows C.l → Fin k := fun a => ⟨nR C.l a, hr ▸ nR_lt C.l a⟩
  have bR : Function.Bijective fR := by
    rw [Fintype.bijective_iff_injective_and_card, card_Rows, hr, Fintype.card_fin]
    exact ⟨fun a b h => nR_inj _ _ _ (Fin.mk.inj h), rfl⟩
  let fC : Cols C.l ⊕ F → Fin k := Sum.elim (fun c => ⟨nC C.l c, hc ▸ nC_lt C.l c⟩)
    (fun f => hF0.elim f)
  have bC : Function.Bijective fC := by
    rw [Fintype.bijective_iff_injective_and_card, Fintype.card_sum, card_Cols, hF,
      Fintype.card_fin]
    refine ⟨?_, rfl⟩
    rintro (a | a) (b | b) h
    · rw [nC_inj _ _ _ (Fin.mk.inj h)]
    · exact hF0.elim b
    · exact hF0.elim a
    · exact hF0.elim a
  refine hov.mono (Equiv.ofBijective fR bR) (Equiv.ofBijective fC bC) ?_
  rintro i a (y | y) hh
  · have key := hit_rmask i C.l a y hh
    have hrow := hR (nR C.l a) (fR a).2
    change (Cert.row k (R i) (nR C.l a)).testBit (nC C.l y) = true
    have : Cert.row k (R i) (nR C.l a) = rmask C.l i (nR C.l a) := by
      fin_cases i
      exacts [hrow.1.1, hrow.1.2, hrow.2]
    rw [this]; exact key
  · exact hF0.elim y

end Sound

/-! ### Structures without free colours suffice -/

/-- `l'` contains a copy of `l`. -/
def SIso (l l' : List U) : Prop :=
  ∃ (eR : Rows l ≃ Rows l') (eC : Cols l ≃ Cols l'),
    ∀ i a c, hit l i a c → hit l' i (eR a) (eC c)

theorem SIso.of_perm {l l' : List U} (h : l.Perm l') : SIso l l' := by
  induction h with
  | nil => exact ⟨Equiv.refl _, Equiv.refl _, fun _ _ _ h => h⟩
  | @cons u l l' _ ih =>
    obtain ⟨eR, eC, hh⟩ := ih
    refine ⟨(Equiv.refl (Fin u.rows)).sumCongr eR, (Equiv.refl (Fin u.cols)).sumCongr eC, ?_⟩
    rintro i (a | a) (c | c) h
    exacts [h, h, h, hh i a c h]
  | swap u v l =>
    refine ⟨(Equiv.sumAssoc (Fin v.rows) (Fin u.rows) (Rows l)).symm.trans
      (((Equiv.sumComm (Fin v.rows) (Fin u.rows)).sumCongr (Equiv.refl _)).trans
        (Equiv.sumAssoc (Fin u.rows) (Fin v.rows) (Rows l))),
      (Equiv.sumAssoc (Fin v.cols) (Fin u.cols) (Cols l)).symm.trans
      (((Equiv.sumComm (Fin v.cols) (Fin u.cols)).sumCongr (Equiv.refl _)).trans
        (Equiv.sumAssoc (Fin u.cols) (Fin v.cols) (Cols l))), ?_⟩
    rintro i (a | a | a) (c | c | c) h
    all_goals exact h
  | trans _ _ ih1 ih2 =>
    obtain ⟨eR, eC, hh⟩ := ih1
    obtain ⟨eR', eC', hh'⟩ := ih2
    exact ⟨eR.trans eR', eC.trans eC', fun i a c h => hh' _ _ _ (hh i a c h)⟩

theorem OVL.of_siso {k : ℕ} {l l' : List U} (hs : SIso l l') (h : OVL k l') : OVL k l := by
  classical
  obtain ⟨eR, eC, hh⟩ := hs
  intro F _ hF
  have hc : ncols l = ncols l' := by rw [← card_Cols, ← card_Cols, Fintype.card_congr eC]
  refine (h F (hc ▸ hF)).mono eR (eC.sumCongr (Equiv.refl F)) ?_
  rintro i a (c | c) h0
  · exact hh i a c h0
  · exact h0.elim

/-- A free colour may be absorbed by a unit. -/
theorem OVL.fill {k : ℕ} {u v : U} {l : List U} (hr : u.rows = v.rows)
    (σ : Fin u.cols ⊕ Fin 1 ≃ Fin v.cols)
    (hσ : ∀ i (a : Fin u.rows) (c : Fin u.cols), (u.mask i a).testBit c = true →
      (v.mask i a).testBit (σ (.inl c)) = true)
    (hlt : ncols (u :: l) < k) (h : OVL k (v :: l)) : OVL k (u :: l) := by
  classical
  intro F _ hF
  have hvc : v.cols = u.cols + 1 := by
    have := Fintype.card_congr σ
    simp at this; omega
  have hnc : ncols (v :: l) = ncols (u :: l) + 1 := by
    simp [ncols, hvc]; omega
  have eF : F ≃ Fin 1 ⊕ Fin (Fintype.card F - 1) := Fintype.equivOfCardEq (by simp; omega)
  let f : (Fin u.cols ⊕ Cols l) ⊕ F → (Fin v.cols ⊕ Cols l) ⊕ Fin (Fintype.card F - 1)
    | .inl (.inl c) => .inl (.inl (σ (.inl c)))
    | .inl (.inr c) => .inl (.inr c)
    | .inr z => match eF z with
      | .inl o => .inl (.inl (σ (.inr o)))
      | .inr z' => .inr z'
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · rintro ((a | a) | a) ((b | b) | b) hab
      · simp only [f, Sum.inl.injEq, EmbeddingLike.apply_eq_iff_eq] at hab; rw [hab]
      · simp [f] at hab
      · rcases hb : eF b with o | o <;> simp [f, hb] at hab
      · simp [f] at hab
      · simp only [f, Sum.inl.injEq, Sum.inr.injEq] at hab; rw [hab]
      · rcases hb : eF b with o | o <;> simp [f, hb] at hab
      · rcases hb : eF a with o | o <;> simp [f, hb] at hab
      · rcases hb : eF a with o | o <;> simp [f, hb] at hab
      · refine congrArg Sum.inr (eF.injective ?_)
        rcases ha : eF a with o | o <;> rcases hb : eF b with o' | o' <;> simp [f, ha, hb] at hab ⊢
        · exact Subsingleton.elim _ _
        · exact hab
    · simp only [Fintype.card_sum, Fintype.card_fin]; omega
  refine (h (Fin (Fintype.card F - 1)) (by rw [Fintype.card_fin]; omega)).mono
    ((finCongr hr).sumCongr (Equiv.refl (Rows l))) (Equiv.ofBijective f hf) ?_
  rintro i (a | a) ((c | c) | c) h0
  · exact hσ i a c h0
  · exact h0.elim
  · exact h0.elim
  · exact h0.elim
  · exact h0
  · exact h0.elim

/-- It is enough to treat the unit structures with exactly `k` colours. -/
theorem OVL_of_full {k : ℕ} (h : ∀ l, nrows l = k → ncols l = k → OVL k l) :
    ∀ l, nrows l = k → OVL k l := by
  classical
  have key : ∀ (d : ℕ) (l : List U), k - ncols l = d → nrows l = k → OVL k l := by
    intro d
    induction d with
    | zero =>
      intro l hd hl
      rcases Nat.lt_or_ge k (ncols l) with hlt | hge
      · intro F _ hF; omega
      · exact h l hl (by omega)
    | succ d ih =>
      intro l hd hl
      obtain ⟨u, hu, huc⟩ : ∃ u ∈ l, u.cols < u.rows := by
        by_contra hcon
        push Not at hcon
        have := List.sum_le_sum hcon
        unfold nrows at hl; unfold ncols at hd; omega
      have hp := List.perm_cons_erase hu
      have e1 : nrows l = u.rows + nrows (l.erase u) := by
        have := (hp.map U.rows).sum_eq
        simpa [nrows] using this
      have e2 : ncols l = u.cols + ncols (l.erase u) := by
        have := (hp.map U.cols).sum_eq
        simpa [ncols] using this
      have e3 : ∀ v, ncols (v :: l.erase u) = v.cols + ncols (l.erase u) := fun v => by simp [ncols]
      have e4 : ∀ v, nrows (v :: l.erase u) = v.rows + nrows (l.erase u) := fun v => by simp [nrows]
      refine OVL.of_siso (SIso.of_perm hp) ?_
      cases u
      case E =>
        refine OVL.fill (v := .S) rfl (Equiv.emptySum (Fin 0) (Fin 1)) (fun _ _ c => Fin.elim0 c)
          (by rw [e3]; omega) (ih _ ?_ ?_)
        · rw [e3]; simp only [U.cols] at e2 ⊢; omega
        · rw [e4]; simp only [U.rows] at e1 ⊢; omega
      case Bf =>
        refine OVL.fill (v := .Bef) rfl
          ((Equiv.sumComm (Fin 1) (Fin 1)).trans finSumFinEquiv) (by decide)
          (by rw [e3]; omega) (ih _ ?_ ?_)
        · rw [e3]; simp only [U.cols] at e2 ⊢; omega
        · rw [e4]; simp only [U.rows] at e1 ⊢; omega
      all_goals simp [U.rows, U.cols] at huc
  exact fun l hl => key _ l rfl hl

/-! ### Enumeration up to order -/

/-- The lists of units over the alphabet, in alphabetical order, with `r` rows. -/
def gen : List U → ℕ → List (List U)
  | [], r => if r = 0 then [[]] else []
  | u :: A, r => (List.range (r + 1)).flatMap fun j =>
      if j * u.rows ≤ r then (gen A (r - j * u.rows)).map (List.replicate j u ++ ·) else []

theorem exists_mem_gen : ∀ (A : List U) (l : List U), (∀ u ∈ l, u ∈ A) →
    ∃ l' ∈ gen A (nrows l), l.Perm l'
  | [], l, h => by
    have : l = [] := List.eq_nil_iff_forall_not_mem.mpr fun u hu => by simpa using h u hu
    subst this
    exact ⟨[], by simp [gen, nrows], List.Perm.refl _⟩
  | u :: A, l, h => by
    set m := l.filter (fun v => !(v == u)) with hm
    have hp : l.Perm (List.replicate (l.count u) u ++ m) := by
      have := (List.filter_append_perm (fun v => v == u) l).symm
      rwa [List.filter_beq] at this
    obtain ⟨l', hl', hp'⟩ := exists_mem_gen A m fun v hv => by
      simp only [hm, List.mem_filter, Bool.not_eq_true', beq_eq_false_iff_ne] at hv
      rcases List.mem_cons.mp (h v hv.1) with h1 | h1
      exacts [absurd h1 hv.2, h1]
    have hr : nrows l = l.count u * u.rows + nrows m := by
      have := (hp.map U.rows).sum_eq
      simpa [nrows] using this
    refine ⟨List.replicate (l.count u) u ++ l', ?_, hp.trans (hp'.append_left _)⟩
    have h1 : 1 ≤ u.rows := by cases u <;> simp [U.rows]
    have h2 : l.count u ≤ l.count u * u.rows := Nat.le_mul_of_pos_right _ h1
    rw [gen, List.mem_flatMap]
    refine ⟨l.count u, List.mem_range.mpr (by omega), ?_⟩
    rw [ite_eq_left (by omega), List.mem_map]
    exact ⟨l', by rwa [hr, Nat.add_sub_cancel_left], rfl⟩

/-- All units. -/
def allU : List U := [.E, .S, .P0, .P1, .P2, .T, .Bf, .Bef, .Bfg, .Befg]

/-- The certificates cover every unit structure with `k` rows and `k` colours. -/
def covers (k : ℕ) (cs : List (List U)) : Bool :=
  (gen allU k).all fun l => !(ncols l == k) || cs.contains l

/-- **Checked certificates covering all unit structures prove the one-vertex inequality.** -/
theorem OVL_of_certs {k : ℕ} (hk : 4 ≤ k) (cs : List Cert)
    (hc : covers k (cs.map Cert.l) = true) (hcs : ∀ C ∈ cs, C.check k = true) :
    ∀ l, nrows l = k → OVL k l := by
  refine OVL_of_full fun l hl hlc => ?_
  obtain ⟨l', hl', hp⟩ := exists_mem_gen allU l fun u _ => by cases u <;> simp [allU]
  rw [hl] at hl'
  have hc' : ncols l' = k := by rw [← hlc]; exact ((hp.map U.cols).sum_eq).symm
  have hr' : nrows l' = k := by rw [← hl]; exact ((hp.map U.rows).sum_eq).symm
  refine OVL.of_siso (SIso.of_perm hp) ?_
  have := (List.all_eq_true.mp hc) l' hl'
  simp only [hc', beq_self_eq_true, Bool.not_true, Bool.false_or, List.contains_iff_mem,
    List.mem_map] at this
  obtain ⟨C, hC, rfl⟩ := this
  exact C.sound hk hr' hc' (hcs C hC)

end Outerplanar.Wecc.ThreeRoot
