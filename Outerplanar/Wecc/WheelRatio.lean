/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.WheelStrip

/-!
# The ratios of the rim strips of a wheel (Lemma R)

Given the hub colour, rim strip `i` acts on the `n = k - 1` other colours by the matrix
`A_i J + ε_i I`, `ε_i = D_i - A_i = ±1`. Such matrices form a commutative monoid (`JIp n`):
`(a J + d I)(a' J + d' I) = (n a a' + a d' + a' d) J + d d' I`.

* `JIp`, `JIp.val` — the pairs `(a, d)` and their matrix entries;
* `sum_val_mul` — the matrix product;
* `cyc_sum` — the sum over the colourings of a cycle of the product of the entries is
  `n (a + d)` for the product `a J + d I` of all the factors (a trace);
* `sum_cCols_star` — the constant colourings of the spokes: a hub colour `b` and rim colours
  `≠ b`;
* `coreEq_wheel`, `coreNe_wheel` — the masses of equal and unequal ends of rim strip `j`, in
  terms of the product `a_j J + d_j I` of the other strips;
* `wheelRatio` — **Lemma R**: `s_j = ρ (1 + d_j / a_j) ∈ [ρ (1 - ε₀), ρ (1 + ε₀)]` for `q ≥ 3`.

## Provenance

`ai_research_notes/k24free/FABLE_WHEELS.md`, §5.1 (Lemma R), used in
`ai_research_notes/k24free/FABLE_CHAINS.md`, §5 (Theorem W★); refereed in
`ai_research_notes/k24free/REFEREE_WHEELS.md` and `ai_research_notes/k24free/REFEREE_CHAINS.md`,
§3.3 and §5 (2026-12 AI research collaboration on this repository).

Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc

open Finset

/-- The matrix `a J + d I` on an `n`-set. -/
@[ext] structure JIp (n : ℝ) where
  /-- the coefficient of `J` -/
  a : ℝ
  /-- the coefficient of `I` -/
  d : ℝ

instance (n : ℝ) : Mul (JIp n) := ⟨fun x y => ⟨n * x.a * y.a + x.a * y.d + y.a * x.d, x.d * y.d⟩⟩

instance (n : ℝ) : One (JIp n) := ⟨⟨0, 1⟩⟩

theorem JIp.mul_a {n : ℝ} (x y : JIp n) : (x * y).a = n * x.a * y.a + x.a * y.d + y.a * x.d :=
  rfl

theorem JIp.mul_d {n : ℝ} (x y : JIp n) : (x * y).d = x.d * y.d := rfl

theorem JIp.one_a {n : ℝ} : (1 : JIp n).a = 0 := rfl

theorem JIp.one_d {n : ℝ} : (1 : JIp n).d = 1 := rfl

instance (n : ℝ) : CommMonoid (JIp n) :=
  { mul := (· * ·), one := 1
    mul_assoc := fun x y z => by ext <;> simp only [JIp.mul_a, JIp.mul_d] <;> ring
    one_mul := fun x => by
      ext <;> simp only [JIp.mul_a, JIp.mul_d, JIp.one_a, JIp.one_d] <;> ring
    mul_one := fun x => by
      ext <;> simp only [JIp.mul_a, JIp.mul_d, JIp.one_a, JIp.one_d] <;> ring
    mul_comm := fun x y => by ext <;> simp only [JIp.mul_a, JIp.mul_d] <;> ring }

/-- The entry `(c, e)` of `a J + d I`. -/
def JIp.val {n : ℝ} (x : JIp n) (c e : ℕ) : ℝ := x.a + if c = e then x.d else 0

theorem sum_val_mul {n : ℕ} {X : Finset ℕ} (hX : X.card = n) (x y : JIp (n : ℝ)) {c e : ℕ}
    (hc : c ∈ X) (he : e ∈ X) :
    ∑ z ∈ X, x.val c z * y.val z e = (x * y).val c e := by
  unfold JIp.val
  have h1 : ∀ z ∈ X, (x.a + if c = z then x.d else 0) * (y.a + if z = e then y.d else 0)
      = x.a * y.a + (if z = e then x.a * y.d else 0) + (if c = z then y.a * x.d else 0)
        + (if c = z then (if z = e then x.d * y.d else 0) else 0) := by
    intro z _
    split_ifs <;> ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_eq' X e, Finset.sum_ite_eq X c,
    Finset.sum_ite_eq X c, ite_eq_left he, ite_eq_left hc, ite_eq_left hc, hX, nsmul_eq_mul,
    JIp.mul_a, JIp.mul_d]
  split_ifs <;> ring

theorem sum_piFinset_snoc {X : Finset ℕ} {q : ℕ} (G : (Fin (q + 1) → ℕ) → ℝ) :
    ∑ c ∈ Fintype.piFinset (fun _ : Fin (q + 1) => X), G c
      = ∑ c' ∈ Fintype.piFinset (fun _ : Fin q => X), ∑ y ∈ X,
          G (Fin.snoc c' y : Fin (q + 1) → ℕ) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p => (Fin.snoc p.1 p.2 : Fin (q + 1) → ℕ))
    (fun c => (Fin.init c, c (Fin.last q))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨c', y⟩ hp
    simp only [mem_product, Fintype.mem_piFinset] at hp
    rw [Fintype.mem_piFinset]
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hp.2
    · simpa using hp.1 j
  · intro c hc
    rw [Fintype.mem_piFinset] at hc
    simp only [mem_product, Fintype.mem_piFinset]
    exact ⟨fun j => hc _, hc _⟩
  · rintro ⟨c', y⟩ _
    simp
  · intro c _
    simp
  · intro _ _
    rfl

theorem rot_cs_cs (q : ℕ) (i : Fin q) :
    finRotate (q + 2) i.castSucc.castSucc = i.succ.castSucc := by
  apply Fin.ext
  rw [coe_finRotate_of_ne_last (Fin.ext_iff.not.mpr (by simp; omega))]
  simp

theorem rot_cs (q : ℕ) (i : Fin q) : finRotate (q + 1) i.castSucc = i.succ := by
  apply Fin.ext
  rw [coe_finRotate_of_ne_last (Fin.ext_iff.not.mpr (by simp; omega))]
  simp

theorem rot_cs_last (q : ℕ) : finRotate (q + 2) (Fin.last q).castSucc = Fin.last (q + 1) := by
  apply Fin.ext
  rw [coe_finRotate_of_ne_last (Fin.ext_iff.not.mpr (by simp))]
  simp

/-- **The cyclic transfer sum** is a trace: `n (a + d)` for the product `a J + d I`. -/
theorem cyc_sum {n : ℕ} {X : Finset ℕ} (hX : X.card = n) :
    ∀ (q : ℕ) (p : Fin (q + 1) → JIp (n : ℝ)),
      ∑ c ∈ Fintype.piFinset (fun _ : Fin (q + 1) => X),
          ∏ i, (p i).val (c i) (c (finRotate (q + 1) i))
        = (n : ℝ) * ((∏ i, p i).a + (∏ i, p i).d)
  | 0, p => by
    have hrot : ∀ i : Fin 1, finRotate 1 i = i := fun i => Subsingleton.elim _ _
    have h1 : ∀ c : Fin 1 → ℕ, ∏ i : Fin 1, (p i).val (c i) (c (finRotate 1 i))
        = (p 0).a + (p 0).d := by
      intro c
      rw [Fin.prod_univ_one, hrot, JIp.val, ite_eq_left rfl]
    rw [Finset.sum_congr rfl fun c _ => h1 c, Finset.sum_const, Fintype.card_piFinset,
      Fin.prod_univ_one, Fin.prod_univ_one, hX, nsmul_eq_mul]
  | q + 1, p => by
    set p' : Fin (q + 1) → JIp (n : ℝ) := fun i =>
      if i = Fin.last q then p (Fin.last q).castSucc * p (Fin.last (q + 1)) else p i.castSucc
      with hp'
    have hp'cs : ∀ i : Fin q, p' i.castSucc = p i.castSucc.castSucc := fun i => by
      simp only [hp']
      rw [ite_eq_right (Fin.castSucc_lt_last i).ne]
    have hp'l : p' (Fin.last q) = p (Fin.last q).castSucc * p (Fin.last (q + 1)) := by
      simp [hp']
    have hprod : ∏ i, p' i = ∏ i, p i := by
      rw [Fin.prod_univ_castSucc (f := p'), Fin.prod_univ_castSucc (f := p),
        Fin.prod_univ_castSucc (f := fun i => p (Fin.castSucc i))]
      simp only [hp'cs, hp'l]
      rw [mul_assoc]
    rw [← hprod, ← cyc_sum hX q p', sum_piFinset_snoc]
    refine Finset.sum_congr rfl fun c' hc' => ?_
    rw [Fintype.mem_piFinset] at hc'
    have hr0 : finRotate (q + 2) (Fin.last (q + 1)) = (0 : Fin (q + 1)).castSucc := by
      rw [finRotate_last]; rfl
    have hr0' : finRotate (q + 1) (Fin.last q) = 0 := finRotate_last
    simp only [Fin.prod_univ_castSucc]
    simp only [rot_cs_cs, rot_cs_last, hr0]
    simp only [rot_cs, hr0', Fin.snoc_castSucc, Fin.snoc_last, hp'cs, hp'l]
    simp only [mul_assoc]
    rw [← Finset.mul_sum, sum_val_mul hX _ _ (hc' _) (hc' _)]

/-! ### The constant colourings of the spokes -/

theorem sum_cCols_star {q k : ℕ} (F : (Option (Fin q) → ℕ) → ℝ) :
    ∑ φ ∈ cCols (starG q) k, F φ = ∑ b ∈ range k,
      ∑ c ∈ Fintype.piFinset (fun _ : Fin q => (range k).erase b),
        F (fun o => o.elim b c) := by
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_nbij' (fun x => fun o => o.elim x.1 x.2)
    (fun φ => ⟨φ none, fun j => φ (some j)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨b, c⟩ hx
    rw [mem_sigma, Fintype.mem_piFinset] at hx
    rw [SimpleGraph.mem_colorings_iff]
    refine ⟨fun o => ?_, fun x y hxy => ?_⟩
    · rcases o with _ | j
      · exact hx.1
      · exact mem_of_mem_erase (hx.2 j)
    · rcases x with _ | i <;> rcases y with _ | j
      · exact absurd rfl hxy
      · exact fun h => (ne_of_mem_erase (hx.2 j)) h.symm
      · exact ne_of_mem_erase (hx.2 i)
      · exact absurd rfl hxy
  · intro φ hφ
    rw [SimpleGraph.mem_colorings_iff] at hφ
    rw [mem_sigma, Fintype.mem_piFinset]
    refine ⟨hφ.1 none, fun j => mem_erase.mpr ⟨fun h => ?_, hφ.1 _⟩⟩
    exact hφ.2 (some j) none (by simp [starG]) h
  · rintro ⟨b, c⟩ _
    rfl
  · intro φ _
    funext o
    rcases o with _ | j <;> rfl
  · intro _ _
    rfl

/-! ### The masses of a rim strip -/

/-- The factor of rim strip `i`: `A_i J + (D_i - A_i) I`. -/
def stripJI (n : ℝ) (D A : ℝ) : JIp n := ⟨A, D - A⟩

theorem cW_eq_val (n D A : ℝ) (c e : ℕ) : cW D A c e = (stripJI n D A).val c e := by
  unfold cW stripJI JIp.val
  split_ifs <;> ring

/-- The product of the factors of the strips other than `j`. -/
def restJI {q : ℕ} (n : ℝ) (D A : Fin q → ℝ) (j : Fin q) : JIp n :=
  ∏ i ∈ univ \ {j}, stripJI n (D i) (A i)

theorem wheel_mass {q' k : ℕ} (D A : Fin (q' + 1) → ℝ) (j : Fin (q' + 1))
    (x : JIp (((k - 1 : ℕ)) : ℝ)) (P : ℕ → ℕ → Prop) [DecidableRel P]
    (hx : ∀ c e, (if P c e then cW (D j) (A j) c e else 0) = x.val c e) :
    ∑ φ ∈ (cCols (starG (q' + 1)) k).filter
        (fun φ => P (φ (rimU (q' + 1) j)) (φ (rimV (q' + 1) j))),
        coreW (rimU (q' + 1)) (rimV (q' + 1)) D A φ
      = (k : ℝ) * ((k - 1 : ℕ) : ℝ) * ((x * restJI _ D A j).a + (x * restJI _ D A j).d) := by
  rw [Finset.sum_filter, sum_cCols_star]
  have key : ∀ b ∈ range k, ∑ c ∈ Fintype.piFinset (fun _ : Fin (q' + 1) => (range k).erase b),
      (if P ((fun o : Option (Fin (q' + 1)) => o.elim b c) (rimU (q' + 1) j))
          ((fun o : Option (Fin (q' + 1)) => o.elim b c) (rimV (q' + 1) j))
        then coreW (rimU (q' + 1)) (rimV (q' + 1)) D A (fun o => o.elim b c) else 0)
      = ((k - 1 : ℕ) : ℝ) * ((x * restJI _ D A j).a + (x * restJI _ D A j).d) := by
    intro b hb
    have hX : ((range k).erase b).card = k - 1 := by rw [card_erase_of_mem hb, card_range]
    have hprod : x * restJI _ D A j = ∏ i, Function.update
        (fun i => stripJI (((k - 1 : ℕ)) : ℝ) (D i) (A i)) j x i := by
      rw [Finset.prod_update_of_mem (mem_univ j), restJI]
    rw [hprod, ← cyc_sum hX q']
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [rimU, rimV, Option.elim, coreW]
    rw [← Finset.mul_prod_erase univ _ (mem_univ j), ← Finset.mul_prod_erase univ _ (mem_univ j),
      Function.update_self]
    have hrest : ∏ i ∈ univ.erase j, cW (D i) (A i) (c i) (c (finRotate (q' + 1) i))
        = ∏ i ∈ univ.erase j, (Function.update
          (fun i => stripJI (((k - 1 : ℕ)) : ℝ) (D i) (A i)) j x i).val (c i)
            (c (finRotate (q' + 1) i)) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (ne_of_mem_erase hi), cW_eq_val]
    rw [hrest, ← hx]
    by_cases hP : P (c j) (c (finRotate (q' + 1) j)) <;>
      simp only [hP, ite_true, ite_false, zero_mul]
  rw [Finset.sum_congr rfl key, Finset.sum_const, card_range, nsmul_eq_mul]
  ring

/-! ### Bounds on the product of the other strips -/

/-- A factor `a J + d I` with `d = ±1`, `a ≥ k - 2`, and `a ≥ k² - 3k + 3` when `d = -1`. -/
def FacOK (k : ℕ) {n : ℝ} (x : JIp n) : Prop :=
  (x.d = 1 ∨ x.d = -1) ∧ (k : ℝ) - 2 ≤ x.a ∧ (x.d = -1 → (k : ℝ) ^ 2 - 3 * k + 3 ≤ x.a)

theorem facOK_strip {k : ℕ} (hk : 3 ≤ k) (n : ℝ) (m : ℕ) :
    FacOK k (stripJI n (pD k m) (pA k m)) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h0 := pA_mono' hk (Nat.zero_le m)
  rw [pA_zero] at h0
  unfold FacOK stripJI
  simp only
  rw [pD_sub_pA]
  refine ⟨neg_one_pow_eq_or ℝ m, h0, fun hm => ?_⟩
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · norm_num at hm
    · exact h
  have h1 := pA_mono' hk hm1
  rw [pA_succ, pD_zero, pA_zero] at h1
  nlinarith

theorem facOK_mul_a {k : ℕ} (hk : 4 ≤ k) {n : ℝ} (hn : n = (k : ℝ) - 1) {x y : JIp n}
    (hx : FacOK k x) (hy : FacOK k y) :
    ((k : ℝ) - 2) * ((k : ℝ) ^ 2 - 3 * k + 4) ≤ (x * y).a := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hxd, hxa, hxm⟩ := hx
  obtain ⟨hyd, hya, hym⟩ := hy
  subst hn
  rw [JIp.mul_a]
  have hM : (k : ℝ) - 2 ≤ (k : ℝ) ^ 2 - 3 * k + 3 := by nlinarith
  have e1 := mul_nonneg (sub_nonneg.mpr hxa) (sub_nonneg.mpr hya)
  rcases hxd with h1 | h1 <;> rcases hyd with h2 | h2 <;> rw [h1, h2]
  · nlinarith
  · have hya' := hym h2
    have e2 := mul_nonneg (sub_nonneg.mpr hxa) (sub_nonneg.mpr hya')
    nlinarith
  · have hxa' := hxm h1
    have e2 := mul_nonneg (sub_nonneg.mpr hxa') (sub_nonneg.mpr hya)
    nlinarith
  · have hxa' := hxm h1
    have hya' := hym h2
    set M : ℝ := (k : ℝ) ^ 2 - 3 * k + 3 with hMdef
    have hM1 : 0 ≤ ((k : ℝ) - 1) * M - 1 := by nlinarith
    have hM2 : ((k : ℝ) - 2) * ((k : ℝ) ^ 2 - 3 * k + 4) ≤ ((k : ℝ) - 1) * M * M - 2 * M := by
      nlinarith
    have e2 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hxa') (sub_nonneg.mpr hya'))
      (by linarith : (0 : ℝ) ≤ (k : ℝ) - 1)
    have e3 := mul_nonneg (sub_nonneg.mpr hxa') hM1
    have e4 := mul_nonneg (sub_nonneg.mpr hya') hM1
    nlinarith

theorem facOK_mul {k : ℕ} (hk : 4 ≤ k) {n : ℝ} (hn : n = (k : ℝ) - 1) {x y : JIp n}
    (hx : FacOK k x) (hy : FacOK k y) : FacOK k (x * y) := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have ha := facOK_mul_a hk hn hx hy
  have hb : (k : ℝ) ^ 2 - 3 * k + 3 ≤ ((k : ℝ) - 2) * ((k : ℝ) ^ 2 - 3 * k + 4) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ k - 3)
      (by nlinarith : (0 : ℝ) ≤ k ^ 2 - 3 * k + 4)]
  refine ⟨?_, by nlinarith, fun _ => hb.trans ha⟩
  rw [JIp.mul_d]
  rcases hx.1 with h1 | h1 <;> rcases hy.1 with h2 | h2 <;> rw [h1, h2] <;> norm_num

/-- The product of the other strips: `d = ±1` and `a ≥ (k - 2)(k² - 3k + 4)`. -/
theorem restJI_bound {k q' : ℕ} (hk : 4 ≤ k) (hq : 2 ≤ q') (m : Fin (q' + 1) → ℕ)
    (j : Fin (q' + 1)) :
    let r := restJI (((k - 1 : ℕ)) : ℝ) (fun i => pD k (m i)) (fun i => pA k (m i)) j
    (r.d = 1 ∨ r.d = -1) ∧ ((k : ℝ) - 2) * ((k : ℝ) ^ 2 - 3 * k + 4) ≤ r.a := by
  intro r
  have hn : (((k - 1 : ℕ)) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  -- two strips other than `j`
  obtain ⟨i₁, hi₁⟩ : ∃ i₁ : Fin (q' + 1), i₁ ≠ j :=
    Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) j
  have hmem : i₁ ∈ univ \ {j} := by simp [hi₁]
  have hne : ((univ \ {j}).erase i₁).Nonempty := by
    rw [← card_pos, card_erase_of_mem hmem, card_sdiff_of_subset (by simp), card_univ,
      Fintype.card_fin, card_singleton]
    omega
  have hrest : FacOK k (∏ i ∈ (univ \ {j}).erase i₁,
      stripJI (((k - 1 : ℕ)) : ℝ) (pD k (m i)) (pA k (m i))) :=
    Finset.prod_induction_nonempty _ (FacOK k) (fun _ _ => facOK_mul hk hn) hne
      (fun i _ => facOK_strip (by omega) _ _)
  have hr : r = stripJI (((k - 1 : ℕ)) : ℝ) (pD k (m i₁)) (pA k (m i₁)) *
      ∏ i ∈ (univ \ {j}).erase i₁, stripJI (((k - 1 : ℕ)) : ℝ) (pD k (m i)) (pA k (m i)) := by
    simp only [r, restJI]
    exact (Finset.mul_prod_erase _ _ hmem).symm
  have h1 := facOK_strip (by omega : 3 ≤ k) (((k - 1 : ℕ)) : ℝ) (m i₁)
  rw [hr]
  exact ⟨(facOK_mul hk hn h1 hrest).1, facOK_mul_a hk hn h1 hrest⟩

/-! ### Lemma R -/

theorem wheel_eq_ne {k q' : ℕ} (m : Fin (q' + 1) → ℕ) (j : Fin (q' + 1)) :
    let r := restJI (((k - 1 : ℕ)) : ℝ) (fun i => pD k (m i)) (fun i => pA k (m i)) j
    coreEq (starG (q' + 1)) k (rimU (q' + 1)) (rimV (q' + 1)) (fun i => pD k (m i))
        (fun i => pA k (m i)) j
      = (k : ℝ) * ((k - 1 : ℕ) : ℝ) * (pD k (m j) * (r.a + r.d)) ∧
    coreNe (starG (q' + 1)) k (rimU (q' + 1)) (rimV (q' + 1)) (fun i => pD k (m i))
        (fun i => pA k (m i)) j
      = (k : ℝ) * ((k - 1 : ℕ) : ℝ) * (pA k (m j) * ((((k - 1 : ℕ)) : ℝ) - 1) * r.a) := by
  intro r
  constructor
  · rw [coreEq, wheel_mass (fun i => pD k (m i)) (fun i => pA k (m i)) j
      (⟨0, pD k (m j)⟩ : JIp (((k - 1 : ℕ)) : ℝ)) (fun c e => c = e)]
    · rw [JIp.mul_a, JIp.mul_d]; ring
    · intro c e
      unfold cW JIp.val
      split_ifs <;> simp
  · rw [coreNe, wheel_mass (fun i => pD k (m i)) (fun i => pA k (m i)) j
      (⟨pA k (m j), -pA k (m j)⟩ : JIp (((k - 1 : ℕ)) : ℝ)) (fun c e => c ≠ e)]
    · rw [JIp.mul_a, JIp.mul_d]; ring
    · intro c e
      unfold cW JIp.val
      split_ifs <;> simp_all

/-- **Lemma R**: on the wheel with `q ≥ 3` rim strips, `k ≥ 4`, the unequal mass of every rim
strip is positive and `s_j = ρ (1 + d_j / a_j) ∈ [ρ (1 - ε₀), ρ (1 + ε₀)]`. -/
theorem wheelRatio {k q : ℕ} (hk : 4 ≤ k) (hq : 3 ≤ q) (m : Fin q → ℕ) : WheelRatioHyp k q m := by
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  intro j
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hn : (((k - 1 : ℕ)) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  obtain ⟨hEq, hNe⟩ := wheel_eq_ne (k := k) m j
  set r := restJI (((k - 1 : ℕ)) : ℝ) (fun i => pD k (m i)) (fun i => pA k (m i)) j with hr
  obtain ⟨hrd, hra⟩ := restJI_bound hk (by omega) m j
  rw [← hr] at hrd hra
  generalize r.a = ra at hEq hNe hra
  generalize r.d = rd at hEq hrd
  rw [hn] at hEq hNe
  have hD := pD_pos (by omega : 3 ≤ k) (m j)
  have hA := pA_pos (by omega : 3 ≤ k) (m j)
  have hP : 0 < (k : ℝ) * ((k : ℝ) - 2) * ((k : ℝ) - 3) := by
    have : (0 : ℝ) < (k : ℝ) - 3 := by linarith
    have : (0 : ℝ) < (k : ℝ) - 2 := by linarith
    positivity
  have hra' : (k : ℝ) * ((k : ℝ) - 2) * ((k : ℝ) - 3) ≤ ra := by
    refine le_trans ?_ hra
    nlinarith
  have hrapos : 0 < ra := lt_of_lt_of_le hP hra'
  have hk2 : (0 : ℝ) < (k : ℝ) - 2 := by linarith
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 - 1 := by linarith
  have hk0 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hkp : (0 : ℝ) < (k : ℝ) := by linarith
  have hS : wheelS k (q' + 1) m j = rho k * (1 + rd / ra) := by
    rw [wheelS, coreRatio, hEq, hNe, rho]
    field_simp
    ring
  have hinv : 1 / ra ≤ eps0 k := by
    rw [eps0]; exact one_div_le_one_div_of_le hP hra'
  have hinv0 : 0 ≤ 1 / ra := by positivity
  have hε : rd / ra ≤ eps0 k ∧ -eps0 k ≤ rd / ra := by
    rcases hrd with h | h <;> rw [h]
    · constructor <;> linarith
    · rw [neg_div]; constructor <;> linarith
  have hrho : 0 < rho k := by unfold rho; positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [hNe]
    positivity
  · rw [hS]; exact mul_le_mul_of_nonneg_left (by linarith [hε.2]) hrho.le
  · rw [hS]; exact mul_le_mul_of_nonneg_left (by linarith [hε.1]) hrho.le

end Outerplanar.Wecc
