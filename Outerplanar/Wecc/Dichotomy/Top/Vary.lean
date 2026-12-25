/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Top.Atom
import Outerplanar.Wecc.Dichotomy.Top.Mult
import Outerplanar.Wecc.Dichotomy.Top.State

/-!
# Averaging out one vertex in two systems at once

Let `F₀`, `F₁` be the functions of two systems (`State.lean`) and let `F₁ - F₀` have a decomposition with
weights `ω` (`Atom.lean`). `vary` gives a decomposition after the vertex `u` is averaged out in both systems.
The pair weights grow by at most

  `1100 * ((ω u i + p i) * κ j + (ω u j + p j) * κ i + μ * (L i j + κ i * κ j))`,

where `κ`, `L` bound the interaction of `u` in both systems, `p` the change of the matrices at `u`, `σ` the
change of the density at `u` and `μ = σ + ∑ (ω u l + p l)`. All terms are linear in the differences, so the
estimate can be summed over many pairs of systems.

## Provenance

Part of the proof in `Outerplanar/Wecc/LinearThreshold.md`. By Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k]
  {F F₀ F₁ f g : (V → Fin k) → ℝ} {B N : Finset V} {u i j : V} {M M₀ M₁ : V → Fin k → Fin k → ℝ}
  {s₀ s₁ : Fin k → ℝ} {q : ℕ} {b : ℝ}

/-! ### Preparations -/

theorem Typ.single {a : ℝ} {A : V → ℝ} {L : V → V → ℝ} (H : Typ 8 ∅ f a A L) (u : V) :
    Typ 8 {u} f a A L :=
  ⟨(wt₀_mono (arr_single_le u f)).trans H.h0, fun i => (wt₁_mono (arr_single_le u f) i).trans (H.h1 i),
    fun i j hij => (wt₂_mono (arr_single_le u f) i j).trans (H.h2 i j hij)⟩

theorem inter_sum (u : V) (c : ℝ) (d : Finset V → (V → Fin k) → ℝ) (x : V → Fin k) :
    inter u (fun x => c + ∑ B, d B x) x = ∑ B, inter u (d B) x := by
  simp only [inter, eu, una, expect_add_distrib, Fintype.expect_const, expect_sum_comm,
    sum_sub_distrib]
  ring

theorem inter_sub (u : V) (F₀ F₁ : (V → Fin k) → ℝ) (x : V → Fin k) :
    inter u (fun x => F₁ x - F₀ x) x = inter u F₁ x - inter u F₀ x := by
  simp only [inter, eu, una, expect_sub_distrib]
  ring

theorem inter_eq_zero (hf : Dep B f) (h : u ∉ B ∨ B = {u}) (x : V → Fin k) : inter u f x = 0 := by
  rcases h with h | rfl
  · have e : ∀ (y : V → Fin k) c, f (Function.update y u c) = f y := fun y c =>
      hf _ _ fun w hw => Function.update_of_ne (by rintro rfl; exact h hw) _ _
    simp [inter, eu, una, e]
  · have h1 := hf.eq_una x
    have h2 : eu u f x = 𝔼 y, f y := by
      rw [← expect_eu u f]
      have : ∀ y, eu u f y = eu u f x := fun y => by
        have hd := hf.eu (u := u)
        exact hd _ _ fun w hw => absurd (mem_singleton.mp (mem_erase.mp hw).2) (mem_erase.mp hw).1
      simp only [this, Fintype.expect_const]
    rw [inter, h2]; linarith

theorem dep_inter (hf : Dep B f) (hu : u ∈ B) : Dep B (inter u f) :=
  (hf.sub (hf.eu.mono (erase_subset _ _))).sub (dep_coord hu (una f u))

theorem exp_small_le : Real.exp (1 / 16 + 1 / 3) ≤ 3 / 2 := by
  have h1 : Real.exp (1 / 16 + 1 / 3) ≤ Real.exp (2 / 5) := Real.exp_le_exp.mpr (by norm_num)
  have h2 : Real.exp (2 / 5) ^ 5 ≤ (3 / 2) ^ 5 := by
    rw [← Real.exp_nat_mul]
    have : ((5 : ℕ) : ℝ) * (2 / 5) = 1 + 1 := by norm_num
    rw [this, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  exact h1.trans (le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h2)

/-- The bounds of the multipliers. -/
structure Mlt (u : V) (g : (V → Fin k) → ℝ) (κ : V → ℝ) (L : V → V → ℝ) : Prop where
  h0 : wt₀ (arr 8 {u} g) ≤ 3 / 2
  h1 : ∀ i, wt₁ (arr 8 {u} g) i ≤ 38 * κ i
  h2 : ∀ i j, i ≠ j → wt₂ (arr 8 {u} g) i j ≤ 940 * (L i j + κ i * κ j)

theorem Mlt.of_typ {κ : V → ℝ} {L : V → V → ℝ} {l : (V → Fin k) → ℝ} (hL : ∀ i j, i ≠ j → 0 ≤ L i j)
    (H : Typ 8 {u} g (1 / 16) κ L) (H' : Typ 8 ∅ l (1 / 3) (fun i => 24 * κ i) fun i j => 16 * L i j) :
    Mlt u (fun x => g x * l x) κ L := by
  have h := H.mul (by simp) (H'.single u)
  have he := exp_small_le
  have hκ := H.nonneg_A
  refine ⟨h.h0.trans he, fun i => (h.h1 i).trans ?_, fun i j hij => (h.h2 i j hij).trans ?_⟩
  · have := mul_le_mul_of_nonneg_right he (show 0 ≤ κ i + 24 * κ i by linarith [hκ i])
    linarith [hκ i]
  · have h1 := hL i j hij
    have h2 := mul_nonneg (hκ i) (hκ j)
    have := mul_le_mul_of_nonneg_right he
      (show 0 ≤ L i j + 16 * L i j + (κ i + 24 * κ i) * (κ j + 24 * κ j) by nlinarith)
    nlinarith

/-- Common bounds for the interaction of `u` in a system. -/
structure Bds (u : V) (F : (V → Fin k) → ℝ) (N : Finset V) (κ : V → ℝ) (L : V → V → ℝ) : Prop where
  one : ∀ i, pwu 8 u F i + (if i ∈ N then (48 / k : ℝ) else 0) ≤ κ i
  two : ∀ i j, i ≠ j → pw₃ 8 u F i j ≤ L i j

namespace Site

variable {s : Fin k → ℝ} {κ : V → ℝ} {L : V → V → ℝ}

theorem small_inter (H : Site u F M N s q b) : b + ∑ i, pwu 8 u F i ≤ 1 / 64 := by
  have : 0 ≤ 48 / k * (q : ℝ) := by positivity
  linarith [H.out, H.b_le]

theorem small_mats (H : Site u F M N s q b) : 1 / 64 + ∑ _j ∈ N, (4 / k + 48 / k : ℝ) ≤ 1 / 16 := by
  rw [sum_const, nsmul_eq_mul]
  have hN : (N.card : ℝ) ≤ q := by exact_mod_cast H.card
  have e1 : (N.card : ℝ) * (4 / k + 48 / k) ≤ q * (4 / k + 48 / k) :=
    mul_le_mul_of_nonneg_right hN (by positivity)
  have e2 : (q : ℝ) * (4 / k + 48 / k) = 13 / 12 * (48 / k * q) := by ring
  linarith [H.qk]

theorem typ_mat (H : Site u F M N s q b) (hu : j ∈ N) :
    Typ 8 {u} (fun x : V → Fin k => M j (x u) (x j)) (4 / k + 48 / k)
      (fun i => if i = j then 48 / k else 0) fun _ _ => 0 :=
  Typ.mat (H.adm j hu) fun e => H.notMem (e ▸ hu)

end Site

/-! ### The step -/

section Step

variable {κ : V → ℝ} {L : V → V → ℝ} (H₀ : Site u F₀ M₀ N s₀ q b) (H₁ : Site u F₁ M₁ N s₁ q b)
  (B₀ : Bds u F₀ N κ L) (B₁ : Bds u F₁ N κ L)
include H₀ H₁ B₀ B₁

/-- The change of the logarithm of the average, as a sum of averages of products. -/
theorem log_site_sub {c : ℝ} {d : Finset V → (V → Fin k) → ℝ} (hd : ∀ B, Dep B (d B))
    (hD : ∀ x, F₁ x - F₀ x = c + ∑ B, d B x) :
    ∃ (ga gH : (V → Fin k) → ℝ) (gl : V → (V → Fin k) → ℝ), Mlt u ga κ L ∧ Mlt u gH κ L ∧
      (∀ l ∈ N, Mlt u (gl l) κ L) ∧
      ∀ x, Real.log (site u s₁ (fac u F₁ M₁ N) x) - Real.log (site u s₀ (fac u F₀ M₀ N) x)
        = eu u (fun x => (s₁ (x u) - s₀ (x u)) * ga x) x
          + (∑ B with u ∈ B ∧ B ≠ {u}, eu u (fun x => s₀ (x u) * inter u (d B) x * gH x) x
          + ∑ l ∈ N, eu u (fun x => s₀ (x u) * (M₁ l (x u) (x l) - M₀ l (x u) (x l)) * gl l x) x) := by
  have hL : ∀ i j, i ≠ j → 0 ≤ L i j := fun i j hij => (pw₃_nonneg u F₀ i j).trans (B₀.two i j hij)
  have hR : ({u} : Finset V).card ≤ 1 := by simp
  have hite : ∀ i, (0 : ℝ) ≤ if i ∈ N then (48 / k : ℝ) else 0 := fun i => by split_ifs <;> positivity
  -- the logarithm
  set I₀ := site u s₀ (fac u F₀ M₀ N) with hI₀
  set I₁ := site u s₁ (fac u F₁ M₁ N) with hI₁
  let Λ : (V → Fin k) → ℝ := fun x => dslope Real.log (1 + (I₀ x + -1)) (1 + (I₁ x + -1))
  have ho : ∀ {F : (V → Fin k) → ℝ} {M : V → Fin k → Fin k → ℝ} {s : Fin k → ℝ} (H : Site u F M N s q b) (B : Bds u F N κ L) i,
      wt₁ (arr 8 ∅ fun x => site u s (fac u F M N) x + -1) i ≤ 4 * κ i := fun H B i =>
    (H.wt₁_le i).trans (by linarith [B.one i])
  have ht : ∀ {F : (V → Fin k) → ℝ} {M : V → Fin k → Fin k → ℝ} {s : Fin k → ℝ} (H : Site u F M N s q b) (B : Bds u F N κ L) i j, i ≠ j →
      wt₂ (arr 8 ∅ fun x => site u s (fac u F M N) x + -1) i j ≤ 4 * (L i j + κ i * κ j) :=
    fun {F M s} H B i j hij => (H.wt₂_le hij).trans (by
      have h1 := add_nonneg (pwu_nonneg (Λ := 8) (u := u) (F := F) i) (hite i)
      have h2 := add_nonneg (pwu_nonneg (Λ := 8) (u := u) (F := F) j) (hite j)
      have := mul_le_mul (B.one i) (B.one j) h2 (h1.trans (B.one i))
      linarith [B.two i j hij])
  have hΛ : Typ 8 ∅ Λ (1 / 3) (fun i => 24 * κ i) fun i j => 16 * L i j :=
    Typ.dslope_log H₀.wt₀_le H₁.wt₀_le (ho H₀ B₀) (ho H₁ B₁) (ht H₀ B₀) (ht H₁ B₁) hL
  have hlog : ∀ x, Real.log (I₁ x) - Real.log (I₀ x) = (I₁ x - I₀ x) * Λ x := fun x => by
    have := sub_smul_dslope Real.log (1 + (I₀ x + -1)) (1 + (I₁ x + -1))
    rw [smul_eq_mul] at this
    have e0 : 1 + (I₀ x + -1) = I₀ x := by ring
    have e1 : 1 + (I₁ x + -1) = I₁ x := by ring
    simp only [Λ]
    rw [e0, e1] at this ⊢
    exact this.symm
  have hΛu : ∀ x c, Λ (Function.update x u c) = Λ x := fun x c => by
    have h : ∀ (s : Fin k → ℝ) J, site u s J (Function.update x u c) = site u s J x := fun s J =>
      dep_site u s J _ _ fun w hw => Function.update_of_ne (ne_of_mem_erase hw) _ _
    simp only [Λ, hI₀, hI₁, h]
  -- the exponential
  let Φ : (V → Fin k) → ℝ := fun x => dslope Real.exp (inter u F₀ x) (inter u F₁ x)
  let Pr : (V → Fin k → Fin k → ℝ) → (V → Fin k) → ℝ := fun M x => ∏ l ∈ N, M l (x u) (x l)
  let κ' : V → ℝ := fun i => κ i - if i ∈ N then (48 / k : ℝ) else 0
  have hw1 : ∀ {F : (V → Fin k) → ℝ} (_ : Bds u F N κ L) i, wt₁ (arr 8 {u} (inter u F)) i ≤ κ' i := fun B i =>
    (wt₁_inter i).trans (by simp only [κ']; linarith [B.one i])
  have hw2 : ∀ {F : (V → Fin k) → ℝ} (_ : Bds u F N κ L) i j, i ≠ j → wt₂ (arr 8 {u} (inter u F)) i j ≤ L i j :=
    fun B i j hij => (wt₂_inter i j).trans (B.two i j hij)
  have hΦ : Typ 8 {u} Φ (1 / 64) κ' L :=
    Typ.dslope_exp hR (H₀.wt₀_inter_le.trans H₀.small_inter) (H₁.wt₀_inter_le.trans H₁.small_inter)
      (hw1 B₀) (hw1 B₁) (hw2 B₀) (hw2 B₁)
  have hE : Typ 8 {u} (fun x => Real.exp (inter u F₀ x)) (1 / 64) κ' L :=
    Typ.exp hR (H₀.wt₀_inter_le.trans H₀.small_inter) (hw1 B₀) (hw2 B₀)
  have hcomb : ∀ {f g : (V → Fin k) → ℝ}, Typ 8 {u} f (1 / 64) κ' L →
      Typ 8 {u} g (∑ _j ∈ N, (4 / k + 48 / k : ℝ)) (fun i => if i ∈ N then (48 / k : ℝ) else 0)
        (fun _ _ => 0) → Typ 8 {u} (fun x => f x * g x) (1 / 16) κ L := fun hf hg =>
    (hf.mul hR hg).mono H₀.small_mats (fun i => by simp only [κ']; linarith) fun i j _ => by simp
  -- the matrices
  obtain ⟨w, hw, hwt⟩ := Typ.telescope (R := {u}) hR N (a := 4 / k + 48 / k)
    (A := fun l i => if i = l then (48 / k : ℝ) else 0) (p := fun l x => M₁ l (x u) (x l))
    (r := fun l x => M₀ l (x u) (x l)) (by positivity) (fun l i => by split_ifs <;> positivity)
    (fun l hl => H₁.typ_mat hl) fun l hl => H₀.typ_mat hl
  have hA : (fun i => ∑ l ∈ N, if i = l then (48 / k : ℝ) else 0)
      = fun i => if i ∈ N then (48 / k : ℝ) else 0 := by
    funext i; rw [sum_ite_eq]
  simp only [hA] at hwt
  have hfac : Typ 8 {u} (fac u F₁ M₁ N) (1 / 16) κ L :=
    H₁.typ.mono le_rfl B₁.one B₁.two
  refine ⟨fun x => fac u F₁ M₁ N x * Λ x, fun x => Φ x * Pr M₁ x * Λ x,
    fun l x => Real.exp (inter u F₀ x) * w l x * Λ x, Mlt.of_typ hL hfac hΛ,
    Mlt.of_typ hL (hcomb hΦ H₁.typ_prod) hΛ, fun l hl => Mlt.of_typ hL (hcomb hE (hwt l hl)) hΛ,
    fun x => ?_⟩
  -- the identity
  have hint : ∀ y, inter u F₁ y - inter u F₀ y = ∑ B with u ∈ B ∧ B ≠ {u}, inter u (d B) y := by
    intro y
    rw [← inter_sub, show (fun x => F₁ x - F₀ x) = fun x => c + ∑ B, d B x from funext hD, inter_sum,
      sum_filter]
    refine sum_congr rfl fun B _ => ?_
    split_ifs with h
    · rfl
    · rw [not_and_or, not_not] at h
      exact inter_eq_zero (hd B) h y
  have hpt : ∀ y, s₁ (y u) * fac u F₁ M₁ N y - s₀ (y u) * fac u F₀ M₀ N y
      = (s₁ (y u) - s₀ (y u)) * fac u F₁ M₁ N y
        + ((∑ B with u ∈ B ∧ B ≠ {u}, s₀ (y u) * inter u (d B) y * (Φ y * Pr M₁ y))
        + ∑ l ∈ N, s₀ (y u) * (M₁ l (y u) (y l) - M₀ l (y u) (y l))
          * (Real.exp (inter u F₀ y) * w l y)) := by
    intro y
    have e1 : ∑ B with u ∈ B ∧ B ≠ {u}, s₀ (y u) * inter u (d B) y * (Φ y * Pr M₁ y)
        = s₀ (y u) * ((inter u F₁ y - inter u F₀ y) * Φ y) * Pr M₁ y := by
      rw [hint, sum_mul, mul_sum, sum_mul]
      exact sum_congr rfl fun B _ => by ring
    have e2 : (inter u F₁ y - inter u F₀ y) * Φ y
        = Real.exp (inter u F₁ y) - Real.exp (inter u F₀ y) := by
      have := sub_smul_dslope Real.exp (inter u F₀ y) (inter u F₁ y)
      rwa [smul_eq_mul] at this
    have e3 : ∑ l ∈ N, s₀ (y u) * (M₁ l (y u) (y l) - M₀ l (y u) (y l))
        * (Real.exp (inter u F₀ y) * w l y)
        = s₀ (y u) * Real.exp (inter u F₀ y) * (Pr M₁ y - Pr M₀ y) := by
      simp only [Pr]
      rw [hw, mul_sum]
      exact sum_congr rfl fun l _ => by ring
    rw [e1, e2, e3]
    simp only [fac, Pr]; ring
  rw [hlog]
  have hdiff : I₁ x - I₀ x = 𝔼 c, (s₁ ((Function.update x u c) u) * fac u F₁ M₁ N (Function.update x u c)
      - s₀ ((Function.update x u c) u) * fac u F₀ M₀ N (Function.update x u c)) := by
    rw [hI₁, hI₀, site, site, ← expect_sub_distrib]
    simp only [Function.update_self]
  rw [hdiff]
  simp only [hpt, eu]
  rw [expect_mul, ← expect_sum_comm, ← expect_sum_comm, ← expect_add_distrib, ← expect_add_distrib]
  refine expect_congr rfl fun c _ => ?_
  simp only [hΛu]
  rw [add_mul, add_mul, sum_mul, sum_mul]
  congr 1
  · ring
  · congr 1
    · exact sum_congr rfl fun B _ => by ring
    · exact sum_congr rfl fun B _ => by ring

set_option maxHeartbeats 1000000 in
/-- **One elimination step in two systems.** -/
theorem vary {ω : Finset V → ℝ} (hω : Atom (fun x => F₁ x - F₀ x) ω) (hs : ∀ c, s₀ c ≤ 9 / 8)
    {σ : ℝ} (hσ : ∀ c, |s₁ c - s₀ c| ≤ σ) {p : V → ℝ} (hp0 : ∀ l, 0 ≤ p l)
    (hp : ∀ l ∈ N, 8 * an (fun x : V → Fin k => M₁ l (x u) (x l) - M₀ l (x u) (x l)) ≤ p l)
    (c₀ c₁ : ℝ) :
    ∃ ω', Atom (fun x => (eu u F₁ x + (c₁ + Real.log (site u s₁ (fac u F₁ M₁ N) x)))
        - (eu u F₀ x + (c₀ + Real.log (site u s₀ (fac u F₀ M₀ N) x)))) ω' ∧
      (∀ i j, i ≠ u → j ≠ u → i ≠ j → wt₂ ω' i j ≤ wt₂ ω i j
        + 1100 * ((wt₂ ω u i + p i) * κ j + (wt₂ ω u j + p j) * κ i
          + (σ + (∑ l ∈ univ.erase u, wt₂ ω u l + ∑ l ∈ N, p l)) * (L i j + κ i * κ j))) ∧
      ∀ i, i ≠ u → ∀ a, |una (fun x => (eu u F₁ x + (c₁ + Real.log (site u s₁ (fac u F₁ M₁ N) x)))
        - (eu u F₀ x + (c₀ + Real.log (site u s₀ (fac u F₀ M₀ N) x)))) i a
          - una (fun x => F₁ x - F₀ x) i a|
        ≤ 1100 * (wt₂ ω u i + p i
          + (σ + (∑ l ∈ univ.erase u, wt₂ ω u l + ∑ l ∈ N, p l)) * κ i) := by
  have hω0 := hω.nonneg
  obtain ⟨c, d, hd, hD, hdω⟩ := hω
  obtain ⟨ga, gH, gl, ma, mH, ml, hid⟩ := log_site_sub H₀ H₁ B₀ B₁ hd hD
  have hL : ∀ i j, i ≠ j → 0 ≤ L i j := fun i j hij => (pw₃_nonneg u F₀ i j).trans (B₀.two i j hij)
  have hκ : ∀ i, 0 ≤ κ i := fun i => (add_nonneg (pwu_nonneg i) (by split_ifs <;> positivity)).trans
    (B₀.one i)
  have hs0 := H₀.s_nonneg
  have hσ0 : 0 ≤ σ := (abs_nonneg _).trans (hσ 0)
  set 𝔅 : Finset (Finset V) := univ.filter fun B => u ∈ B ∧ B ≠ {u} with h𝔅
  have hu𝔅 : ∀ B ∈ 𝔅, u ∈ B := fun B hB => (mem_filter.mp hB).2.1
  -- the sources
  have A1 : Atom (eu u fun x => (s₁ (x u) - s₀ (x u)) * ga x) (Atom.spr u {u} σ ga) :=
    Atom.spread (dep_coord (mem_singleton_self u) fun c => s₁ c - s₀ c) (mem_singleton_self u)
      (an_le_of_abs fun x => hσ _) ga
  have A2 : ∀ B ∈ 𝔅, Atom (eu u fun x => s₀ (x u) * inter u (d B) x * gH x)
      (Atom.spr u B (9 / 2 * an (d B)) gH) := fun B hB => by
    refine Atom.spread ((dep_coord (hu𝔅 B hB) s₀).mul (dep_inter (hd B) (hu𝔅 B hB))) (hu𝔅 B hB) ?_ gH
    refine (an_mul_le (c := 9 / 8) fun x => ?_).trans ?_
    · rw [abs_of_nonneg (hs0 _)]; exact hs _
    · linarith [an_inter u (d B)]
  have A3 : ∀ l ∈ N, Atom (eu u fun x => s₀ (x u) * (M₁ l (x u) (x l) - M₀ l (x u) (x l)) * gl l x)
      (Atom.spr u {u, l} (9 / 64 * p l) (gl l)) := fun l hl => by
    have hdl : Dep {u, l} fun x : V → Fin k => s₀ (x u) * (M₁ l (x u) (x l) - M₀ l (x u) (x l)) :=
      fun x y h => by simp only [h u (by simp), h l (by simp)]
    refine Atom.spread hdl (by simp) ?_ (gl l)
    refine (an_mul_le (c := 9 / 8) fun x => ?_).trans ?_
    · rw [abs_of_nonneg (hs0 _)]; exact hs _
    · linarith [hp l hl]
  have AΔ := A1.add ((Atom.sum 𝔅 A2).add (Atom.sum N A3))
  set ωΔ : Finset V → ℝ := fun C => Atom.spr u {u} σ ga C
    + (∑ B ∈ 𝔅, Atom.spr u B (9 / 2 * an (d B)) gH C
      + ∑ l ∈ N, Atom.spr u {u, l} (9 / 64 * p l) (gl l) C) with hωΔ
  have AΔ' : Atom (fun x => Real.log (site u s₁ (fac u F₁ M₁ N) x)
      - Real.log (site u s₀ (fac u F₀ M₀ N) x)) ωΔ := AΔ.congr hid
  -- the average of the old difference
  have Ae : Atom (eu u fun x => F₁ x - F₀ x)
      (fun C => ∑ B with B.erase u = C, 8 ^ (B.erase u).card * an (d B)) := by
    refine Atom.of_family univ (fun B => B.erase u) (fun B => eu u (d B)) _ c
      (fun B _ => (hd B).eu) (fun x => ?_) fun B _ =>
        mul_le_mul_of_nonneg_left (an_eu u _) (by positivity)
    unfold eu
    simp only [hD, expect_add_distrib, Fintype.expect_const, expect_sum_comm]
  -- the masses
  set W := ∑ l ∈ univ.erase u, wt₂ ω u l with hW
  set Pp := ∑ l ∈ N, p l with hPp
  have hW1 : ∀ i, ∑ B ∈ 𝔅, ω B * memb i B ≤ wt₂ ω u i := fun i => by
    rw [wt₂, h𝔅, sum_filter]
    refine sum_le_sum fun B _ => ?_
    split_ifs with h
    · have : memb u B = 1 := by simp [memb, h.1]
      rw [this, one_mul]
    · exact mul_nonneg (hω0 B) (mul_nonneg (memb_nonneg _ _) (memb_nonneg _ _))
  have hW2 : ∑ B ∈ 𝔅, ω B ≤ W := by
    have h1 : ∑ B ∈ 𝔅, ω B ≤ ∑ B ∈ 𝔅, ∑ l ∈ univ.erase u, ω B * memb l B := by
      refine sum_le_sum fun B hB => ?_
      obtain ⟨-, h1, h2⟩ := mem_filter.mp hB
      obtain ⟨l, hl, hlu⟩ : ∃ l ∈ B, l ≠ u := by
        by_contra h
        push Not at h
        exact h2 (eq_singleton_iff_unique_mem.mpr ⟨h1, h⟩)
      refine le_trans (le_of_eq ?_) (single_le_sum (f := fun l => ω B * memb l B)
        (fun l _ => mul_nonneg (hω0 B) (memb_nonneg _ _)) (mem_erase.mpr ⟨hlu, mem_univ l⟩))
      simp [memb, hl]
    rw [sum_comm] at h1
    exact h1.trans (sum_le_sum fun l _ => hW1 l)
  have hW0 : 0 ≤ W := sum_nonneg fun l _ => wt₂_nonneg hω0 _ _
  have hPp0 : 0 ≤ Pp := sum_nonneg fun l _ => hp0 l
  have hcard : ∀ B ∈ 𝔅, 8 ^ (B.erase u).card * (9 / 2 * an (d B)) ≤ 9 / 16 * ω B := fun B hB => by
    have h1 := hdω B
    have h2 : B.card = (B.erase u).card + 1 := (card_erase_add_one (hu𝔅 B hB)).symm
    rw [h2, pow_succ] at h1
    linarith
  have hpair : ∀ l ∈ N, 8 ^ (({u, l} : Finset V).erase u).card * (9 / 64 * p l) = 9 / 8 * p l :=
    fun l hl => by
      have hlu : l ≠ u := fun e => H₀.notMem (e ▸ hl)
      rw [erase_insert_eq_erase, erase_eq_of_notMem (by simpa using hlu.symm), card_singleton]
      ring
  have hsing : (8 : ℝ) ^ (({u} : Finset V).erase u).card = 1 := by simp
  have msing : ∀ i, i ≠ u → memb i ({u} : Finset V) = 0 := fun i hi => by simp [memb, hi]
  have mpair : ∀ i l, i ≠ u → memb i ({u, l} : Finset V) = if l = i then 1 else 0 := fun i l hi => by
    simp [memb, hi, eq_comm]
  have hpsum : ∀ i, ∑ l ∈ N, p l * (if l = i then (1 : ℝ) else 0) ≤ p i := fun i => by
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq']
    split_ifs
    · exact le_rfl
    · exact hp0 i
  refine ⟨fun C => (∑ B with B.erase u = C, 8 ^ (B.erase u).card * an (d B)) + ωΔ C, ?_, ?_, ?_⟩
  · -- the decomposition
    have := (Ae.add AΔ').add (Atom.const (V := V) (k := k) (c₁ - c₀))
    simp only [add_zero] at this
    refine this.congr fun x => ?_
    simp only [eu, expect_sub_distrib]; ring
  · -- the pair weights
    intro i j hi hj hij
    have hG := mul_nonneg (hκ i) (hκ j)
    have hLij := hL i j hij
    have e1 : wt₂ (fun C => ∑ B with B.erase u = C, 8 ^ (B.erase u).card * an (d B)) i j
        ≤ wt₂ ω i j - 7 / 8 * ∑ B ∈ 𝔅, ω B * (memb i B * memb j B) := by
      rw [wt₂, Atom.sum_family univ (fun B => B.erase u) (fun B => 8 ^ (B.erase u).card * an (d B))
        fun C => memb i C * memb j C, wt₂, h𝔅, sum_filter, mul_sum, ← sum_sub_distrib]
      refine sum_le_sum fun B _ => ?_
      have m1 : memb i (B.erase u) = memb i B := by simp [memb, hi]
      have m2 : memb j (B.erase u) = memb j B := by simp [memb, hj]
      have m0 := mul_nonneg (memb_nonneg i B) (memb_nonneg j B)
      rw [m1, m2]
      by_cases hu : u ∈ B
      · have h1 : 8 ^ (B.erase u).card * an (d B) ≤ ω B / 8 := by
          have h1 := hdω B
          rw [← card_erase_add_one hu, pow_succ] at h1
          linarith
        have h2 := mul_le_mul_of_nonneg_right h1 m0
        split_ifs with h
        · linarith
        · linarith [mul_nonneg (hω0 B) m0]
      · rw [erase_eq_of_notMem hu, ite_eq_right fun h => hu h.1]
        linarith [mul_le_mul_of_nonneg_right (hdω B) m0]
    have e2 : wt₂ (Atom.spr u {u} σ ga) i j ≤ σ * (940 * (L i j + κ i * κ j)) := by
      refine (Atom.wt₂_spr hσ0 ma.h0 (ma.h1 i) (ma.h1 j) (ma.h2 i j hij) hi hj).trans (le_of_eq ?_)
      rw [hsing, msing i hi, msing j hj]; ring
    have e3 : wt₂ (fun C => ∑ B ∈ 𝔅, Atom.spr u B (9 / 2 * an (d B)) gH C) i j
        ≤ 27 / 32 * ∑ B ∈ 𝔅, ω B * (memb i B * memb j B)
          + 9 / 16 * (wt₂ ω u i * (38 * κ j) + wt₂ ω u j * (38 * κ i)
            + W * (940 * (L i j + κ i * κ j))) := by
      have h1 : wt₂ (fun C => ∑ B ∈ 𝔅, Atom.spr u B (9 / 2 * an (d B)) gH C) i j
          = ∑ B ∈ 𝔅, wt₂ (Atom.spr u B (9 / 2 * an (d B)) gH) i j := by
        simp only [wt₂, sum_mul]; exact sum_comm
      rw [h1]
      have h2 : ∀ B ∈ 𝔅, wt₂ (Atom.spr u B (9 / 2 * an (d B)) gH) i j
          ≤ 27 / 32 * (ω B * (memb i B * memb j B)) + 9 / 16 * ((ω B * memb i B) * (38 * κ j)
            + (ω B * memb j B) * (38 * κ i) + ω B * (940 * (L i j + κ i * κ j))) := fun B hB => by
        refine (Atom.wt₂_spr (by linarith [an_nonneg (f := d B)]) mH.h0 (mH.h1 i) (mH.h1 j)
          (mH.h2 i j hij) hi hj).trans ?_
        have hi0 := memb_nonneg i B
        have hj0 := memb_nonneg j B
        have hκi := hκ i
        have hκj := hκ j
        have h3 : 0 ≤ memb i B * memb j B * (3 / 2) + memb i B * (38 * κ j) + memb j B * (38 * κ i)
            + 940 * (L i j + κ i * κ j) := by positivity
        refine (mul_le_mul_of_nonneg_right (hcard B hB) h3).trans (le_of_eq (by ring))
      refine (sum_le_sum h2).trans ?_
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_add_distrib, ← sum_mul,
        ← sum_mul, ← sum_mul]
      have h4 := mul_le_mul_of_nonneg_right (hW1 i) (show 0 ≤ 38 * κ j by linarith [hκ j])
      have h5 := mul_le_mul_of_nonneg_right (hW1 j) (show 0 ≤ 38 * κ i by linarith [hκ i])
      have h6 := mul_le_mul_of_nonneg_right hW2 (show 0 ≤ 940 * (L i j + κ i * κ j) by linarith)
      linarith
    have e4 : wt₂ (fun C => ∑ l ∈ N, Atom.spr u {u, l} (9 / 64 * p l) (gl l) C) i j
        ≤ 9 / 8 * (p i * (38 * κ j) + p j * (38 * κ i) + Pp * (940 * (L i j + κ i * κ j))) := by
      have h1 : wt₂ (fun C => ∑ l ∈ N, Atom.spr u {u, l} (9 / 64 * p l) (gl l) C) i j
          = ∑ l ∈ N, wt₂ (Atom.spr u {u, l} (9 / 64 * p l) (gl l)) i j := by
        simp only [wt₂, sum_mul]; exact sum_comm
      rw [h1]
      have h2 : ∀ l ∈ N, wt₂ (Atom.spr u {u, l} (9 / 64 * p l) (gl l)) i j
          ≤ 9 / 8 * ((p l * if l = i then (1 : ℝ) else 0) * (38 * κ j)
            + (p l * if l = j then (1 : ℝ) else 0) * (38 * κ i)
            + p l * (940 * (L i j + κ i * κ j))) := fun l hl => by
        refine (Atom.wt₂_spr (by linarith [hp0 l]) (ml l hl).h0 ((ml l hl).h1 i) ((ml l hl).h1 j)
          ((ml l hl).h2 i j hij) hi hj).trans ?_
        rw [hpair l hl, mpair i l hi, mpair j l hj]
        have h3 : (if l = i then (1 : ℝ) else 0) * (if l = j then (1 : ℝ) else 0) = 0 := by
          by_cases h : l = i
          · subst h; simp [hij]
          · simp [h]
        rw [h3]
        exact le_of_eq (by ring)
      refine (sum_le_sum h2).trans ?_
      rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul]
      have h4 := mul_le_mul_of_nonneg_right (hpsum i) (show 0 ≤ 38 * κ j by linarith [hκ j])
      have h5 := mul_le_mul_of_nonneg_right (hpsum j) (show 0 ≤ 38 * κ i by linarith [hκ i])
      linarith
    rw [wt₂_add, hωΔ, wt₂_add, wt₂_add]
    have m0 : 0 ≤ ∑ B ∈ 𝔅, ω B * (memb i B * memb j B) := sum_nonneg fun B _ =>
      mul_nonneg (hω0 B) (mul_nonneg (memb_nonneg _ _) (memb_nonneg _ _))
    have n1 := mul_nonneg (wt₂_nonneg hω0 u i) (hκ j)
    have n2 := mul_nonneg (wt₂_nonneg hω0 u j) (hκ i)
    have n3 := mul_nonneg (hp0 i) (hκ j)
    have n4 := mul_nonneg (hp0 j) (hκ i)
    have n5 := mul_nonneg hσ0 (add_nonneg hLij hG)
    have n6 := mul_nonneg hW0 (add_nonneg hLij hG)
    have n7 := mul_nonneg hPp0 (add_nonneg hLij hG)
    linarith
  · -- the unary parts
    intro i hi a
    have e0 : una (fun x => (eu u F₁ x + (c₁ + Real.log (site u s₁ (fac u F₁ M₁ N) x)))
        - (eu u F₀ x + (c₀ + Real.log (site u s₀ (fac u F₀ M₀ N) x)))) i a
          - una (fun x => F₁ x - F₀ x) i a
        = una (fun x => Real.log (site u s₁ (fac u F₁ M₁ N) x)
          - Real.log (site u s₀ (fac u F₀ M₀ N) x)) i a := by
      have h1 := una_eu hi F₁ a
      have h2 := una_eu hi F₀ a
      simp only [una, expect_sub_distrib, expect_add_distrib, Fintype.expect_const] at h1 h2 ⊢
      linarith
    rw [e0]
    refine (AΔ'.una_le i a).trans ?_
    have hκi := hκ i
    have e2 : wt₁ (Atom.spr u {u} σ ga) i ≤ σ * (38 * κ i) := by
      refine (Atom.wt₁_spr hσ0 ma.h0 (ma.h1 i) hi).trans (le_of_eq ?_)
      rw [hsing, msing i hi]; ring
    have e3 : wt₁ (fun C => ∑ B ∈ 𝔅, Atom.spr u B (9 / 2 * an (d B)) gH C) i
        ≤ 9 / 16 * (wt₂ ω u i * (3 / 2) + W * (38 * κ i)) := by
      have h1 : wt₁ (fun C => ∑ B ∈ 𝔅, Atom.spr u B (9 / 2 * an (d B)) gH C) i
          = ∑ B ∈ 𝔅, wt₁ (Atom.spr u B (9 / 2 * an (d B)) gH) i := by
        simp only [wt₁, sum_mul]; exact sum_comm
      rw [h1]
      have h2 : ∀ B ∈ 𝔅, wt₁ (Atom.spr u B (9 / 2 * an (d B)) gH) i
          ≤ 9 / 16 * ((ω B * memb i B) * (3 / 2) + ω B * (38 * κ i)) := fun B hB => by
        refine (Atom.wt₁_spr (by linarith [an_nonneg (f := d B)]) mH.h0 (mH.h1 i) hi).trans ?_
        have hi0 := memb_nonneg i B
        have h3 : 0 ≤ memb i B * (3 / 2) + 38 * κ i := by positivity
        refine (mul_le_mul_of_nonneg_right (hcard B hB) h3).trans (le_of_eq (by ring))
      refine (sum_le_sum h2).trans ?_
      rw [← mul_sum, sum_add_distrib, ← sum_mul, ← sum_mul]
      have h6 := mul_le_mul_of_nonneg_right hW2 (show 0 ≤ 38 * κ i by linarith)
      linarith [hW1 i]
    have e4 : wt₁ (fun C => ∑ l ∈ N, Atom.spr u {u, l} (9 / 64 * p l) (gl l) C) i
        ≤ 9 / 8 * (p i * (3 / 2) + Pp * (38 * κ i)) := by
      have h1 : wt₁ (fun C => ∑ l ∈ N, Atom.spr u {u, l} (9 / 64 * p l) (gl l) C) i
          = ∑ l ∈ N, wt₁ (Atom.spr u {u, l} (9 / 64 * p l) (gl l)) i := by
        simp only [wt₁, sum_mul]; exact sum_comm
      rw [h1]
      have h2 : ∀ l ∈ N, wt₁ (Atom.spr u {u, l} (9 / 64 * p l) (gl l)) i
          ≤ 9 / 8 * ((p l * if l = i then (1 : ℝ) else 0) * (3 / 2) + p l * (38 * κ i)) :=
        fun l hl => by
          refine (Atom.wt₁_spr (by linarith [hp0 l]) (ml l hl).h0 ((ml l hl).h1 i) hi).trans ?_
          rw [hpair l hl, mpair i l hi]
          exact le_of_eq (by ring)
      refine (sum_le_sum h2).trans ?_
      rw [← mul_sum, sum_add_distrib, ← sum_mul, ← sum_mul]
      linarith [hpsum i]
    rw [hωΔ, wt₁_add, wt₁_add]
    have n1 := wt₂_nonneg hω0 u i
    have n2 := hp0 i
    have n5 := mul_nonneg hσ0 hκi
    have n6 := mul_nonneg hW0 hκi
    have n7 := mul_nonneg hPp0 hκi
    linarith

end Step

end Outerplanar.Wecc.Dichotomy
