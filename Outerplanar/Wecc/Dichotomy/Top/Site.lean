/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Top.Dens
import Outerplanar.Wecc.Dichotomy.Top.Expo

/-!
# Averaging out one vertex

For a function `F` of the coordinates and a vertex `u`,

  `F x = eu u F x + una F u (x u) + inter u F x`,

where `eu u F` is the average over the coordinate at `u`, `una F u` is the centred function of the
coordinate at `u` and `inter u F` is the interaction of `u` with the other coordinates. The pair weight of
`F` is `pw F i j = wt₂ (arr Λ ∅ F) i j / Λ`.

`Site`: the interaction is bounded by `b`, and there are at most `q` further factors
`M j (x u) (x j)`, `j ∈ N`. The average `site x` over `x u` of `s (x u) * exp (inter u F x) * ∏ j ∈ N, M j` is
`1 + h` with `|h| ≤ 1 / 16`, and the weights of `h` are estimated by those of `F`
(`Site.wt₀_le`, `Site.wt₁_le`, `Site.wt₂_le`).

## Provenance

`Outerplanar/Wecc/QuadraticTopological.md`, §§3–5 (Codex). Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k]
  {Λ : ℕ} {F : (V → Fin k) → ℝ} {B : Finset V} {u i j : V}

/-! ### The three parts of a function -/

/-- The average over the coordinate at `u`. -/
noncomputable def eu (u : V) (F : (V → Fin k) → ℝ) (x : V → Fin k) : ℝ :=
  𝔼 i, F (Function.update x u i)

/-- The centred function of the coordinate at `v`. -/
noncomputable def una (F : (V → Fin k) → ℝ) (v : V) (i : Fin k) : ℝ :=
  𝔼 x, F (Function.update x v i) - 𝔼 x, F x

/-- The interaction of `u` with the other coordinates. -/
noncomputable def inter (u : V) (F : (V → Fin k) → ℝ) (x : V → Fin k) : ℝ :=
  F x - eu u F x - una F u (x u)

/-- The pair weight. -/
noncomputable def pw (Λ : ℕ) (F : (V → Fin k) → ℝ) (i j : V) : ℝ := wt₂ (arr Λ ∅ F) i j / Λ

theorem pw_nonneg (F : (V → Fin k) → ℝ) (i j : V) : 0 ≤ pw Λ F i j :=
  div_nonneg (wt₂_nonneg (arr_nonneg _ _) _ _) (by norm_num)

theorem pw_eq_zero {S : Finset V} (hF : Dep S F) (hj : j ∉ S) : pw Λ F i j = 0 := by
  rw [pw, wt₂, sum_eq_zero, zero_div]
  intro B _
  by_cases h : j ∈ B
  · rw [arr_eq_zero hF fun h' => hj (h' h), zero_mul]
  · simp [memb, h]

theorem dep_eu (u : V) (F : (V → Fin k) → ℝ) : Dep (univ.erase u) (eu u F) := fun x y h => by
  refine expect_congr rfl fun i _ => congrArg F (funext fun v => ?_)
  by_cases hv : v = u
  · subst hv; simp
  · simp [hv, h v (mem_erase.mpr ⟨hv, mem_univ _⟩)]

theorem Dep.eu {S : Finset V} (hF : Dep S F) : Dep (S.erase u) (eu u F) := fun x y h => by
  refine expect_congr rfl fun i _ => hF _ _ fun v hv => ?_
  by_cases hvu : v = u
  · subst hvu; simp
  · simp [hvu, h v (mem_erase.mpr ⟨hvu, hv⟩)]

theorem expect_eu (u : V) (F : (V → Fin k) → ℝ) : 𝔼 x, eu u F x = 𝔼 x, F x := (expect_update u F).symm

theorem una_avg (F : (V → Fin k) → ℝ) (v : V) : 𝔼 i, una F v i = 0 := by
  unfold una
  rw [expect_sub_distrib, Fintype.expect_const, expect_comm, ← expect_update, sub_self]

theorem dif_update (hu : u ∉ B) (i : Fin k) (x y : V → Fin k) :
    dif B (fun z => F (Function.update z u i)) x y = dif B F (Function.update x u i) y := by
  refine sum_congr rfl fun A hA => ?_
  rw [piecewise_update fun h => hu (mem_powerset.mp hA h)]

theorem dif_eu (hu : u ∉ B) (x y : V → Fin k) :
    dif B (eu u F) x y = 𝔼 i, dif B F (Function.update x u i) y := by
  have h1 : dif B (eu u F) x y = 𝔼 i, dif B (fun z => F (Function.update z u i)) x y :=
    dif_expect (fun (i : Fin k) z => F (Function.update z u i))
  rw [h1]
  exact expect_congr rfl fun i _ => dif_update hu i x y

/-- A function minus its average over the coordinate at `u`. -/
noncomputable def cen (u : V) (F : (V → Fin k) → ℝ) (x : V → Fin k) : ℝ := F x - eu u F x

theorem dif_cen (hu : u ∉ B) (x y : V → Fin k) :
    dif B (cen u F) x y = 𝔼 i, dif (insert u B) F x (Function.update y u i) := by
  have h1 : dif B (cen u F) x y = dif B F x y - dif B (eu u F) x y := dif_sub
  have h2 : ∀ (z : V → Fin k) i, dif B F z (Function.update y u i) = dif B F z y := fun z i =>
    dif_congr_right fun w hw => Function.update_of_ne (by rintro rfl; exact hu hw) _ _
  simp only [dif_insert hu, Function.update_self, h2]
  rw [h1, dif_eu hu, expect_sub_distrib, Fintype.expect_const]

/-- The centred function is controlled by the differences marked at `u`. -/
theorem nm_cen (hu : u ∉ B) : nm {u} B (cen u F) ≤ nm ∅ (insert u B) F := by
  have h1 : ∀ w, mx {u} B (cen u F) w
      ≤ condE (univ.erase (u, true)) (mx ∅ (insert u B) F) w := by
    intro w
    refine mx_le fun x y hx hy => ?_
    rw [dif_cen hu, condE_erase]
    refine (abs_expect_le _ _).trans (expect_le_expect fun i _ => abs_dif_le_mx (fun v hv => ?_)
      fun v hv => ?_)
    · rw [Function.update_of_ne (by simp)]
      exact hx v (by rw [union_empty, mem_insert] at hv; simpa [or_comm] using hv)
    · by_cases h : v = u
      · subst h; simp
      · rw [Function.update_of_ne h, Function.update_of_ne (by simp [h])]
        exact hy v ((mem_insert.mp hv).resolve_left h)
  refine nm_le fun o w => (condE_mono h1 w).trans ?_
  rw [condE_condE]
  exact condE_le_nm inter_subset_left w

theorem arr_cen [NeZero Λ] (hu : u ∉ B) : arr Λ {u} (cen u F) B ≤ arr Λ ∅ F (insert u B) / Λ := by
  rw [arr_of_disjoint (disjoint_singleton_right.mpr hu), arr_empty_left, card_insert_of_notMem hu,
    pow_succ]
  have := mul_le_mul_of_nonneg_left (nm_cen (F := F) hu) (show (0 : ℝ) ≤ (Λ : ℝ) ^ B.card by positivity)
  have hΛ : (0 : ℝ) < Λ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Λ)
  rw [le_div_iff₀ hΛ]
  linarith [mul_le_mul_of_nonneg_right this hΛ.le]

/-- Sums over the marks of the centred function. -/
theorem sum_cen_le [NeZero Λ] {φ : Finset V → ℝ} (hφ : ∀ B, 0 ≤ φ B) (hm : ∀ B, φ B ≤ φ (insert u B)) :
    ∑ B, arr Λ {u} (cen u F) B * φ B ≤ (∑ B, arr Λ ∅ F B * (memb u B * φ B)) / Λ := by
  have h1 : ∑ B, arr Λ {u} (cen u F) B * φ B = ∑ B with u ∉ B, arr Λ {u} (cen u F) B * φ B := by
    rw [sum_filter]
    refine sum_congr rfl fun B _ => ?_
    by_cases h : u ∈ B
    · rw [arr_of_not_disjoint fun h' => disjoint_singleton_right.mp h' h, zero_mul]
      simp [h]
    · simp [h]
  have h2 : ∑ B, arr Λ ∅ F B * (memb u B * φ B) = ∑ B with u ∈ B, arr Λ ∅ F B * φ B := by
    rw [sum_filter]
    exact sum_congr rfl fun B _ => by unfold memb; split_ifs <;> simp
  have h3 : ∑ B with u ∈ B, arr Λ ∅ F B * φ B
      = ∑ B with u ∉ B, arr Λ ∅ F (insert u B) * φ (insert u B) := by
    refine sum_nbij' (fun B => B.erase u) (fun B => insert u B) ?_ ?_ ?_ ?_ ?_
    · intro B _; simp
    · intro B _; simp
    · intro B hB; exact insert_erase (mem_filter.mp hB).2
    · intro B hB; exact erase_insert (mem_filter.mp hB).2
    · intro B hB; rw [insert_erase (mem_filter.mp hB).2]
  rw [h1, h2, h3, sum_div]
  refine sum_le_sum fun B hB => ?_
  refine (mul_le_mul (arr_cen (mem_filter.mp hB).2) (hm B) (hφ B)
    (div_nonneg (arr_nonneg _ _ _) (Nat.cast_nonneg Λ))).trans (le_of_eq (by ring))

theorem arr_inter_le (hB : B.Nonempty) : arr Λ {u} (inter u F) B ≤ arr Λ {u} (cen u F) B := by
  unfold arr
  split_ifs with h
  · refine mul_le_mul_of_nonneg_left (nm_mono_of fun w => mx_le fun x y hx hy => ?_) (by positivity)
    obtain ⟨v, hv⟩ := hB
    have h0 : dif B (fun z => una F u (z u)) x y = 0 :=
      dif_eq_zero (dep_coord (mem_singleton_self u) (una F u)) hv
        fun h' => disjoint_singleton_right.mp h (mem_singleton.mp h' ▸ hv)
    have e := dif_sub (B := B) (f := cen u F) (g := fun z => una F u (z u)) (x := x) (y := y)
    rw [h0, sub_zero] at e
    exact e ▸ abs_dif_le_mx hx hy
  · exact le_rfl

/-- Sums over the marks of the interaction. -/
theorem sum_inter_le [NeZero Λ] {φ : Finset V → ℝ} (h0 : φ ∅ = 0) (hφ : ∀ B, 0 ≤ φ B)
    (hm : ∀ B, φ B ≤ φ (insert u B)) :
    ∑ B, arr Λ {u} (inter u F) B * φ B ≤ (∑ B, arr Λ ∅ F B * (memb u B * φ B)) / Λ := by
  refine (sum_le_sum fun B _ => ?_).trans (sum_cen_le hφ hm)
  rcases B.eq_empty_or_nonempty with rfl | hne
  · rw [h0, mul_zero, mul_zero]
  · exact mul_le_mul_of_nonneg_right (arr_inter_le hne) (hφ B)

theorem memb_insert (i u : V) (B : Finset V) : memb i B ≤ memb i (insert u B) := by
  unfold memb
  by_cases h : i ∈ B
  · rw [ite_eq_left h, ite_eq_left (mem_insert_of_mem h)]
  · rw [ite_eq_right h]; split_ifs <;> norm_num

/-- The pair weight of the differences marked at `u`. -/
noncomputable def pw₃ (Λ : ℕ) (u : V) (F : (V → Fin k) → ℝ) (i j : V) : ℝ :=
  (∑ B, arr Λ ∅ F B * (memb u B * (memb i B * memb j B))) / Λ

theorem pw₃_nonneg (u : V) (F : (V → Fin k) → ℝ) (i j : V) : 0 ≤ pw₃ Λ u F i j :=
  div_nonneg (sum_nonneg fun _ _ => mul_nonneg (arr_nonneg _ _ _) (mul_nonneg (memb_nonneg _ _)
    (mul_nonneg (memb_nonneg _ _) (memb_nonneg _ _)))) (by norm_num)

/-- The pair weights at `u`. -/
noncomputable def pwu (Λ : ℕ) (u : V) (F : (V → Fin k) → ℝ) (i : V) : ℝ := if i = u then 0 else pw Λ F u i

theorem pwu_nonneg (i : V) : 0 ≤ pwu Λ u F i := by
  unfold pwu; split_ifs
  · exact le_rfl
  · exact pw_nonneg _ _ _

theorem wt₁_inter [NeZero Λ] (i : V) : wt₁ (arr Λ {u} (inter u F)) i ≤ pwu Λ u F i := by
  unfold pwu
  split_ifs with h
  · subst h
    refine le_of_eq (sum_eq_zero fun B _ => ?_)
    by_cases h : i ∈ B
    · rw [arr_of_not_disjoint fun h' => disjoint_singleton_right.mp h' h, zero_mul]
    · simp [memb, h]
  · exact sum_inter_le (by simp [memb]) (memb_nonneg i) (memb_insert i u)

theorem wt₂_inter [NeZero Λ] (i j : V) : wt₂ (arr Λ {u} (inter u F)) i j ≤ pw₃ Λ u F i j :=
  sum_inter_le (φ := fun B => memb i B * memb j B) (by simp [memb])
    (fun B => mul_nonneg (memb_nonneg _ _) (memb_nonneg _ _))
    fun B => mul_le_mul (memb_insert i u B) (memb_insert j u B) (memb_nonneg _ _) (memb_nonneg _ _)

theorem wt₀_le_sum {ω : Finset V → ℝ} (hω : ∀ T, 0 ≤ ω T) : wt₀ ω ≤ ω ∅ + ∑ i, wt₁ ω i := by
  have h1 : ∑ i, wt₁ ω i = ∑ T, ω T * ∑ i, memb i T := by
    simp only [wt₁, mul_sum]; exact sum_comm
  rw [h1, wt₀, ← add_sum_erase univ _ (mem_univ (∅ : Finset V)),
    ← add_sum_erase univ (fun T => ω T * ∑ i, memb i T) (mem_univ (∅ : Finset V))]
  have h2 : ω ∅ * ∑ i, memb i (∅ : Finset V) = 0 := by simp [memb]
  rw [h2, zero_add]
  refine add_le_add_right (sum_le_sum fun T hT => le_mul_of_one_le_right (hω T) ?_) _
  obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.mpr (ne_of_mem_erase hT)
  refine le_trans (le_of_eq ?_) (single_le_sum (fun i _ => memb_nonneg i T) (mem_univ v))
  simp [memb, hv]

/-- The average over the coordinate at `u` loses the differences marked at `u`. -/
theorem arr_eu (B : Finset V) : arr Λ ∅ (eu u F) B ≤ arr Λ ∅ F B - arr Λ ∅ F B * memb u B := by
  by_cases hu : u ∈ B
  · rw [arr_eq_zero (dep_eu u F) fun h => (mem_erase.mp (h hu)).1 rfl]
    simp [memb, hu]
  · have h1 : nm ∅ B (eu u F) ≤ nm ∅ B F := by
      refine nm_mono_of fun w => mx_le fun x y hx hy => ?_
      rw [dif_eu hu]
      refine (abs_expect_le _ _).trans ((expect_le_expect fun i _ => abs_dif_le_mx (R := ∅) (w := w)
        (fun v hv => ?_) hy).trans (le_of_eq (Fintype.expect_const _)))
      rw [Function.update_of_ne fun e => hu (by rw [← e]; simpa using hv)]
      exact hx v hv
    have h3 : memb u B = 0 := by simp [memb, hu]
    rw [h3, mul_zero, sub_zero, arr_empty_left, arr_empty_left]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)

theorem pw_eu (i j : V) : pw Λ (eu u F) i j ≤ pw Λ F i j - pw₃ Λ u F i j := by
  rw [pw, pw, pw₃, ← sub_div, wt₂, wt₂, ← sum_sub_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun B _ => ?_) (by norm_num)
  have := mul_le_mul_of_nonneg_right (arr_eu (Λ := Λ) (F := F) (u := u) B)
    (mul_nonneg (memb_nonneg i B) (memb_nonneg j B))
  linarith

/-! ### The average at the site -/

/-- The factors at `u`. -/
noncomputable def fac (u : V) (F : (V → Fin k) → ℝ) (M : V → Fin k → Fin k → ℝ) (N : Finset V)
    (x : V → Fin k) : ℝ :=
  Real.exp (inter u F x) * ∏ j ∈ N, M j (x u) (x j)

/-- The average over the coordinate at `u`. -/
noncomputable def site (u : V) (s : Fin k → ℝ) (J : (V → Fin k) → ℝ) (x : V → Fin k) : ℝ :=
  𝔼 i, s i * J (Function.update x u i)

theorem dep_site (u : V) (s : Fin k → ℝ) (J : (V → Fin k) → ℝ) : Dep (univ.erase u) (site u s J) :=
  fun x y h => by
    refine expect_congr rfl fun i _ => congrArg (fun z => s i * J z) (funext fun v => ?_)
    by_cases hv : v = u
    · subst hv; simp
    · simp [hv, h v (mem_erase.mpr ⟨hv, mem_univ _⟩)]

theorem arr_site {s : Fin k → ℝ} (hs0 : ∀ i, 0 ≤ s i) (hs : ∀ i, s i ≤ 2) (J : (V → Fin k) → ℝ)
    (B : Finset V) : arr Λ ∅ (site u s J) B ≤ 2 * arr Λ {u} J B := by
  by_cases hu : u ∈ B
  · rw [arr_eq_zero (dep_site u s J) fun h => (mem_erase.mp (h hu)).1 rfl]
    exact mul_nonneg zero_le_two (arr_nonneg _ _ _)
  have h1 : ∀ w, mx ∅ B (site u s J) w
      ≤ 2 * condE (univ.erase (u, false)) (mx {u} B J) w := by
    intro w
    refine mx_le fun x y hx hy => ?_
    have e : dif B (site u s J) x y = 𝔼 i, s i * dif B J (Function.update x u i) y := by
      have e1 : dif B (site u s J) x y
          = 𝔼 i, dif B (fun z => s i * J (Function.update z u i)) x y :=
        dif_expect (fun (i : Fin k) z => s i * J (Function.update z u i))
      rw [e1]
      refine expect_congr rfl fun i _ => ?_
      rw [dif_const_mul, dif_update hu]
    rw [e, condE_erase, mul_expect]
    refine (abs_expect_le _ _).trans (expect_le_expect fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (hs0 i)]
    refine mul_le_mul (hs i) (abs_dif_le_mx (fun v hv => ?_) fun v hv => ?_) (abs_nonneg _)
      zero_le_two
    · by_cases h : v = u
      · subst h; simp
      · rw [Function.update_of_ne h, Function.update_of_ne (by simp [h])]
        exact hx v (by simpa [h] using hv)
    · rw [Function.update_of_ne (by simp)]; exact hy v hv
  have h2 : nm ∅ B (site u s J) ≤ 2 * nm {u} B J := by
    refine nm_le fun o w => (condE_mono h1 w).trans ?_
    rw [condE_const_mul, condE_condE]
    exact mul_le_mul_of_nonneg_left (condE_le_nm inter_subset_left w) zero_le_two
  rw [arr_empty_left, arr_of_disjoint (disjoint_singleton_right.mpr hu)]
  have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (Λ : ℝ) ^ B.card by positivity)
  linarith

/-- The hypotheses at the vertex `u`. The number `σ` bounds the outgoing pair weight. -/
structure Site (u : V) (F : (V → Fin k) → ℝ) (M : V → Fin k → Fin k → ℝ) (N : Finset V)
    (s : Fin k → ℝ) (q : ℕ) (b : ℝ) : Prop where
  bd : ∀ x, |inter u F x| ≤ b
  b_le : b ≤ 1 / 128
  out : ∑ i, pwu 8 u F i + 48 / k * q ≤ 1 / 128
  adm : ∀ j ∈ N, Adm k (M j)
  notMem : u ∉ N
  card : N.card ≤ q
  s_nonneg : ∀ i, 0 ≤ s i
  s_le : ∀ i, s i ≤ 2
  s_avg : 𝔼 i, s i = 1

namespace Site

variable {M : V → Fin k → Fin k → ℝ} {N : Finset V} {s : Fin k → ℝ} {q : ℕ} {b : ℝ}
  (H : Site u F M N s q b)
include H

theorem b_nonneg : 0 ≤ b := (abs_nonneg _).trans (H.bd fun _ => 0)

theorem qk : 48 / k * (q : ℝ) ≤ 1 / 128 := by
  linarith [H.out, sum_nonneg fun i (_ : i ∈ (univ : Finset V)) => pwu_nonneg (Λ := 8) (u := u) (F := F) i]

theorem wt₀_inter_le : wt₀ (arr 8 {u} (inter u F)) ≤ b + ∑ i, pwu 8 u F i :=
  (wt₀_le_sum (arr_nonneg _ _)).trans
    (add_le_add (arr_empty_le H.bd) (sum_le_sum fun i _ => wt₁_inter i))

/-- The product of the matrices. -/
theorem typ_prod : Typ 8 {u} (fun x : V → Fin k => ∏ j ∈ N, M j (x u) (x j))
    (∑ _j ∈ N, (4 / k + 48 / k : ℝ)) (fun i => if i ∈ N then (48 / k : ℝ) else 0) fun _ _ => 0 := by
  have h := Typ.prod (R := {u}) (by simp) N fun j hj =>
    Typ.mat (V := V) (H.adm j hj) (u := u) (j := j) fun e => H.notMem (e ▸ hj)
  have hA : (fun i => ∑ j ∈ N, if i = j then (48 / k : ℝ) else 0)
      = fun i => if i ∈ N then (48 / k : ℝ) else 0 := by
    funext i; rw [sum_ite_eq]
  simpa only [sum_const_zero, hA] using h

theorem total_le : b + ∑ i, pwu 8 u F i + ∑ _j ∈ N, (4 / k + 48 / k : ℝ) ≤ 1 / 16 := by
  rw [sum_const, nsmul_eq_mul]
  have hN : (N.card : ℝ) ≤ q := by exact_mod_cast H.card
  have e1 : (N.card : ℝ) * (4 / k + 48 / k) ≤ q * (4 / k + 48 / k) :=
    mul_le_mul_of_nonneg_right hN (by positivity)
  have e2 : (q : ℝ) * (4 / k + 48 / k) = 13 / 12 * (48 / k * q) := by ring
  linarith [H.out, H.b_le, H.qk]

/-- The single weights at `u`, including the matrices. -/
theorem typ : Typ 8 {u} (fac u F M N) (1 / 16) (fun i => pwu 8 u F i + if i ∈ N then (48 / k : ℝ) else 0)
    (pw₃ 8 u F) := by
  have hR : ({u} : Finset V).card ≤ 1 := by simp
  have h1 : Typ 8 {u} (fun x => Real.exp (inter u F x)) (b + ∑ i, pwu 8 u F i) (pwu 8 u F) (pw₃ 8 u F) :=
    Typ.exp hR H.wt₀_inter_le wt₁_inter fun i j _ => wt₂_inter i j
  have h2 := h1.mul hR H.typ_prod
  have he := Real.exp_le_exp.mpr H.total_le
  simp only [add_zero] at h2
  refine ⟨h2.h0.trans he, fun i => (h2.h1 i).trans (mul_le_mul_of_nonneg_right he ?_),
    fun i j hij => (h2.h2 i j hij).trans (mul_le_mul_of_nonneg_right he ?_)⟩
  · exact add_nonneg (pwu_nonneg i) (by split_ifs <;> positivity)
  · refine add_nonneg (pw₃_nonneg _ _ _ _) (mul_nonneg ?_ ?_) <;>
      exact add_nonneg (pwu_nonneg _) (by split_ifs <;> positivity)

theorem site_eq (x : V → Fin k) : site u s (fac u F M N) x
    = 𝔼 i, s i * ker (inter u F) M N u i x := by
  refine expect_congr rfl fun i _ => ?_
  rw [fac, ker, Function.update_self]
  congr 2
  exact prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (by rintro rfl; exact H.notMem hj)]

/-- **The average is close to one.** -/
theorem abs_sub_one_le (x : V → Fin k) : |site u s (fac u F M N) x + -1| ≤ 1 / 16 := by
  have hb0 := H.b_nonneg
  have hb := H.b_le
  have hq := H.qk
  have hq0 : 0 ≤ 48 / k * (q : ℝ) := by positivity
  rw [H.site_eq, abs_le]
  constructor
  · have h1 : ∀ i, s i * (Real.exp (-b) * (1 - ∑ j ∈ N, |M j i (x j) - 1|))
        ≤ s i * ker (inter u F) M N u i x := fun i =>
      mul_le_mul_of_nonneg_left (le_ker H.bd H.adm i x) (H.s_nonneg i)
    have h2 := expect_le_expect fun i (_ : i ∈ (univ : Finset (Fin k))) => h1 i
    have h3 : 𝔼 i, s i * (Real.exp (-b) * (1 - ∑ j ∈ N, |M j i (x j) - 1|))
        = Real.exp (-b) * (1 - ∑ j ∈ N, 𝔼 i, s i * |M j i (x j) - 1|) := by
      have e : 1 - ∑ j ∈ N, 𝔼 i, s i * |M j i (x j) - 1|
          = 𝔼 i, (s i - ∑ j ∈ N, s i * |M j i (x j) - 1|) := by
        rw [expect_sub_distrib, H.s_avg, expect_sum_comm]
      rw [e, mul_expect]
      refine expect_congr rfl fun i _ => ?_
      rw [← mul_sum]; ring
    have h4 : ∑ j ∈ N, 𝔼 i, s i * |M j i (x j) - 1| ≤ 48 / k * q := by
      have h5 : ∀ j ∈ N, 𝔼 i, s i * |M j i (x j) - 1| ≤ 48 / k := fun j hj => by
        have h6 : 𝔼 i, s i * |M j i (x j) - 1| ≤ 𝔼 i, 2 * |M j i (x j) - 1| :=
          expect_le_expect fun i _ => mul_le_mul_of_nonneg_right (H.s_le i) (abs_nonneg _)
        rw [← mul_expect] at h6
        have h7 := (H.adm j hj).expect_dev_col (x j)
        have h8 : (48 / k : ℝ) = 16 * (3 / k) := by ring
        have h9 : (0 : ℝ) ≤ 3 / k := by positivity
        linarith
      refine (sum_le_sum h5).trans ?_
      rw [sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast H.card) (by positivity)
    rw [h3] at h2
    have h5 := Real.add_one_le_exp (-b)
    have h6 : (1 - 1 / 128) * (1 - 1 / 128)
        ≤ Real.exp (-b) * (1 - ∑ j ∈ N, 𝔼 i, s i * |M j i (x j) - 1|) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (Real.exp_pos _).le
    linarith
  · have h1 : 𝔼 i, s i * ker (inter u F) M N u i x ≤ 𝔼 i, s i * Real.exp (b + 4 * q / k) :=
      expect_le_expect fun i _ => mul_le_mul_of_nonneg_left (ker_le H.bd H.adm H.card i x)
        (H.s_nonneg i)
    rw [← expect_mul, H.s_avg, one_mul] at h1
    have h2 : 4 * (q : ℝ) / k = 1 / 12 * (48 / k * q) := by ring
    have h3 : 0 ≤ b + 4 * q / k := by positivity
    have h4 := (abs_le.mp (Real.abs_exp_sub_one_le (x := b + 4 * q / k)
      (by rw [abs_of_nonneg h3]; linarith))).2
    rw [abs_of_nonneg h3] at h4
    linarith

/-- The weights of the average minus one. -/
theorem arr_le {B : Finset V} (hB : B ≠ ∅) :
    arr 8 ∅ (fun x => site u s (fac u F M N) x + -1) B ≤ 2 * arr 8 {u} (fac u F M N) B := by
  refine (arr_add _ _ B).trans ?_
  rw [arr_const _ hB, add_zero]
  exact arr_site H.s_nonneg H.s_le _ B

theorem exp_le : Real.exp (1 / 16) ≤ 2 := by
  have h := (abs_le.mp (Real.abs_exp_sub_one_le (x := 1 / 16) (by norm_num [abs_of_pos]))).2
  norm_num [abs_of_pos] at h ⊢
  linarith

theorem wt₁_le (i : V) : wt₁ (arr 8 ∅ fun x => site u s (fac u F M N) x + -1) i
    ≤ 4 * (pwu 8 u F i + if i ∈ N then (48 / k : ℝ) else 0) := by
  have h1 : wt₁ (arr 8 ∅ fun x => site u s (fac u F M N) x + -1) i
      ≤ wt₁ (fun B => 2 * arr 8 {u} (fac u F M N) B) i := by
    refine sum_le_sum fun B _ => ?_
    rcases eq_or_ne B ∅ with rfl | hB
    · simp [memb]
    · exact mul_le_mul_of_nonneg_right (H.arr_le hB) (memb_nonneg _ _)
  rw [wt₁_mul] at h1
  have h2 := H.typ.h1 i
  have h3 := mul_le_mul_of_nonneg_right H.exp_le
    (add_nonneg (pwu_nonneg (Λ := 8) (u := u) (F := F) i) (show (0 : ℝ) ≤ if i ∈ N then (48 / k : ℝ) else 0 by
      split_ifs <;> positivity))
  linarith

theorem wt₂_le (hij : i ≠ j) : wt₂ (arr 8 ∅ fun x => site u s (fac u F M N) x + -1) i j
    ≤ 4 * (pw₃ 8 u F i j + (pwu 8 u F i + if i ∈ N then (48 / k : ℝ) else 0)
      * (pwu 8 u F j + if j ∈ N then (48 / k : ℝ) else 0)) := by
  have h1 : wt₂ (arr 8 ∅ fun x => site u s (fac u F M N) x + -1) i j
      ≤ wt₂ (fun B => 2 * arr 8 {u} (fac u F M N) B) i j := by
    refine sum_le_sum fun B _ => ?_
    rcases eq_or_ne B ∅ with rfl | hB
    · simp [memb]
    · exact mul_le_mul_of_nonneg_right (H.arr_le hB) (mul_nonneg (memb_nonneg _ _) (memb_nonneg _ _))
  rw [wt₂_mul] at h1
  have h2 := H.typ.h2 i j hij
  have h0 : ∀ i, 0 ≤ pwu 8 u F i + if i ∈ N then (48 / k : ℝ) else 0 := fun i =>
    add_nonneg (pwu_nonneg i) (by split_ifs <;> positivity)
  have h3 := mul_le_mul_of_nonneg_right H.exp_le
    (add_nonneg (pw₃_nonneg (Λ := 8) u F i j) (mul_nonneg (h0 i) (h0 j)))
  linarith

theorem wt₀_le : wt₀ (arr 8 ∅ fun x => site u s (fac u F M N) x + -1) ≤ 1 / 4 := by
  refine (wt₀_le_sum (arr_nonneg _ _)).trans ?_
  have h1 := arr_empty_le (Λ := 8) (R := ∅) H.abs_sub_one_le
  have h2 := sum_le_sum fun i (_ : i ∈ (univ : Finset V)) => H.wt₁_le i
  rw [← mul_sum, sum_add_distrib] at h2
  have h3 : ∑ i, (if i ∈ N then (48 / k : ℝ) else 0) ≤ 48 / k * q := by
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast H.card) (by positivity)
  linarith [H.out]

end Site

end Outerplanar.Wecc.Dichotomy
