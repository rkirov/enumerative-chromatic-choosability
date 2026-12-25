/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Top.LongWalks
import Outerplanar.Wecc.Dichotomy.Top.WideLog

/-!
# The interaction at the next vertex from all earlier steps

`Hist G h m F ℓ l`: the information kept about the elimination of the vertices in `m`. Here `ℓ a` is the
logarithm of the average at the vertex `a`, and `l a i j` is the pair weight deleted when `a` was averaged
out. The interaction of the current function at a vertex is the sum of the interactions of the projections of the
`ℓ a` (`Hist.expand`).

* `Hist.abs_inter_le`: the interaction at the next vertex is bounded by `clo k h t q`, whose main term is a
  constant times `q ^ 2 / k`. An earlier vertex `a` which is joined both to the next vertex `u` and to
  a vertex still to come is estimated once, by the change of `ℓ a` with the label at `u`. All other
  contributions come from walks of length at least three or have the small factor `1 / h ^ 2`.
* `Hist.cons`: the information for one more vertex.

## Provenance

`Outerplanar/Wecc/LogTopological.md`, §§4–5 (Codex). Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k] {G : SimpleGraph V}
  {F f : (V → Fin k) → ℝ} {S B : Finset V} {u v w i j a : V} {m : List V} {t q h : ℕ} {z : ℝ}

/-! ### The vertices eliminated before a given one -/

/-- The part of the list after `a`, that is, the vertices eliminated before `a`. -/
def aft : List V → V → List V
  | [], _ => []
  | b :: l, a => if a = b then l else aft l a

theorem aft_self (v : V) (m : List V) : aft (v :: m) v = m := by simp [aft]

theorem aft_ne (h : a ≠ v) (m : List V) : aft (v :: m) a = aft m a := by simp [aft, h]

theorem aft_spec : ∀ {m : List V}, m.Nodup → CellList G q m → a ∈ m →
    (a :: aft m a).Nodup ∧ CellList G q (a :: aft m a) ∧ ∀ w ∈ aft m a, w ∈ m
  | [], _, _, ha => absurd ha List.not_mem_nil
  | b :: l, hn, hc, ha => by
    by_cases h : a = b
    · subst h
      rw [aft_self]
      exact ⟨hn, hc, fun w hw => List.mem_cons_of_mem _ hw⟩
    · rw [aft_ne h]
      obtain ⟨h1, h2, h3⟩ := aft_spec (List.nodup_cons.mp hn).2 hc.1 ((List.mem_cons.mp ha).resolve_left h)
      exact ⟨h1, h2, fun w hw => List.mem_cons_of_mem _ (h3 w hw)⟩

theorem sum_aft (hv : v ∉ m) (φ : V → List V → ℝ) : ∑ a ∈ (v :: m).toFinset, φ a (aft (v :: m) a)
    = φ v m + ∑ a ∈ m.toFinset, φ a (aft m a) := by
  rw [List.toFinset_cons, sum_insert (by simpa using hv), aft_self]
  congr 1
  exact sum_congr rfl fun a ha => by
    rw [aft_ne (by rintro rfl; exact hv (List.mem_toFinset.mp ha))]

theorem R_sub_eq (z : ℝ) (hn : m.Nodup) (i j : V) : R G z univ m i j - adjR G i j
    = ∑ a ∈ m.toFinset, z * (R G z univ (aft m a) i a * R G z univ (aft m a) a j) := by
  induction m with
  | nil => simp [R]
  | cons v m ih =>
    obtain ⟨hv, hn⟩ := List.nodup_cons.mp hn
    rw [sum_aft hv fun a l => z * (R G z univ l i a * R G z univ l a j), ← ih hn, LongWalks.step]
    ring

theorem excess_eq (z : ℝ) (hn : m.Nodup) (i j : V) : LongWalks.excess G z m i j
    = ∑ a ∈ m.toFinset, (R G z univ (aft m a) i a * R G z univ (aft m a) a j - adjR G i a * adjR G a j) := by
  induction m with
  | nil => simp [LongWalks.excess]
  | cons v m ih =>
    obtain ⟨hv, hn⟩ := List.nodup_cons.mp hn
    rw [sum_aft hv fun a l => R G z univ l i a * R G z univ l a j - adjR G i a * adjR G a j, ← ih hn,
      LongWalks.excess]
    ring

/-! ### Interactions of averages -/

theorem inter_add (u : V) (F g : (V → Fin k) → ℝ) (x : V → Fin k) :
    inter u (fun x => F x + g x) x = inter u F x + inter u g x := by
  simp only [inter, eu, una, expect_add_distrib]; ring

theorem inter_const (u : V) (c : ℝ) (x : V → Fin k) : inter u (fun _ => c) x = 0 := by
  simp only [inter, eu, una, Fintype.expect_const]; ring

theorem inter_eu (huv : u ≠ v) (F : (V → Fin k) → ℝ) (x : V → Fin k) :
    inter u (eu v F) x = eu v (inter u F) x := by
  have h1 : eu u (eu v F) x = eu v (eu u F) x := by
    simp only [eu]
    rw [expect_comm]
    exact expect_congr rfl fun i _ => expect_congr rfl fun j _ => by rw [Function.update_comm huv]
  have h2 : eu v (inter u F) x = eu v F x - eu v (eu u F) x - una F u (x u) := by
    change 𝔼 i, (F (Function.update x v i) - eu u F (Function.update x v i)
      - una F u (Function.update x v i u)) = _
    simp only [expect_sub_distrib, Function.update_of_ne huv, Fintype.expect_const]
    rfl
  rw [h2, inter, h1, una_eu huv]

theorem eu_eq_condE (v : V) (F : (V → Fin k) → ℝ) : eu v F = condE (univ.erase v) F :=
  funext fun x => (condE_erase v F x).symm

theorem eu_condE (v : V) (S : Finset V) (F : (V → Fin k) → ℝ) :
    eu v (condE S F) = condE (S.erase v) F := by
  rw [eu_eq_condE, condE_condE]
  congr 1
  ext w; simp [mem_erase]

/-- The interaction is controlled by the changes with the label at the vertex. -/
theorem abs_inter_le_osc {K : ℝ} (h : ∀ x c c', |f (Function.update x u c) - f (Function.update x u c')| ≤ K)
    (x : V → Fin k) : |inter u f x| ≤ 2 * K := by
  rw [inter_eq_expect]
  refine (abs_expect_le _ _).trans ((expect_le_expect fun i' _ => (abs_expect_le _ _).trans
    (expect_le_expect fun y _ => ?_)).trans (le_of_eq ((expect_congr rfl fun _ _ =>
      Fintype.expect_const (2 * K)).trans (Fintype.expect_const _))))
  have h1 := h x (x u) i'
  rw [Function.update_eq_self] at h1
  refine (abs_sub _ _).trans ?_
  linarith [h y (x u) i']

/-- Averaging over other coordinates does not increase the norms. -/
theorem nm_condE_le (hB : B ⊆ S) (f : (V → Fin k) → ℝ) : nm ∅ B (condE S f) ≤ nm ∅ B f := by
  refine nm_mono_of fun w => mx_le fun x y hx hy => ?_
  have h1 : dif B (condE S f) x y = 𝔼 z, dif B f (S.piecewise x z) y := by
    have e : dif B (condE S f) x y = 𝔼 z, dif B (fun x => f (S.piecewise x z)) x y :=
      dif_expect (fun (z : V → Fin k) x => f (S.piecewise x z))
    rw [e]
    refine expect_congr rfl fun z _ => sum_congr rfl fun A hA => ?_
    refine congrArg (fun z => (-1) ^ A.card * f z) (funext fun v => ?_)
    by_cases hv : v ∈ A
    · simp [hv, hB (mem_powerset.mp hA hv)]
    · by_cases hS : v ∈ S <;> simp [hv, hS]
  rw [h1]
  refine (abs_expect_le _ _).trans ((expect_le_expect fun z _ => abs_dif_le_mx (R := ∅) (w := w)
    (fun v hv => ?_) hy).trans (le_of_eq (Fintype.expect_const _)))
  rw [piecewise_eq_of_mem _ _ _ (hB (by simpa using hv))]
  exact hx v hv

/-! ### The history -/

/-- The rate of the pair recursion. -/
noncomputable def zh (k h : ℕ) : ℝ := 1584 * h ^ 2 / k

/-- The weight of a matrix at the scale `8 * h ^ 3`. -/
noncomputable def rh (k h : ℕ) : ℝ := 48 * h ^ 3 / k

theorem zh_nonneg : 0 ≤ zh k h := by unfold zh; positivity

theorem rh_nonneg : 0 ≤ rh k h := by unfold rh; positivity

/-- The information about the steps for the vertices in `m`. -/
structure Hist (G : SimpleGraph V) (h : ℕ) (m : List V) (F : (V → Fin k) → ℝ)
    (ℓ : V → (V → Fin k) → ℝ) (l : V → V → V → ℝ) : Prop where
  l_nonneg : ∀ a i j, 0 ≤ l a i j
  pair : ∀ i ∈ rest m, ∀ j ∈ rest m, i ≠ j →
    pw (8 * h ^ 3) F i j + (1 - 1 / (h : ℝ) ^ 2) * ∑ a ∈ m.toFinset, l a i j
      ≤ rh k h * (R G (zh k h) univ m i j - adjR G i j)
  expand : ∀ u ∈ rest m, ∀ x, inter u F x = ∑ a ∈ m.toFinset, inter u (condE (rest m) (ℓ a)) x
  log : ∀ a ∈ m, ∀ i ∈ rest m, ∀ j ∈ rest m, i ≠ j → pw (8 * h ^ 3) (ℓ a) i j
    ≤ 1 / (h : ℝ) ^ 2 * l a i j
      + rh k h * (zh k h * (R G (zh k h) univ (aft m a) i a * R G (zh k h) univ (aft m a) a j))
  osc : ∀ a ∈ m, ∀ T ⊆ rest m, ∀ w ∈ T, ∀ x c c',
    |condE T (ℓ a) (Function.update x w c) - condE T (ℓ a) (Function.update x w c')|
      ≤ 96 / k + 336 * h / k * ∑ j ∈ T, (R G (zh k h) univ (aft m a) a j - adjR G a j)

/-- The bound for the interaction at the next vertex. -/
noncomputable def clo (k h t q : ℕ) : ℝ :=
  16 * q ^ 2 * (192 / k + 5376 * h * zh k h * t / k) + 256 * zh k h * q ^ 3 * (672 * h / k + 6 * zh k h)
    + 304128 * q ^ 2 / k

/-- The numerical hypotheses. -/
structure LogNum (k h t q : ℕ) : Prop where
  two_le : 2 ≤ h
  small : Small (zh k h) t q
  mean : 192 * h * zh k h * q ^ 2 / k + 6 * q / k ≤ 1 / 64
  out : 4 * h * (rh k h * (16 * zh k h * q ^ 2) + q * (4 / k + rh k h)) ≤ 7 / 32
  close : clo k h t q ≤ Real.log h

namespace LogNum

variable (N : LogNum k h t q)
include N

theorem h_pos : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by have := N.two_le; omega)

theorem h_two : (2 : ℝ) ≤ h := by exact_mod_cast N.two_le

theorem inv_le : 1 / (h : ℝ) ^ 2 ≤ 1 / 4 := by
  have := N.h_two
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

theorem scale_ne : NeZero (8 * h ^ 3) := ⟨by have := N.two_le; positivity⟩

theorem z_pos : 0 < zh k h := by
  have := N.h_pos
  have : (0 : ℝ) < k := k_pos
  unfold zh; positivity

/-- The outgoing weight. -/
theorem fwd (hG : ¬ HasTopK2t G t) (hn : (v :: m).Nodup) (hc : CellList G q (v :: m)) :
    ∑ w ∈ (rest m).erase v, (R G (zh k h) univ m v w - adjR G v w) ≤ 16 * zh k h * q ^ 2 := by
  have h1 := (fwd_le hG N.small hn hc).1
  rw [rest_cons] at h1
  have h2 := mul_le_mul_of_nonneg_left N.small.t_le
    (show 0 ≤ 8 * zh k h * q by have := N.z_pos; positivity)
  linarith

end LogNum

namespace Hist

variable {ℓ : V → (V → Fin k) → ℝ} {l : V → V → V → ℝ}

theorem nil (a : V → Fin k → ℝ) : Hist G h [] (field a) (fun _ _ => 0) fun _ _ _ => 0 where
  l_nonneg _ _ _ := le_rfl
  pair i _ j _ hij := by rw [pw_field hij]; simp [R]
  expand u _ x := by
    rw [List.toFinset_nil, sum_empty]
    refine abs_eq_zero.mp (le_antisymm ?_ (abs_nonneg _))
    refine (abs_inter_le_nm (S := univ) (fun x y h => by rw [funext fun v => h v (mem_univ v)]) u x).trans
      (le_of_eq ?_)
    rw [sum_eq_zero, mul_zero]
    exact fun j hj => nm_field (ne_of_mem_erase hj).symm (by simp) (by simp)
  log a ha := absurd ha List.not_mem_nil
  osc a ha := absurd ha List.not_mem_nil

variable (H : Hist G h m F ℓ l) (N : LogNum k h t q)
include H N

theorem pw_le (hi : i ∈ rest m) (hj : j ∈ rest m) (hij : i ≠ j) :
    pw (8 * h ^ 3) F i j ≤ rh k h * (R G (zh k h) univ m i j - adjR G i j) := by
  have h1 := H.pair i hi j hj hij
  have h2 : 0 ≤ (1 - 1 / (h : ℝ) ^ 2) * ∑ a ∈ m.toFinset, l a i j :=
    mul_nonneg (by linarith [N.inv_le]) (sum_nonneg fun a _ => H.l_nonneg a i j)
  linarith

theorem nm_le_walk (hi : i ∈ rest m) (hj : j ∈ rest m) (hij : i ≠ j) :
    nm ∅ {i, j} F ≤ 6 / k * (R G (zh k h) univ m i j - adjR G i j) := by
  have := N.scale_ne
  have hh := N.h_pos
  refine (nm_pair_scale (8 * h ^ 3) F hij).trans ?_
  have h8 : (0 : ℝ) < ((8 * h ^ 3 : ℕ) : ℝ) := by push_cast; positivity
  rw [div_le_iff₀ h8]
  refine (H.pw_le N hi hj hij).trans (le_of_eq ?_)
  unfold rh; push_cast; ring

/-- **The interaction at the next vertex.** -/
theorem abs_inter_le (hG : ¬ HasTopK2t G t) (hn : (u :: m).Nodup) (hc : CellList G q (u :: m))
    (x : V → Fin k) : |inter u F x| ≤ clo k h t q := by
  have hk : (0 : ℝ) < k := k_pos
  have hh := N.h_pos
  have hz := N.z_pos
  have hr : 0 ≤ rh k h := rh_nonneg
  obtain ⟨hum, hnm⟩ := List.nodup_cons.mp hn
  have hu : u ∈ rest m := mem_rest.mpr hum
  set S := rest m with hS
  set z := zh k h with hzdef
  set Rw : V → V → V → ℝ := fun a i j => R G z univ (aft m a) i j with hRw
  set K₁ : ℝ := 192 / k + 5376 * h * z * t / k with hK₁
  set K₂ : ℝ := 672 * h / k + 6 * z with hK₂
  set K₃ : ℝ := k / (8 * h ^ 5) with hK₃
  have hK1 : 0 ≤ K₁ := by positivity
  have hK3 : 0 ≤ K₃ := by positivity
  -- one earlier vertex
  have key : ∀ a ∈ m, |inter u (condE S (ℓ a)) x| ≤ ∑ j ∈ S.erase u, (K₁ * (adjR G u a * adjR G a j)
      + K₂ * (Rw a u a * Rw a a j - adjR G u a * adjR G a j) + K₃ * l a u j) := by
    intro a ha
    obtain ⟨s1, s2, s3⟩ := aft_spec hnm hc.1 ha
    have hal := (List.nodup_cons.mp s1).1
    have hua : u ≠ a := by rintro rfl; exact hum ha
    have hul : u ∉ aft m a := fun h' => hum (s3 u h')
    have e0 : ∀ i j, 0 ≤ adjR G i j := adjR_nonneg
    have r0 : ∀ i j, adjR G i j ≤ Rw a i j := adjR_le_R hz.le _ _
    have pp : ∀ j, 0 ≤ Rw a u a * Rw a a j - adjR G u a * adjR G a j := fun j =>
      sub_nonneg.mpr (mul_le_mul (r0 _ _) (r0 _ _) (e0 _ _) ((e0 _ _).trans (r0 _ _)))
    have l0 : ∀ j, 0 ≤ K₃ * l a u j := fun j => mul_nonneg hK3 (H.l_nonneg a u j)
    by_cases hA : G.Adj u a ∧ ∃ j ∈ S.erase u, G.Adj a j
    · obtain ⟨hA1, j₀, hj₀, hA2⟩ := hA
      have e1 : adjR G u a = 1 := by simp [adjR, hA1]
      have hosc : ∀ x c c', |condE S (ℓ a) (Function.update x u c) - condE S (ℓ a) (Function.update x u c')|
          ≤ 96 / k + 336 * h / k * (8 * z * t
            + ∑ j ∈ S.erase u, (Rw a u a * Rw a a j - adjR G u a * adjR G a j)) := by
        intro x c c'
        refine (H.osc a ha S subset_rfl u hu x c c').trans ?_
        refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
        rw [← add_sum_erase _ _ hu]
        refine add_le_add ?_ (sum_le_sum fun j _ => ?_)
        · have := R_le hG N.small (List.nodup_cons.mp s1).2 s2.1 hua.symm hal hul
          linarith
        · have h1 : 1 ≤ Rw a u a := by rw [← e1]; exact r0 _ _
          rw [e1, one_mul]
          exact sub_le_sub_right (le_mul_of_one_le_left ((e0 a j).trans (r0 a j)) h1) _
      refine (abs_inter_le_osc hosc x).trans ?_
      have h1 : (1 : ℝ) ≤ ∑ j ∈ S.erase u, adjR G u a * adjR G a j := by
        refine le_trans (le_of_eq ?_) (single_le_sum (f := fun j => adjR G u a * adjR G a j)
          (fun j _ => mul_nonneg (e0 _ _) (e0 _ _)) hj₀)
        rw [e1, one_mul]; simp [adjR, hA2]
      have h2 : 0 ≤ ∑ j ∈ S.erase u, (Rw a u a * Rw a a j - adjR G u a * adjR G a j) :=
        sum_nonneg fun j _ => pp j
      have h3 : 0 ≤ ∑ j ∈ S.erase u, K₃ * l a u j := sum_nonneg fun j _ => l0 j
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum (f := fun j => adjR G u a * adjR G a j),
        ← mul_sum (f := fun j => Rw a u a * Rw a a j - adjR G u a * adjR G a j)]
      set X := ∑ j ∈ S.erase u, (Rw a u a * Rw a a j - adjR G u a * adjR G a j)
      have h4 := mul_le_mul_of_nonneg_left h1 hK1
      have h5 : 2 * (96 / k + 336 * h / k * (8 * z * t + X)) = K₁ * 1 + 672 * h / k * X := by
        rw [hK₁]; ring
      have h6 : 672 * h / k * X ≤ K₂ * X := by
        rw [hK₂]
        exact mul_le_mul_of_nonneg_right (by linarith) h2
      linarith
    · -- only walks of length at least three
      have e1 : ∀ j ∈ S.erase u, adjR G u a * adjR G a j = 0 := fun j hj => by
        rw [not_and_or] at hA
        rcases hA with hA | hA
        · rw [adjR_eq_zero hA, zero_mul]
        · rw [adjR_eq_zero fun h' => hA ⟨j, hj, h'⟩, mul_zero]
      refine (abs_inter_le_nm (dep_condE S (ℓ a)) u x).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      obtain ⟨hju, hjS⟩ := mem_erase.mp hj
      have := N.scale_ne
      have h1 := (nm_condE_le (S := S) (B := {u, j}) (by
        intro w hw
        rcases (by simpa using hw : w = u ∨ w = j) with rfl | rfl
        · exact hu
        · exact hjS) (ℓ a)).trans (nm_pair_scale (8 * h ^ 3) (ℓ a) hju.symm)
      have h2 := H.log a ha u hu j hjS hju.symm
      have h8 : (0 : ℝ) < ((8 * h ^ 3 : ℕ) : ℝ) := by push_cast; positivity
      have h3 := mul_le_mul_of_nonneg_left (h1.trans (div_le_div_of_nonneg_right h2 h8.le)) hk.le
      refine h3.trans ?_
      have h4 : (k : ℝ) * ((1 / (h : ℝ) ^ 2 * l a u j + rh k h * (z * (Rw a u a * Rw a a j)))
          / ((8 * h ^ 3 : ℕ) : ℝ)) = K₃ * l a u j + 6 * z * (Rw a u a * Rw a a j) := by
        rw [hK₃]; unfold rh; push_cast; field_simp; ring
      have h5 := pp j
      rw [e1 j hj, sub_zero] at h5
      have h6 : 6 * z * (Rw a u a * Rw a a j) ≤ K₂ * (Rw a u a * Rw a a j) := by
        rw [hK₂]
        have : (0 : ℝ) ≤ 672 * h / k := by positivity
        exact mul_le_mul_of_nonneg_right (by linarith) h5
      rw [e1 j hj, mul_zero, zero_add, sub_zero]
      exact (le_of_eq h4).trans (by linarith)
  -- the sum over the earlier vertices
  rw [H.expand u hu x]
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum fun a ha => key a (List.mem_toFinset.mp ha)).trans ?_)
  rw [sum_comm]
  simp only [sum_add_distrib, ← mul_sum]
  have f1 := N.fwd hG hn hc
  rw [← hS, ← hzdef] at f1
  have f2 := LongWalks.long_fwd_le hG N.small hn hc
  rw [rest_cons, ← hS, ← hzdef] at f2
  have g2 : ∑ j ∈ S.erase u, ∑ a ∈ m.toFinset, (Rw a u a * Rw a a j - adjR G u a * adjR G a j)
      ≤ 256 * z * q ^ 3 := by
    refine le_of_mul_le_mul_left ?_ hz
    have e : ∑ j ∈ S.erase u, ∑ a ∈ m.toFinset, (Rw a u a * Rw a a j - adjR G u a * adjR G a j)
        = ∑ j ∈ S.erase u, LongWalks.excess G z m u j :=
      sum_congr rfl fun j _ => (excess_eq z hnm u j).symm
    rw [e]
    linarith
  have g1 : ∑ j ∈ S.erase u, ∑ a ∈ m.toFinset, adjR G u a * adjR G a j ≤ 16 * q ^ 2 := by
    refine le_of_mul_le_mul_left ?_ hz
    refine le_trans ?_ (f1.trans (le_of_eq (by ring)))
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [R_sub_eq z hnm u j, mul_sum]
    exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (mul_le_mul (adjR_le_R hz.le _ _ _ _)
      (adjR_le_R hz.le _ _ _ _) (adjR_nonneg _ _) (R_nonneg hz.le _ _ _ _)) hz.le
  have g3 : ∑ j ∈ S.erase u, ∑ a ∈ m.toFinset, l a u j ≤ 2 * (rh k h * (16 * z * q ^ 2)) := by
    have h1 : ∀ j ∈ S.erase u, ∑ a ∈ m.toFinset, l a u j
        ≤ 2 * (rh k h * (R G z univ m u j - adjR G u j)) := fun j hj => by
      obtain ⟨hju, hjS⟩ := mem_erase.mp hj
      have h1 := H.pair u hu j hjS hju.symm
      have h2 := pw_nonneg (Λ := 8 * h ^ 3) F u j
      have h3 : 0 ≤ ∑ a ∈ m.toFinset, l a u j := sum_nonneg fun a _ => H.l_nonneg a u j
      have h4 := mul_le_mul_of_nonneg_right N.inv_le h3
      linarith
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left f1 hr) zero_le_two
  have c1 := mul_le_mul_of_nonneg_left g1 hK1
  have c2 := mul_le_mul_of_nonneg_left g2 (show 0 ≤ K₂ by positivity)
  have c3 := mul_le_mul_of_nonneg_left g3 hK3
  have c4 : K₃ * (2 * (rh k h * (16 * z * q ^ 2))) = 304128 * q ^ 2 / k := by
    rw [hK₃, hzdef]; unfold rh zh; field_simp; ring
  rw [c4] at c3
  unfold clo
  rw [← hzdef]
  linarith

end Hist

end Outerplanar.Wecc.Dichotomy
