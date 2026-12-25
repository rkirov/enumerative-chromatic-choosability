/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Top.Dom
import Outerplanar.Wecc.Dichotomy.Top.MeanBalance

/-!
# A vertex whose interaction is large but small in mean

`Wide u S F M N q h`: the interaction at `u` is only bounded by `log h`, where `h` may grow with `k`, but the
pair seminorms `nm ∅ {u, j} F` have a small sum. Then the factor `fac u F M N` at `u` differs from one by at
most `1 / 64` in mean, both over the label at `u` and over the other labels, for every law with uniform
one-site marginals.

* `Law.wide_density`: in a balanced law the density at `u` lies in `[1/2, 2]` and the average at the site is
  within `1 / 32` of one;
* `Wide.abs_condE_log_sub_le`: the change, with the label at one vertex `w`, of the logarithm of the average at
  the site after averaging out further vertices.

## Provenance

`Outerplanar/Wecc/LogTopological.md`, §3 and (12) (Codex). Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k]
  {F : (V → Fin k) → ℝ} {S N T : Finset V} {u j w : V} {M : V → Fin k → Fin k → ℝ} {q : ℕ} {h : ℝ}
  {s : Fin k → ℝ}

theorem abs_prod_sub_one_le {ι : Type} [DecidableEq ι] (s : Finset ι) (p : ι → ℝ)
    (h : ∀ t ⊆ s, |∏ i ∈ t, p i| ≤ 2) : |∏ i ∈ s, p i - 1| ≤ 2 * ∑ i ∈ s, |p i - 1| := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := ih fun t ht => h t (ht.trans (subset_insert _ _))
    have h2 := h s (subset_insert _ _)
    rw [prod_insert ha, sum_insert ha]
    set A := ∏ i ∈ s, p i
    have e : p a * A - 1 = (p a - 1) * A + (A - 1) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    linarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg (p a - 1))]

theorem abs_exp_sub_exp_le {a b : ℝ} (h0 : 0 < h) (ha : a ≤ Real.log h) (hb : b ≤ Real.log h) :
    |Real.exp a - Real.exp b| ≤ h * |a - b| := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a]; exact this hb ha (le_of_not_ge hab)
  have h1 : Real.exp a ≤ h := (Real.le_log_iff_exp_le h0).mp ha
  have h2 := Real.add_one_le_exp (b - a)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab)), abs_of_nonneg (sub_nonneg.mpr hab)]
  have h3 : Real.exp b = Real.exp a * Real.exp (b - a) := by rw [← Real.exp_add]; congr 1; ring
  rw [h3]
  have h4 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos a).le
  have h5 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hab)
  linarith

/-- The hypotheses at the vertex `u`. -/
structure Wide (u : V) (S : Finset V) (F : (V → Fin k) → ℝ) (M : V → Fin k → Fin k → ℝ) (N : Finset V)
    (q : ℕ) (h : ℝ) : Prop where
  dep : Dep S F
  sub : N ⊆ S.erase u
  adm : ∀ j ∈ N, Adm k (M j)
  card : N.card ≤ q
  one_le : 1 ≤ h
  sup : ∀ x, |inter u F x| ≤ Real.log h
  mean : 2 * h * ∑ j ∈ S.erase u, nm ∅ {u, j} F + 6 * q / k ≤ 1 / 64

/-- The bound for the deviation of the factor at `u`. -/
noncomputable def kd (h : ℝ) (F : (V → Fin k) → ℝ) (M : V → Fin k → Fin k → ℝ) (N : Finset V) (u j : V)
    (i c : Fin k) : ℝ :=
  2 * h * gf F u j i c + if j ∈ N then 2 * |M j i c - 1| else 0

namespace Wide

variable (H : Wide u S F M N q h)
include H

theorem pos : 0 < h := by linarith [H.one_le]

theorem sum_nonneg' : 0 ≤ ∑ j ∈ S.erase u, nm ∅ {u, j} F := sum_nonneg fun _ _ => nm_nonneg

theorem qk : 6 * (q : ℝ) / k ≤ 1 / 64 := by
  have := mul_nonneg (mul_nonneg zero_le_two H.pos.le) H.sum_nonneg'
  linarith [H.mean]

theorem small : h * ∑ j ∈ S.erase u, nm ∅ {u, j} F ≤ 1 / 128 := by
  have : (0 : ℝ) ≤ 6 * q / k := by positivity
  linarith [H.mean]

theorem notMem : u ∉ N := fun h' => (mem_erase.mp (H.sub h')).1 rfl

theorem prod_nonneg' {T : Finset V} (hT : T ⊆ N) (x : V → Fin k) (i : Fin k) :
    0 ≤ ∏ j ∈ T, M j i (x j) := prod_nonneg fun j hj => (H.adm j (hT hj)).nonneg _ _

theorem prod_le_two {T : Finset V} (hT : T ⊆ N) (x : V → Fin k) (i : Fin k) :
    ∏ j ∈ T, M j i (x j) ≤ 2 := by
  have hk : (0 : ℝ) < k := k_pos
  have hc : (T.card : ℝ) ≤ q := by exact_mod_cast (card_le_card hT).trans H.card
  have hq := H.qk
  rw [div_le_iff₀ hk] at hq
  calc ∏ j ∈ T, M j i (x j) ≤ ∏ _j ∈ T, Real.exp (4 / k) :=
        prod_le_prod₀ (fun j hj => (H.adm j (hT hj)).nonneg _ _) fun j hj =>
          ((H.adm j (hT hj)).le _ _).trans (by rw [add_comm]; exact Real.add_one_le_exp _)
    _ = Real.exp (T.card * (4 / k)) := by rw [prod_const, Real.exp_nat_mul]
    _ ≤ Real.exp (1 / 2) := by
        apply Real.exp_le_exp.mpr
        rw [mul_div_assoc', div_le_iff₀ hk]; linarith
    _ ≤ 2 := by
        have h := Real.abs_exp_sub_one_sub_id_le (x := 1 / 2) (by norm_num [abs_of_pos])
        have := (abs_le.mp h).2
        norm_num at this ⊢
        linarith

theorem sum_ite (g : V → ℝ) : ∑ j ∈ S.erase u, (if j ∈ N then g j else 0) = ∑ j ∈ N, g j := by
  rw [sum_ite_mem, inter_eq_right.mpr H.sub]

/-- **The factor at `u` is dominated by functions of two labels.** -/
theorem abs_fac_sub_one_le (x : V → Fin k) :
    |fac u F M N x - 1| ≤ ∑ j ∈ S.erase u, kd h F M N u j (x u) (x j) := by
  have h1 := abs_exp_sub_exp_le (b := 0) H.pos ((le_abs_self _).trans (H.sup x))
    (Real.log_nonneg H.one_le)
  rw [Real.exp_zero, sub_zero] at h1
  have h2 := abs_prod_sub_one_le N (fun j => M j (x u) (x j)) fun t ht => by
    rw [abs_of_nonneg (H.prod_nonneg' ht x _)]; exact H.prod_le_two ht x _
  have h3 := abs_inter_le_gf H.dep u x
  have h4 := H.prod_le_two subset_rfl x (x u)
  have h5 := H.prod_nonneg' subset_rfl x (x u)
  unfold kd fac
  rw [sum_add_distrib, H.sum_ite, ← mul_sum, ← mul_sum]
  set A := ∏ j ∈ N, M j (x u) (x j)
  have e : Real.exp (inter u F x) * A - 1 = (Real.exp (inter u F x) - 1) * A + (A - 1) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg h5]
  have h6 := mul_le_mul h1 h4 h5 (mul_nonneg H.pos.le (abs_nonneg _))
  have h7 := mul_le_mul_of_nonneg_left h3 H.pos.le
  linarith

theorem expect_kd_right (hj : j ∈ S.erase u) (i : Fin k) :
    𝔼 c, kd h F M N u j i c ≤ 2 * h * nm ∅ {u, j} F + if j ∈ N then (6 / k : ℝ) else 0 := by
  unfold kd
  rw [expect_add_distrib, ← mul_expect]
  refine add_le_add (mul_le_mul_of_nonneg_left (expect_gf_right (ne_of_mem_erase hj).symm i)
    (by linarith [H.pos])) ?_
  split_ifs with hN
  · rw [← mul_expect]
    have := (H.adm j hN).expect_dev_row i
    have e : (6 / k : ℝ) = 2 * (3 / k) := by ring
    linarith
  · simp

theorem expect_kd_left (hj : j ∈ S.erase u) (c : Fin k) :
    𝔼 i, kd h F M N u j i c ≤ 2 * h * nm ∅ {u, j} F + if j ∈ N then (6 / k : ℝ) else 0 := by
  unfold kd
  rw [expect_add_distrib, ← mul_expect]
  refine add_le_add (mul_le_mul_of_nonneg_left (expect_gf_left (ne_of_mem_erase hj).symm c)
    (by linarith [H.pos])) ?_
  split_ifs with hN
  · rw [← mul_expect]
    have := (H.adm j hN).expect_dev_col c
    have e : (6 / k : ℝ) = 2 * (3 / k) := by ring
    linarith
  · simp

theorem sum_kd_le :
    ∑ j ∈ S.erase u, (2 * h * nm ∅ {u, j} F + if j ∈ N then (6 / k : ℝ) else 0) ≤ 1 / 64 := by
  rw [sum_add_distrib, H.sum_ite, ← mul_sum, sum_const, nsmul_eq_mul]
  have h1 : (N.card : ℝ) * (6 / k) ≤ q * (6 / k) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast H.card) (by positivity)
  have e : (q : ℝ) * (6 / k) = 6 * q / k := by ring
  linarith [H.mean]

/-- The mean over the label at `u`. -/
theorem col_le (x : V → Fin k) : 𝔼 i, |fac u F M N (Function.update x u i) - 1| ≤ 1 / 64 := by
  refine (expect_le_expect fun i _ => H.abs_fac_sub_one_le _).trans ?_
  rw [expect_sum_comm]
  refine (sum_le_sum fun j hj => ?_).trans H.sum_kd_le
  simp only [Function.update_self, Function.update_of_ne (ne_of_mem_erase hj)]
  exact H.expect_kd_left hj _

/-- The mean over the other labels, for a law with uniform one-site marginals. -/
theorem row_le {ν : (V → Fin k) → ℝ} (hν : ∀ x, 0 ≤ ν x) (h1 : 𝔼 x, ν x = 1)
    (hm : ∀ j ∈ S.erase u, ∀ φ : Fin k → ℝ, 𝔼 x, ν x * φ (x j) = 𝔼 c, φ c) (i : Fin k) :
    |(𝔼 x, ν x * fac u F M N (Function.update x u i)) - 1| ≤ 1 / 64 := by
  have e : (𝔼 x, ν x * fac u F M N (Function.update x u i)) - 1
      = 𝔼 x, ν x * (fac u F M N (Function.update x u i) - 1) := by
    simp only [mul_sub, mul_one, expect_sub_distrib, h1]
  rw [e]
  refine (abs_expect_le _ _).trans ?_
  have h2 : ∀ x : V → Fin k, |ν x * (fac u F M N (Function.update x u i) - 1)|
      ≤ ∑ j ∈ S.erase u, ν x * kd h F M N u j i (x j) := fun x => by
    rw [abs_mul, abs_of_nonneg (hν x), ← mul_sum]
    refine mul_le_mul_of_nonneg_left ((H.abs_fac_sub_one_le _).trans (le_of_eq ?_)) (hν x)
    exact sum_congr rfl fun j hj => by
      rw [Function.update_self, Function.update_of_ne (ne_of_mem_erase hj)]
  refine (expect_le_expect fun x _ => h2 x).trans ?_
  rw [expect_sum_comm]
  refine (sum_le_sum fun j hj => ?_).trans H.sum_kd_le
  rw [hm j hj fun c => kd h F M N u j i c]
  exact H.expect_kd_right hj i

end Wide

/-- **The density at a wide vertex of a balanced law.** -/
theorem Law.wide_density {G : SimpleGraph V} {E : Finset (V × V)} {P : V × V → Fin k → Fin k → ℝ}
    {a : V → Fin k → ℝ} {m : List V} {D γ : ℝ} (H : Law E P a m F D γ) (hO : Orients G E)
    (hP0 : ∀ e ∈ E, ∀ i j, 0 < P e i j) (ha : Balanced E P a) {v : V} (hv : v ∈ rest m)
    (hW : Wide v (rest m) F (mat E P v) (nbIn G (rest m) v) q h) :
    (∀ i, 1 / 2 ≤ den (una F) v i ∧ den (una F) v i ≤ 2) ∧
      ∀ x, |site v (den (una F) v) (fac v F (mat E P v) (nbIn G (rest m) v)) x - 1| ≤ 1 / 32 := by
  have hA := mean_pos (una F) v
  set K := fac v F (mat E P v) (nbIn G (rest m) v) with hK
  set s := den (una F) v with hs
  set r : (V → Fin k) → ℝ := fun x => Real.exp (eu v F x) * (𝔼 j, Real.exp (una F v j))
    * edgeProd (edgesIn E ((rest m).erase v)) P x with hr
  have key : ∀ x, s (x v) * K x * r x = condE (rest m) (gibbs E P a) x := by
    intro x
    rw [H.repr, edgesIn_split hO P hv, exp_split F v x, hr, hK, fac]
    ring
  have hmarg : ∀ w ∈ rest m, ∀ φ : Fin k → ℝ,
      𝔼 x, s (x v) * K x * r x * φ (x w) = Zf E P a * 𝔼 i, φ i := by
    intro w hw φ
    simp only [key]
    rw [← ha.unif w φ]
    simp only [mul_comm _ (φ _)]
    exact ((dep_coord hw φ).expect_mul _).symm
  have hrpos : ∀ x, 0 < r x := fun x => mul_pos (mul_pos (Real.exp_pos _) hA)
    (prod_pos fun e he => hP0 e (mem_filter.mp he).1 _ _)
  have hrd : Dep (univ.erase v) r := by
    refine (((dep_eu v F).map Real.exp).mul (dep_const _ _)).mul (dep_edgeProd (fun e he => ?_) P)
    obtain ⟨-, h1, h2⟩ := mem_filter.mp he
    exact ⟨mem_erase.mpr ⟨(mem_erase.mp h1).1, mem_univ _⟩,
      mem_erase.mpr ⟨(mem_erase.mp h2).1, mem_univ _⟩⟩
  have hru : ∀ x i, r (Function.update x v i) = r x := fun x i =>
    hrd _ _ fun w hw => Function.update_of_ne (ne_of_mem_erase hw) _ _
  have hs0 : ∀ i, 0 < s i := den_pos _ v
  have hKpos : ∀ x, 0 < K x := fun x => mul_pos (Real.exp_pos _) (prod_pos fun j hj => by
    obtain ⟨-, h2⟩ := mem_nbIn.mp hj
    unfold mat
    split_ifs with h'
    · exact hP0 _ h' _ _
    · exact hP0 _ (((hO.adj v j).mp h2).resolve_left h') _ _)
  set I := site v s K with hI
  have hIpos : ∀ x, 0 < I x := fun x =>
    expect_pos (fun i _ => mul_pos (hs0 i) (hKpos _)) univ_nonempty
  have hZ := ha.pos
  have hIx : ∀ x, I x = 𝔼 i, s i * K (Function.update x v i) := fun _ => rfl
  -- the law of the other labels
  set ν : (V → Fin k) → ℝ := fun x => r x * I x / Zf E P a with hν
  have hν0 : ∀ x, 0 ≤ ν x := fun x => div_nonneg (mul_pos (hrpos x) (hIpos x)).le hZ.le
  have hνm : ∀ w ∈ (rest m).erase v, ∀ φ : Fin k → ℝ, 𝔼 x, ν x * φ (x w) = 𝔼 i, φ i := by
    intro w hw φ
    obtain ⟨hwv, hw⟩ := mem_erase.mp hw
    have h1 := hmarg w hw φ
    rw [expect_update v] at h1
    simp only [Function.update_self, hru, Function.update_of_ne hwv] at h1
    have h2 : ∀ x : V → Fin k, ν x * φ (x w)
        = (𝔼 i, s i * K (Function.update x v i) * r x * φ (x w)) / Zf E P a := fun x => by
      simp only [hν]; rw [hIx, ← expect_mul, ← expect_mul]; ring
    simp only [h2]
    rw [← expect_div, h1, mul_div_cancel_left₀ _ hZ.ne']
  have hν1 : 𝔼 x, ν x = 1 := by
    have h1 := hmarg v hv fun _ => 1
    rw [expect_update v] at h1
    simp only [Function.update_self, hru, mul_one, Fintype.expect_const] at h1
    have h2 : ∀ x : V → Fin k, ν x
        = (𝔼 i, s i * K (Function.update x v i) * r x) / Zf E P a := fun x => by
      simp only [hν]; rw [hIx, ← expect_mul]; ring
    simp only [h2]
    rw [← expect_div, h1, div_self hZ.ne']
  have hbal : ∀ i, 𝔼 x, ν x * (s i * K (Function.update x v i) / I x) = 1 := by
    intro i
    have h1 := hmarg v hv (Pi.single i 1)
    rw [expect_update v] at h1
    simp only [Function.update_self, hru] at h1
    have h2 : ∀ x : V → Fin k, 𝔼 l, s l * K (Function.update x v l) * r x * (Pi.single i 1 : Fin k → ℝ) l
        = (s i * K (Function.update x v i) * r x) * 𝔼 l, (Pi.single i 1 : Fin k → ℝ) l := by
      intro x
      rw [mul_expect]
      refine expect_congr rfl fun l _ => ?_
      by_cases hl : l = i
      · subst hl; ring
      · rw [Pi.single_eq_of_ne hl]; ring
    simp only [h2] at h1
    rw [← expect_mul] at h1
    have h3 : (𝔼 l, (Pi.single i 1 : Fin k → ℝ) l) ≠ 0 := by
      rw [Fintype.expect_eq_sum_div_card, sum_pi_single']
      simp [NeZero.ne k]
    have h4 := mul_right_cancel₀ h3 h1
    have h5 : ∀ x : V → Fin k, ν x * (s i * K (Function.update x v i) / I x)
        = (s i * K (Function.update x v i) * r x) / Zf E P a := fun x => by
      have := (hIpos x).ne'
      simp only [hν]; field_simp
    simp only [h5]
    rw [← expect_div, h4, div_self hZ.ne']
  exact mean_balance (s := s) (K := fun i x => K (Function.update x v i)) (ν := ν) (I := I)
    (fun i => (hs0 i).le) (den_avg _ v) (fun i x => (hKpos _).le) hν0 (fun x => rfl) hIpos hbal
    (hW.row_le hν0 hν1 hνm) hW.col_le

namespace Wide

/-- **The change of the logarithm with one label**, after averaging out the vertices outside `T`. -/
theorem abs_condE_log_sub_le (H : Wide u S F M N q h) (hs0 : ∀ i, 0 ≤ s i) (hs2 : ∀ i, s i ≤ 2)
    (hI : ∀ x, 1 / 2 ≤ site u s (fac u F M N) x) (hT : T ⊆ S.erase u) (hw : w ∈ T)
    (x : V → Fin k) (c c' : Fin k) :
    |condE T (fun y => Real.log (site u s (fac u F M N) y)) (Function.update x w c)
      - condE T (fun y => Real.log (site u s (fac u F M N) y)) (Function.update x w c')|
      ≤ 96 / k + 56 * h * ∑ j ∈ T, nm ∅ {u, j} F := by
  have hk : (0 : ℝ) < k := k_pos
  have hh := H.pos
  have hwS := hT hw
  have hwu : w ≠ u := ne_of_mem_erase hwS
  set K := fac u F M N with hK
  set I := site u s K with hIdef
  set B := ∑ j ∈ S.erase u, nm ∅ {u, j} F with hB
  set Y := ∑ j ∈ T, nm ∅ {u, j} F with hY
  set J := nm ∅ {u, w} F with hJ
  let dM : Fin k → ℝ := fun i => if w ∈ N then |M w i c - M w i c'| else 0
  have hdM0 : ∀ i, 0 ≤ dM i := fun i => by simp only [dM]; split_ifs <;> positivity
  let g : Fin k → (V → Fin k) → ℝ := fun i y => ∑ j ∈ S.erase u, gf F u j i (Function.update y w c' j)
  have hg0 : ∀ i y, 0 ≤ g i y := fun i y => sum_nonneg fun _ _ => gf_nonneg _ _
  -- one configuration
  have h1 : ∀ (y : V → Fin k) (i : Fin k), |K (Function.update (Function.update y w c) u i)
      - K (Function.update (Function.update y w c') u i)|
      ≤ 2 * h * df F u w i c c' + 2 * (dM i * (1 + h * g i y)) := by
    intro y i
    set y₁ := Function.update (Function.update y w c) u i with hy1
    set y₂ := Function.update (Function.update y w c') u i with hy2
    have d1 : |inter u F y₁ - inter u F y₂| ≤ df F u w i c c' := by
      have := abs_inter_sub_le (F := F) hwu.symm (Function.update y u i) c c'
      rwa [Function.update_self, Function.update_comm hwu.symm, Function.update_comm hwu.symm] at this
    have d2 := abs_exp_sub_exp_le hh ((le_abs_self _).trans (H.sup y₁)) ((le_abs_self _).trans (H.sup y₂))
    have d3 : |inter u F y₂| ≤ g i y := by
      refine (abs_inter_le_gf H.dep u y₂).trans (le_of_eq (sum_congr rfl fun j hj => ?_))
      rw [hy2, Function.update_self, Function.update_of_ne (ne_of_mem_erase hj)]
    have d4 : Real.exp (inter u F y₂) ≤ 1 + h * g i y := by
      have := abs_exp_sub_exp_le (b := 0) hh ((le_abs_self _).trans (H.sup y₂))
        (Real.log_nonneg H.one_le)
      rw [Real.exp_zero, sub_zero] at this
      linarith [(abs_le.mp this).2, mul_le_mul_of_nonneg_left d3 hh.le]
    have p1 := H.prod_nonneg' subset_rfl y₁ i
    have p2 := H.prod_le_two subset_rfl y₁ i
    have d5 : |∏ j ∈ N, M j i (y₁ j) - ∏ j ∈ N, M j i (y₂ j)| ≤ 2 * dM i := by
      have hne : ∀ j ∈ N, j ≠ u := fun j hj => ne_of_mem_erase (H.sub hj)
      have off : ∀ j ∈ N.erase w, y₁ j = y₂ j := fun j hj => by
        have h' := mem_erase.mp hj
        rw [hy1, hy2, Function.update_of_ne (hne j h'.2), Function.update_of_ne (hne j h'.2),
          Function.update_of_ne h'.1, Function.update_of_ne h'.1]
      simp only [dM]
      split_ifs with hwN
      · rw [← mul_prod_erase N _ hwN, ← mul_prod_erase N _ hwN]
        have e : ∏ j ∈ N.erase w, M j i (y₁ j) = ∏ j ∈ N.erase w, M j i (y₂ j) :=
          prod_congr rfl fun j hj => by rw [off j hj]
        have q1 := H.prod_nonneg' (erase_subset w N) y₂ i
        have q2 := H.prod_le_two (erase_subset w N) y₂ i
        rw [e, ← sub_mul, abs_mul, abs_of_nonneg q1, hy1, hy2, Function.update_of_ne hwu,
          Function.update_of_ne hwu, Function.update_self, Function.update_self, mul_comm]
        exact mul_le_mul_of_nonneg_right q2 (abs_nonneg _)
      · have e : ∏ j ∈ N, M j i (y₁ j) = ∏ j ∈ N, M j i (y₂ j) :=
          prod_congr rfl fun j hj => by
            rw [off j (mem_erase.mpr ⟨fun e => hwN (e ▸ hj), hj⟩)]
        rw [e, sub_self, abs_zero, mul_zero]
    have hu1 : y₁ u = i := Function.update_self _ _ _
    have hu2 : y₂ u = i := Function.update_self _ _ _
    rw [hK, fac, fac, hu1, hu2]
    set p₁ := ∏ j ∈ N, M j i (y₁ j)
    set p₂ := ∏ j ∈ N, M j i (y₂ j)
    have e : Real.exp (inter u F y₁) * p₁ - Real.exp (inter u F y₂) * p₂
        = (Real.exp (inter u F y₁) - Real.exp (inter u F y₂)) * p₁
          + Real.exp (inter u F y₂) * (p₁ - p₂) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg p1, abs_of_pos (Real.exp_pos _)]
    have r1 := mul_le_mul (d2.trans (mul_le_mul_of_nonneg_left d1 hh.le)) p2 p1
      (mul_nonneg hh.le (df_nonneg _ _ _))
    have r2 := mul_le_mul d4 d5 (abs_nonneg _) ((Real.exp_pos _).le.trans d4)
    linarith
  -- the logarithm
  have h2 : ∀ y : V → Fin k, |Real.log (I (Function.update y w c)) - Real.log (I (Function.update y w c'))|
      ≤ 4 * 𝔼 i, (2 * h * df F u w i c c' + 2 * (dM i * (1 + h * g i y))) := by
    intro y
    have l1 : ∀ {p r : ℝ}, 1 / 2 ≤ p → 1 / 2 ≤ r → |Real.log p - Real.log r| ≤ 2 * |p - r| := by
      intro p r hp hr
      wlog hpr : r ≤ p generalizing p r
      · rw [abs_sub_comm, abs_sub_comm p]; exact this hr hp (le_of_not_ge hpr)
      have hr0 : 0 < r := by linarith
      have hp0 : 0 < p := by linarith
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hr0 hpr)), abs_of_nonneg (sub_nonneg.mpr hpr),
        ← Real.log_div hp0.ne' hr0.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos hp0 hr0)).trans ?_
      rw [div_sub_one hr0.ne', div_le_iff₀ hr0]
      nlinarith
    refine (l1 (hI _) (hI _)).trans ?_
    have e : I (Function.update y w c) - I (Function.update y w c')
        = 𝔼 i, s i * (K (Function.update (Function.update y w c) u i)
          - K (Function.update (Function.update y w c') u i)) := by
      simp only [mul_sub, expect_sub_distrib]; rfl
    rw [e]
    have e1 : ∀ i, |s i * (K (Function.update (Function.update y w c) u i)
          - K (Function.update (Function.update y w c') u i))|
        ≤ 2 * (2 * h * df F u w i c c' + 2 * (dM i * (1 + h * g i y))) := fun i => by
      rw [abs_mul, abs_of_nonneg (hs0 i)]
      exact mul_le_mul (hs2 i) (h1 y i) (abs_nonneg _) zero_le_two
    have := (abs_expect_le _ _).trans (expect_le_expect fun i (_ : i ∈ univ) => e1 i)
    rw [← mul_expect] at this
    linarith
  -- the average over the vertices outside `T`
  have hpw : ∀ (z : V → Fin k) (l : Fin k), T.piecewise (Function.update x w l) z
      = Function.update (T.piecewise x z) w l := by
    intro z l
    funext v
    by_cases hv : v = w
    · subst hv; simp [hw]
    · by_cases hvT : v ∈ T <;> simp [hv, hvT]
  have hsub : condE T (fun y => Real.log (I y)) (Function.update x w c)
      - condE T (fun y => Real.log (I y)) (Function.update x w c')
      = 𝔼 z, (Real.log (I (Function.update (T.piecewise x z) w c))
        - Real.log (I (Function.update (T.piecewise x z) w c'))) := by
    simp only [condE, hpw]; exact (expect_sub_distrib _ _ _).symm
  have hgm : ∀ i, 𝔼 z : V → Fin k, g i (T.piecewise x z) ≤ B + k * Y := by
    intro i
    simp only [g]
    rw [expect_sum_comm, ← sum_sdiff hT]
    refine add_le_add ?_ ?_
    · refine (sum_le_sum fun j hj => ?_).trans
        (sum_le_sum_of_subset_of_nonneg (sdiff_subset (s := S.erase u) (t := T)) fun _ _ _ => nm_nonneg)
      obtain ⟨hjS, hjT⟩ := mem_sdiff.mp hj
      have hjw : j ≠ w := by rintro rfl; exact hjT hw
      simp only [Function.update_of_ne hjw, piecewise_eq_of_notMem _ _ _ hjT]
      rw [expect_coord j fun c => gf F u j i c]
      exact expect_gf_right (ne_of_mem_erase hjS).symm i
    · rw [hY, mul_sum]
      refine sum_le_sum fun j hj => ?_
      exact (expect_le_expect fun z _ => gf_le (ne_of_mem_erase (hT hj)).symm i _).trans
        (le_of_eq (Fintype.expect_const _))
  have hdM : 𝔼 i, dM i ≤ 6 / k := by
    simp only [dM]
    split_ifs with hwN
    · have a1 := (H.adm w hwN).expect_dev_col c
      have a2 := (H.adm w hwN).expect_dev_col c'
      have a3 : 𝔼 i, |M w i c - M w i c'| ≤ 𝔼 i, (|M w i c - 1| + |M w i c' - 1|) :=
        expect_le_expect fun i _ => by
          rw [show M w i c - M w i c' = (M w i c - 1) - (M w i c' - 1) by ring]
          exact abs_sub _ _
      rw [expect_add_distrib] at a3
      have e : (6 / k : ℝ) = 3 / k + 3 / k := by ring
      linarith
    · rw [Fintype.expect_const]; positivity
  have hB0 : 0 ≤ B := H.sum_nonneg'
  have hY0 : 0 ≤ Y := sum_nonneg fun _ _ => nm_nonneg
  have hJY : J ≤ Y := single_le_sum (f := fun j => nm ∅ {u, j} F) (fun _ _ => nm_nonneg) hw
  have h3 : 𝔼 z : V → Fin k, 𝔼 i, (2 * h * df F u w i c c' + 2 * (dM i * (1 + h * g i (T.piecewise x z))))
      ≤ 2 * h * J + 2 * (6 / k * (1 + h * (B + k * Y))) := by
    rw [expect_comm]
    have b1 : ∀ i, 𝔼 z : V → Fin k, (2 * h * df F u w i c c' + 2 * (dM i * (1 + h * g i (T.piecewise x z))))
        ≤ 2 * h * df F u w i c c' + 2 * (dM i * (1 + h * (B + k * Y))) := fun i => by
      rw [expect_add_distrib, Fintype.expect_const, ← mul_expect, ← mul_expect, expect_add_distrib,
        Fintype.expect_const, ← mul_expect]
      have := mul_le_mul_of_nonneg_left (hgm i) hh.le
      have := mul_le_mul_of_nonneg_left (add_le_add_right this 1) (hdM0 i)
      linarith
    refine (expect_le_expect fun i _ => b1 i).trans ?_
    rw [expect_add_distrib, ← mul_expect, ← mul_expect, ← expect_mul]
    have b2 : 0 ≤ 1 + h * (B + k * Y) := by positivity
    have b3 := mul_le_mul_of_nonneg_right hdM b2
    have b4 := mul_le_mul_of_nonneg_left (expect_df (F := F) hwu.symm c c') (show 0 ≤ 2 * h by linarith)
    linarith
  change |condE T (fun y => Real.log (I y)) (Function.update x w c)
      - condE T (fun y => Real.log (I y)) (Function.update x w c')| ≤ _
  rw [hsub]
  refine (abs_expect_le _ _).trans ((expect_le_expect fun z _ => h2 _).trans ?_)
  rw [← mul_expect]
  have h4 := H.small
  have h5 : 6 / k * (1 + h * (B + k * Y)) = 6 / k * (1 + h * B) + 6 * (h * Y) := by
    field_simp
    ring
  have h6 : 6 / k * (1 + h * B) ≤ 6 / k * 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h7 : h * J ≤ h * Y := mul_le_mul_of_nonneg_left hJY hh.le
  have e1 : (96 / k : ℝ) = 8 * (6 / k * 2) := by ring
  rw [e1]
  rw [h5] at h3
  linarith

end Wide

end Outerplanar.Wecc.Dichotomy
