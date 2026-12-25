/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Top.Backg

/-!
# The influence of changes elsewhere, summed over disjoint changes

`Fam`: for every `j` in a finite set `J` two balanced systems, with positive admissible matrices, such that
every edge changes its matrix for at most one `j`. We bound the **sum over `j`** of the differences of the two
functions `Fs` at the end of an elimination order.

* `Inv`: the invariant for the pair weights of the differences. It is linear in the differences.
* `Fam.step`: one elimination step. The density at the next vertex enters through `vS`, the sum over `j` of the
  changes of the unary parts.
* `Fam.closing`: these are bounded by postponing one vertex at a time. If `u` is postponed to the end its unary
  part vanishes at the end, by balance, and changes little on the way.
* `Fam.influence`: at an edge `x y` the summed differences are `O(q / k)`.

## Provenance

Part of the proof in `Outerplanar/Wecc/LinearThreshold.md`. By Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k] {G : SimpleGraph V} {t q : ℕ}
  {E : Finset (V × V)} {D : (V → Fin k) → ℝ} {ω : Finset V → ℝ} {S : Finset V} {m l : List V}
  {u v w x y i i' : V}

/-! ### Restriction of a decomposition -/

theorem wt₂_comm (ω : Finset V → ℝ) (i j : V) : wt₂ ω i j = wt₂ ω j i :=
  sum_congr rfl fun T _ => by ring

/-- A decomposition of a function of the coordinates in `S` along subsets of `S`. -/
theorem Atom.restrict (hD : Dep S D) (h : Atom D ω) :
    ∃ ω', Atom D ω' ∧ (∀ i ∉ S, ∀ j, wt₂ ω' i j = 0) ∧ ∀ i j, wt₂ ω' i j ≤ wt₂ ω i j := by
  have h0 := h.nonneg
  obtain ⟨c, d, h1, h2, h3⟩ := h
  refine ⟨_, Atom.of_family univ (fun B => S ∩ B) (fun B => condE S (d B)) ω c
    (fun B _ => (h1 B).condE_inter S) (fun x => ?_) (fun B _ => ?_), fun i hi j => ?_, fun i j => ?_⟩
  · have e := congrFun hD.condE_eq x
    rw [← e]
    have : D = fun x => c + ∑ B, d B x := funext h2
    rw [this, condE_add, condE_const, condE_sum]
  · refine le_trans (mul_le_mul ?_ (an_condE S (d B)) an_nonneg (by positivity)) (h3 B)
    exact pow_le_pow_right₀ (by norm_num) (card_le_card inter_subset_right)
  · rw [wt₂, Atom.sum_family]
    refine sum_eq_zero fun B _ => ?_
    simp [memb, hi]
  · rw [wt₂, Atom.sum_family]
    refine sum_le_sum fun B _ => mul_le_mul_of_nonneg_left ?_ (h0 B)
    have : ∀ i, memb i (S ∩ B) ≤ memb i B := fun i => by
      unfold memb
      by_cases h : i ∈ B
      · rw [ite_eq_left h]; split_ifs <;> norm_num
      · rw [ite_eq_right h, ite_eq_right fun h' => h (mem_inter.mp h').2]
    exact mul_le_mul (this i) (this j) (memb_nonneg _ _) (memb_nonneg _ _)

/-- The interaction in a decomposed function of two coordinates. -/
theorem Atom.abs_inter_le (hxy : x ≠ y) (hD : Dep {x, y} D) (h : Atom D ω)
    (h0 : ∀ i ∉ ({x, y} : Finset V), ∀ j, wt₂ ω i j = 0) (z : V → Fin k) :
    |inter x D z| ≤ k / 16 * wt₂ ω x y := by
  have hω := h.nonneg
  obtain ⟨c, d, h1, h2, h3⟩ := h
  have hx : x ∈ ({x, y} : Finset V) := by simp
  have e1 : inter x D = fun z => ∑ B with x ∈ B ∧ B ≠ {x}, inter x (d B) z := by
    funext z
    rw [show D = fun x => c + ∑ B, d B x from funext h2, inter_sum, sum_filter]
    refine sum_congr rfl fun B _ => ?_
    split_ifs with h
    · rfl
    · rw [not_and_or, not_not] at h
      exact inter_eq_zero (h1 B) h z
  have e2 : an (inter x D) ≤ wt₂ ω x y / 16 := by
    have hs : ∀ s : Finset (Finset V), an (fun z => ∑ B ∈ s, inter x (d B) z)
        ≤ ∑ B ∈ s, 4 * an (d B) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp only [sum_empty]; exact an_le_of_abs fun _ => by simp
      | insert B s hB ih =>
        simp only [sum_insert hB]
        exact (an_add _ _).trans (add_le_add (an_inter x (d B)) ih)
    rw [e1]
    refine (hs _).trans ?_
    rw [wt₂, sum_div, sum_filter]
    refine sum_le_sum fun B _ => ?_
    have hr : 0 ≤ ω B * (memb x B * memb y B) / 16 :=
      div_nonneg (mul_nonneg (hω B) (mul_nonneg (memb_nonneg _ _) (memb_nonneg _ _))) (by norm_num)
    split_ifs with h
    swap
    · exact hr
    obtain ⟨hxB, hB⟩ := h
    by_cases hyB : y ∈ B
    · have h4 : (64 : ℝ) ≤ 8 ^ B.card := by
        have : 2 ≤ B.card := by
          rw [← card_pair hxy]
          exact card_le_card fun v hv => by
            rcases mem_insert.mp hv with rfl | hv
            · exact hxB
            · rwa [mem_singleton.mp hv]
        calc (64 : ℝ) = 8 ^ 2 := by norm_num
          _ ≤ _ := pow_le_pow_right₀ (by norm_num) this
      have := mul_le_mul_of_nonneg_right h4 (an_nonneg (f := d B))
      have := h3 B
      simp only [memb, hxB, hyB, ite_true, mul_one]
      linarith
    · obtain ⟨v, hv, hvx⟩ : ∃ v ∈ B, v ≠ x := by
        by_contra h
        push Not at h
        exact hB (eq_singleton_iff_unique_mem.mpr ⟨hxB, h⟩)
      have hvS : v ∉ ({x, y} : Finset V) := by
        rw [mem_insert, mem_singleton]
        rintro (h | h)
        · exact hvx h
        · exact hyB (h ▸ hv)
      have h4 : ω B ≤ 0 := by
        rw [← h0 v hvS v]
        refine le_trans (le_of_eq ?_) (single_le_sum (f := fun T => ω T * (memb v T * memb v T))
          (fun T _ => mul_nonneg (hω T) (mul_nonneg (memb_nonneg _ _) (memb_nonneg _ _))) (mem_univ B))
        simp [memb, hv]
      have h5 : an (d B) ≤ 0 := by
        have h6 := (h3 B).trans h4
        by_contra h7
        push Not at h7
        have : (0 : ℝ) < 8 ^ B.card * an (d B) := mul_pos (by positivity) h7
        linarith
      linarith
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  refine (abs_le_an_pair hxy (dep_inter hD hx) z).trans ?_
  have := mul_le_mul_of_nonneg_left e2 hk
  linarith

/-! ### The density -/

theorem abs_exp_sub_le {a b M : ℝ} (ha : Real.exp a ≤ M) (hb : Real.exp b ≤ M) :
    |Real.exp a - Real.exp b| ≤ M * |a - b| := by
  have key : ∀ {a b : ℝ}, Real.exp a ≤ M → b ≤ a → Real.exp a - Real.exp b ≤ M * (a - b) := by
    intro a b ha hab
    have h1 := Real.add_one_le_exp (b - a)
    have h2 : Real.exp b = Real.exp a * Real.exp (b - a) := by rw [← Real.exp_add]; congr 1; ring
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos a).le
    have h4 := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hab)
    rw [h2]; linarith
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact key ha h
  · rw [abs_sub_comm, abs_sub_comm a, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact key hb h

theorem log_den_eq (b : V → Fin k → ℝ) (v : V) (c : Fin k) :
    Real.log (den b v c) = b v c - Real.log (𝔼 j, Real.exp (b v j)) := by
  rw [den, Real.log_div (Real.exp_pos _).ne' (mean_pos b v).ne', Real.log_exp]

theorem log_mean_sub_le {b b' : V → Fin k → ℝ} {v : V} {ε : ℝ} (h : ∀ c, |b' v c - b v c| ≤ ε) :
    Real.log (𝔼 j, Real.exp (b' v j)) - Real.log (𝔼 j, Real.exp (b v j)) ≤ ε := by
  rw [← Real.log_div (mean_pos b' v).ne' (mean_pos b v).ne',
    Real.log_le_iff_le_exp (div_pos (mean_pos b' v) (mean_pos b v)), div_le_iff₀ (mean_pos b v),
    mul_expect]
  refine expect_le_expect fun c _ => ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (h c)).2])

theorem log_den_sub_le {b b' : V → Fin k → ℝ} {v : V} {ε : ℝ} (h : ∀ c, |b' v c - b v c| ≤ ε)
    (c : Fin k) : |Real.log (den b' v c) - Real.log (den b v c)| ≤ 2 * ε := by
  have h1 := log_mean_sub_le h
  have h2 := log_mean_sub_le (b := b') (b' := b) (v := v) (ε := ε) fun c => by
    rw [abs_sub_comm]; exact h c
  have h3 := abs_le.mp (h c)
  rw [log_den_eq, log_den_eq, abs_le]
  constructor <;> linarith

/-- The matrices of an edge as functions of two coordinates. -/
theorem an_mat_sub_le {M M' : Fin k → Fin k → ℝ} (hM : Adm k M) (hM' : Adm k M') {u l : V}
    (h : u ≠ l) : an (fun x : V → Fin k => M' (x u) (x l) - M (x u) (x l)) ≤ 6 / k := by
  refine an_le fun o x => ?_
  have hb : ∀ x : V → Fin k, |M' (x u) (x l) - M (x u) (x l)|
      ≤ |M' (x u) (x l) - 1| + |M (x u) (x l) - 1| := fun x => by
    rw [show M' (x u) (x l) - M (x u) (x l) = (M' (x u) (x l) - 1) - (M (x u) (x l) - 1) by ring]
    exact abs_sub _ _
  refine (condE_mono hb x).trans ?_
  rw [condE_add]
  have hS : ¬ (u ∈ o.toFinset ∧ l ∈ o.toFinset) := by
    rintro ⟨h1, h2⟩
    simp only [Option.mem_toFinset, Option.mem_def] at h1 h2
    exact h (Option.some.inj (h1.symm.trans h2))
  have h1 := condE_dev (e := (u, l)) h hS hM' x
  have h2 := condE_dev (e := (u, l)) h hS hM x
  have h3 : (6 : ℝ) / k = 3 / k + 3 / k := by ring
  rw [h3]
  exact add_le_add h1 h2

/-! ### Families of pairs of systems -/

variable {J : Type} [Fintype J]

/-- For every `j` two balanced systems. Every edge is changed for at most one `j`. -/
structure Fam (E : Finset (V × V)) (P₀ P₁ : J → V × V → Fin k → Fin k → ℝ)
    (a₀ a₁ : J → V → Fin k → ℝ) : Prop where
  adm₀ : ∀ j, ∀ e ∈ E, Adm k (P₀ j e)
  adm₁ : ∀ j, ∀ e ∈ E, Adm k (P₁ j e)
  pos₀ : ∀ j, ∀ e ∈ E, ∀ i c, 0 < P₀ j e i c
  pos₁ : ∀ j, ∀ e ∈ E, ∀ i c, 0 < P₁ j e i c
  bal₀ : ∀ j, Balanced E (P₀ j) (a₀ j)
  bal₁ : ∀ j, Balanced E (P₁ j) (a₁ j)
  disj : ∀ e ∈ E, ∀ j j', P₀ j e ≠ P₁ j e → P₀ j' e ≠ P₁ j' e → j = j'

section Defs

variable (G : SimpleGraph V) (E : Finset (V × V)) (P₀ P₁ : J → V × V → Fin k → Fin k → ℝ)
  (a₀ a₁ : J → V → Fin k → ℝ)

/-- The difference of the two functions. -/
noncomputable def Df (j : J) (m : List V) (x : V → Fin k) : ℝ :=
  Fs G E (P₁ j) (a₁ j) m x - Fs G E (P₀ j) (a₀ j) m x

/-- The largest change of the unary part at `v`. -/
noncomputable def vs (j : J) (m : List V) (v : V) : ℝ :=
  univ.sup' univ_nonempty fun c => |una (Df G E P₀ P₁ a₀ a₁ j m) v c|

/-- The sum over the family. -/
noncomputable def vS (m : List V) (v : V) : ℝ := ∑ j, vs G E P₀ P₁ a₀ a₁ j m v

/-- The invariant of the pair weights of the differences. -/
def Inv (A : ℝ) (m : List V) : Prop :=
  ∃ ω : J → Finset V → ℝ, (∀ j, Atom (Df G E P₀ P₁ a₀ a₁ j m) (ω j)) ∧
    (∀ j, ∀ i ∉ rest m, ∀ i', wt₂ (ω j) i i' = 0) ∧
    ∀ i ∈ rest m, ∀ i' ∈ rest m, i ≠ i' →
      ∑ j, wt₂ (ω j) i i' + A * (1100 * Quadratic.rate k) * Ysum G k m i i'
        ≤ A * (R G (zz k) univ m i i' - adjR G i i')

end Defs

variable {P₀ P₁ : J → V × V → Fin k → Fin k → ℝ} {a₀ a₁ : J → V → Fin k → ℝ}

theorem abs_una_le_vs (j : J) (m : List V) (v : V) (c : Fin k) :
    |una (Df G E P₀ P₁ a₀ a₁ j m) v c| ≤ vs G E P₀ P₁ a₀ a₁ j m v :=
  le_sup' (fun c => |una (Df G E P₀ P₁ a₀ a₁ j m) v c|) (mem_univ c)

theorem vs_nonneg (j : J) (m : List V) (v : V) : 0 ≤ vs G E P₀ P₁ a₀ a₁ j m v :=
  (abs_nonneg _).trans (abs_una_le_vs j m v 0)

theorem vS_nonneg (m : List V) (v : V) : 0 ≤ vS G E P₀ P₁ a₀ a₁ m v := sum_nonneg fun _ _ => vs_nonneg _ _ _

theorem una_Df (j : J) (m : List V) (v : V) (c : Fin k) : una (Df G E P₀ P₁ a₀ a₁ j m) v c
    = una (Fs G E (P₁ j) (a₁ j) m) v c - una (Fs G E (P₀ j) (a₀ j) m) v c := by
  unfold Df una
  simp only [expect_sub_distrib]; ring

namespace Fam

variable (hF : Fam E P₀ P₁ a₀ a₁) (hO : Orients G E) (hN : Num k t q)

theorem inv_nil {A : ℝ} : Inv G E P₀ P₁ a₀ a₁ A [] := by
  have h : ∀ j, Atom (Df G E P₀ P₁ a₀ a₁ j []) fun C =>
      ∑ v ∈ (univ : Finset V) with ({v} : Finset V) = C,
        8 ^ ({v} : Finset V).card * an fun x : V → Fin k => a₁ j v (x v) - a₀ j v (x v) := fun j => by
    refine Atom.of_family univ (fun v => ({v} : Finset V))
      (fun v x => a₁ j v (x v) - a₀ j v (x v)) _ 0 (fun v _ => ?_) (fun x => ?_) fun v _ => le_rfl
    · exact dep_coord (mem_singleton_self v) fun c => a₁ j v c - a₀ j v c
    · simp [Df, Fs, field, sum_sub_distrib]
  refine ⟨_, h, fun j i hi => absurd (mem_rest.mpr List.not_mem_nil) hi, fun i _ i' _ hii => ?_⟩
  have h0 : ∀ j, wt₂ (fun C => ∑ v ∈ (univ : Finset V) with ({v} : Finset V) = C,
      8 ^ ({v} : Finset V).card * an fun x : V → Fin k => a₁ j v (x v) - a₀ j v (x v)) i i' = 0 :=
    fun j => by
      rw [wt₂, Atom.sum_family]
      refine sum_eq_zero fun v _ => ?_
      by_cases h1 : i = v
      · subst h1; simp [memb, hii.symm]
      · simp [memb, h1]
  simp only [h0, sum_const_zero, Ysum, Y, mul_zero, add_zero, R, sub_self, le_refl]

include hF hO hN

theorem bg₀ (j : J) {m : List V} (h : ∀ w m', w :: m' <:+ m → Nice G k (zz k) t q y m' w) :
    Bg G E (P₀ j) (a₀ j) y m := bg hO (hF.adm₀ j) (hF.pos₀ j) (hF.bal₀ j) hN m h

theorem bg₁ (j : J) {m : List V} (h : ∀ w m', w :: m' <:+ m → Nice G k (zz k) t q y m' w) :
    Bg G E (P₁ j) (a₁ j) y m := bg hO (hF.adm₁ j) (hF.pos₁ j) (hF.bal₁ j) hN m h

omit hN in
/-- The changes of the matrices at `w`, summed over the family. -/
theorem sum_change (w l : V)
    [∀ j, Decidable (G.Adj w l ∧ mat E (P₀ j) w l ≠ mat E (P₁ j) w l)] :
    ∑ j, (if G.Adj w l ∧ mat E (P₀ j) w l ≠ mat E (P₁ j) w l then Quadratic.rate k else 0)
      ≤ Quadratic.rate k * adjR G w l := by
  classical
  have hr := Quadratic.rate_nonneg k
  by_cases h : G.Adj w l
  swap
  · rw [adjR_eq_zero h, mul_zero]
    exact (sum_eq_zero fun j _ => ite_eq_right fun h' => h h'.1).le
  rw [adjR, ite_eq_left h, mul_one, ← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_of_le_one_left hr ?_
  have : (univ.filter fun j => G.Adj w l ∧ mat E (P₀ j) w l ≠ mat E (P₁ j) w l).card ≤ 1 := by
    refine card_le_one.mpr fun j hj j' hj' => ?_
    have h1 := (mem_filter.mp hj).2.2
    have h2 := (mem_filter.mp hj').2.2
    by_cases he : (w, l) ∈ E
    · refine hF.disj _ he j j' (fun h => h1 ?_) fun h => h2 ?_ <;> simp [mat, he, h]
    · have he' : (l, w) ∈ E := ((hO.adj w l).mp h).resolve_left he
      refine hF.disj _ he' j j' (fun h => h1 ?_) fun h => h2 ?_ <;> simp [mat, he, h]
  exact_mod_cast this

/-- **One step for the whole family.** -/
theorem step {𝒱 : ℝ} (h𝒱 : 0 ≤ 𝒱) (hm : ∀ w m', w :: m' <:+ m → Nice G k (zz k) t q y m' w)
    (hw : Nice G k (zz k) t q y m w) (hv : vS G E P₀ P₁ a₀ a₁ m w ≤ 𝒱)
    (hI : Inv G E P₀ P₁ a₀ a₁ (8 * Quadratic.rate k * (1 + 𝒱)) m) :
    Inv G E P₀ P₁ a₀ a₁ (8 * Quadratic.rate k * (1 + 𝒱)) (w :: m) ∧
      ∀ i ∈ rest m, i ≠ w → |vS G E P₀ P₁ a₀ a₁ (w :: m) i - vS G E P₀ P₁ a₀ a₁ m i|
        ≤ 1650 * (8 * Quadratic.rate k * (1 + 𝒱)) * R G (zz k) univ m w i := by
  classical
  have hr := Quadratic.rate_nonneg k
  set r := Quadratic.rate k with hrdef
  set A := 8 * r * (1 + 𝒱) with hA
  have hA0 : 0 ≤ A := by positivity
  have hrA : r ≤ A := by rw [hA]; nlinarith
  have hwr : w ∈ rest m := mem_rest.mpr hw.nd
  have hRn := fun i j => Rz_nonneg (G := G) (k := k) m i j
  have hYn := fun a b c => Y_nonneg (G := G) (k := k) m a b c
  obtain ⟨ω, hω1, hω2, hω3⟩ := hI
  have hω0 : ∀ j, ∀ B, 0 ≤ ω j B := fun j => (hω1 j).nonneg
  -- the two systems
  have H0 := fun j => hF.bg₀ hO hN j hm
  have H1 := fun j => hF.bg₁ hO hN j hm
  have S0 := fun j => (H0 j).site hO (hF.adm₀ j) (hF.pos₀ j) (hF.bal₀ j) hN hw
  have S1 := fun j => (H1 j).site hO (hF.adm₁ j) (hF.pos₁ j) (hF.bal₁ j) hN hw
  have d0 := fun j c => ((H0 j).density hO (hF.adm₀ j) (hF.pos₀ j) (hF.bal₀ j) hN hw c).trans hN.err
  have d1 := fun j c => ((H1 j).density hO (hF.adm₁ j) (hF.pos₁ j) (hF.bal₁ j) hN hw c).trans hN.err
  have hden : ∀ {b : V → Fin k → ℝ}, (∀ c, |Real.log (den b w c)| ≤ 1 / 500) →
      ∀ c, den b w c ≤ 9 / 8 := by
    intro b hb c
    have h1 := (abs_le.mp (hb c)).2
    rw [Real.log_le_iff_le_exp (den_pos _ _ _)] at h1
    have h2 := (abs_le.mp (Real.abs_exp_sub_one_le (x := 1 / 500) (by norm_num [abs_of_pos]))).2
    norm_num [abs_of_pos] at h2
    linarith
  set Q := (rest m).erase w with hQ
  have hQ' : rest (w :: m) = Q := rest_cons
  let κ : V → ℝ := fun i => if i ∈ Q then r * R G (zz k) univ m w i else 0
  let L : J → V → V → ℝ := fun j i i' => if i ∈ Q ∧ i' ∈ Q then r ^ 2 * Y G k m w i i'
    else pw₃ 8 w (Fs G E (P₀ j) (a₀ j) m) i i' + pw₃ 8 w (Fs G E (P₁ j) (a₁ j) m) i i'
  let p : J → V → ℝ := fun j l =>
    if G.Adj w l ∧ mat E (P₀ j) w l ≠ mat E (P₁ j) w l then r else 0
  let σ : J → ℝ := fun j => 3 * vs G E P₀ P₁ a₀ a₁ j m w
  have hp0 : ∀ j l, 0 ≤ p j l := fun j l => by simp only [p]; split_ifs <;> [exact hr; exact le_rfl]
  have hκ0 : ∀ i, 0 ≤ κ i := fun i => by
    simp only [κ]; split_ifs
    · exact mul_nonneg hr (hRn _ _)
    · exact le_rfl
  have hB : ∀ (P : V × V → Fin k → Fin k → ℝ) (a : V → Fin k → ℝ) (j : J), Bg G E P a y m →
      (∀ i i', pw₃ 8 w (Fs G E P a m) i i' ≤ pw₃ 8 w (Fs G E (P₀ j) (a₀ j) m) i i'
        + pw₃ 8 w (Fs G E (P₁ j) (a₁ j) m) i i') →
      Bds w (Fs G E P a m) (nbIn G (rest m) w) κ (L j) := by
    intro P a j H hle
    refine ⟨fun i => ?_, fun i i' hii => ?_⟩
    · simp only [κ]
      split_ifs with h1 h2 h2
      · have := H.kappa hN hw.nd (mem_erase.mp h2).2 (mem_erase.mp h2).1
        rwa [ite_eq_left h1] at this
      · exact absurd (mem_erase.mpr (mem_nbIn.mp h1).1) h2
      · have := H.kappa hN hw.nd (mem_erase.mp h2).2 (mem_erase.mp h2).1
        rwa [ite_eq_right h1] at this
      · rw [add_zero, pwu]
        split_ifs with h3
        · exact le_rfl
        · rw [pw_eq_zero H.state.dep fun h => h2 (mem_erase.mpr ⟨h3, h⟩)]
    · simp only [L]
      split_ifs with h
      · exact H.third w hwr i (mem_erase.mp h.1).2 i' (mem_erase.mp h.2).2 (mem_erase.mp h.1).1.symm
          (mem_erase.mp h.2).1.symm hii
      · exact hle i i'
  have B0 := fun j => hB _ _ j (H0 j) fun i i' => le_add_of_nonneg_right (pw₃_nonneg _ _ _ _)
  have B1 := fun j => hB _ _ j (H1 j) fun i i' => le_add_of_nonneg_left (pw₃_nonneg _ _ _ _)
  have hσ : ∀ j c, |den (una (Fs G E (P₁ j) (a₁ j) m)) w c - den (una (Fs G E (P₀ j) (a₀ j) m)) w c|
      ≤ σ j := by
    intro j c
    have h1 := log_den_sub_le (b := una (Fs G E (P₀ j) (a₀ j) m)) (b' := una (Fs G E (P₁ j) (a₁ j) m))
      (v := w) (fun c => by rw [← una_Df]; exact abs_una_le_vs j m w c) c
    have e : ∀ b : V → Fin k → ℝ, den b w c = Real.exp (Real.log (den b w c)) := fun b =>
      (Real.exp_log (den_pos b w c)).symm
    have h2 := abs_exp_sub_le (M := 9 / 8) ((e _).symm.le.trans (hden (d1 j) c))
      ((e _).symm.le.trans (hden (d0 j) c))
    rw [← e, ← e] at h2
    have := vs_nonneg (G := G) (E := E) (P₀ := P₀) (P₁ := P₁) (a₀ := a₀) (a₁ := a₁) j m w
    simp only [σ]; linarith
  have hpb : ∀ j, ∀ l ∈ nbIn G (rest m) w, 8 * an (fun x : V → Fin k =>
      mat E (P₁ j) w l (x w) (x l) - mat E (P₀ j) w l (x w) (x l)) ≤ p j l := by
    intro j l hl
    obtain ⟨⟨hlw, -⟩, hadj⟩ := mem_nbIn.mp hl
    simp only [p]
    split_ifs with h
    · have := an_mat_sub_le (V := V) (mat_adm hO (hF.adm₀ j) hadj) (mat_adm hO (hF.adm₁ j) hadj)
        (u := w) (l := l) hlw.symm
      have e : r = 8 * (6 / k) := by rw [hrdef, Quadratic.rate]; ring
      rw [e]; linarith
    · have : mat E (P₀ j) w l = mat E (P₁ j) w l := by
        by_contra h'; exact h ⟨hadj, h'⟩
      simp only [this, sub_self]
      have : an (fun _ : V → Fin k => (0 : ℝ)) ≤ 0 := an_le_of_abs fun _ => by simp
      linarith
  have hvary := fun j => vary (S0 j) (S1 j) (B0 j) (B1 j) (hω1 j) (hden (d0 j)) (hσ j) (hp0 j) (hpb j)
    (Real.log (𝔼 c, Real.exp (una (Fs G E (P₀ j) (a₀ j) m) w c)))
    (Real.log (𝔼 c, Real.exp (una (Fs G E (P₁ j) (a₁ j) m) w c)))
  choose ω' hω'1 hω'2 hω'3 using hvary
  -- sums over the family
  have hpS : ∀ l, ∑ j, p j l ≤ r * adjR G w l := fun l => hF.sum_change hO w l
  have hωp : ∀ i ∈ Q, ∑ j, wt₂ (ω j) w i + A * (1100 * r) * Ysum G k m w i + ∑ j, p j i
      ≤ A * R G (zz k) univ m w i := by
    intro i hi
    obtain ⟨hiw, hi⟩ := mem_erase.mp hi
    have h1 := hω3 w hwr i hi hiw.symm
    have h2 := mul_le_mul_of_nonneg_right hrA (adjR_nonneg (G := G) w i)
    linarith [hpS i]
  let μ : J → ℝ := fun j => σ j + (∑ l ∈ univ.erase w, wt₂ (ω j) w l + ∑ l ∈ nbIn G (rest m) w, p j l)
  have hrow : ∑ l ∈ Q, R G (zz k) univ m w l ≤ 2 * q := by rw [← hQ']; exact hw.row
  have hμ : ∑ j, μ j ≤ 4 * (1 + 𝒱) := by
    have h1 : ∀ j, ∑ l ∈ univ.erase w, wt₂ (ω j) w l = ∑ l ∈ Q, wt₂ (ω j) w l := fun j => by
      refine (sum_subset (erase_subset_erase w (subset_univ (rest m))) fun l hl hlQ => ?_).symm
      rw [wt₂_comm]
      exact hω2 j l (fun h => hlQ (mem_erase.mpr ⟨ne_of_mem_erase hl, h⟩)) w
    have h2 : ∀ j, ∑ l ∈ nbIn G (rest m) w, p j l ≤ ∑ l ∈ Q, p j l := fun j =>
      sum_le_sum_of_subset_of_nonneg (fun l hl => mem_erase.mpr (mem_nbIn.mp hl).1) fun l _ _ => hp0 j l
    have h3 : ∑ j, μ j ≤ ∑ j, σ j + ∑ l ∈ Q, (∑ j, wt₂ (ω j) w l + ∑ j, p j l) := by
      have e : ∑ l ∈ Q, (∑ j, wt₂ (ω j) w l + ∑ j, p j l)
          = ∑ j, (∑ l ∈ Q, wt₂ (ω j) w l + ∑ l ∈ Q, p j l) := by
        rw [sum_add_distrib, sum_add_distrib]
        congr 1 <;> exact sum_comm
      rw [e, ← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      simp only [μ]; rw [h1 j]; linarith [h2 j]
    have h4 : ∑ l ∈ Q, (∑ j, wt₂ (ω j) w l + ∑ j, p j l) ≤ A * (2 * q) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hrow hA0)
      rw [mul_sum]
      refine sum_le_sum fun l hl => ?_
      have := mul_nonneg (mul_nonneg hA0 (show 0 ≤ 1100 * r by linarith)) (Ysum_nonneg (G := G) (k := k) m w l)
      linarith [hωp l hl]
    have h5 : ∑ j, σ j ≤ 3 * 𝒱 := by
      simp only [σ]; rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hv (by norm_num)
    have h6 : A * (2 * q) = 16 * (r * q) * (1 + 𝒱) := by rw [hA]; ring
    have h7 := mul_le_mul_of_nonneg_right (show 16 * (r * q) ≤ 1 by linarith [hN.rq])
      (show 0 ≤ 1 + 𝒱 by linarith)
    rw [h6] at h4
    linarith
  have hμ0 : ∀ j, 0 ≤ μ j := fun j => add_nonneg (mul_nonneg (by norm_num) (vs_nonneg _ _ _))
    (add_nonneg (sum_nonneg fun _ _ => wt₂_nonneg (hω0 j) _ _) (sum_nonneg fun _ _ => hp0 j _))
  have hAr : 4 * (1 + 𝒱) * r = A / 2 := by rw [hA]; ring
  constructor
  · -- the pair weights
    have hdep : ∀ j, Dep Q (Df G E P₀ P₁ a₀ a₁ j (w :: m)) := fun j => by
      have h0 := ((H0 j).cons hO (hF.adm₀ j) (hF.pos₀ j) (hF.bal₀ j) hN hw).state.dep
      have h1 := ((H1 j).cons hO (hF.adm₁ j) (hF.pos₁ j) (hF.bal₁ j) hN hw).state.dep
      rw [hQ'] at h0 h1
      exact h1.sub h0
    have hres := fun j => Atom.restrict (hdep j) (hω'1 j)
    choose ω'' g1 g2 g3 using hres
    refine ⟨ω'', g1, fun j i hi i' => g2 j i (by rwa [hQ'] at hi) i', fun i hi i' hi' hii => ?_⟩
    rw [hQ'] at hi hi'
    obtain ⟨hiw, hir⟩ := mem_erase.mp hi
    obtain ⟨hi'w, hi'r⟩ := mem_erase.mp hi'
    set ρi := R G (zz k) univ m w i
    set ρi' := R G (zz k) univ m w i'
    have ri : 0 ≤ ρi := hRn _ _
    have ri' : 0 ≤ ρi' := hRn _ _
    set Yw := Y G k m w i i'
    have hYw : 0 ≤ Yw := hYn _ _ _
    have b1 : ∑ j, wt₂ (ω'' j) i i' ≤ ∑ j, wt₂ (ω j) i i' + 1100 * ((∑ j, wt₂ (ω j) w i + ∑ j, p j i)
        * (r * ρi') + (∑ j, wt₂ (ω j) w i' + ∑ j, p j i') * (r * ρi)
        + (∑ j, μ j) * (r ^ 2 * Yw + r * ρi * (r * ρi'))) := by
      rw [← sum_add_distrib, ← sum_add_distrib, sum_mul, sum_mul, sum_mul, ← sum_add_distrib,
        ← sum_add_distrib, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun j _ => (g3 j i i').trans ((hω'2 j i i' hiw hi'w hii).trans (le_of_eq ?_))
      simp only [κ, L, hi, hi', and_self, ite_true, μ]
      rfl
    have y1 := Ysum_nonneg (G := G) (k := k) m w i
    have y2 := Ysum_nonneg (G := G) (k := k) m w i'
    have c0 : 0 ≤ A * (1100 * r) := mul_nonneg hA0 (by linarith)
    have hωi := hωp i hi
    have hωi' := hωp i' hi'
    have sw : ∀ i, 0 ≤ ∑ j, wt₂ (ω j) w i := fun i => sum_nonneg fun j _ => wt₂_nonneg (hω0 j) _ _
    have sp : ∀ i, 0 ≤ ∑ j, p j i := fun i => sum_nonneg fun j _ => hp0 j i
    have t1 : (∑ j, wt₂ (ω j) w i + ∑ j, p j i) * (r * ρi') ≤ A * ρi * (r * ρi') :=
      mul_le_mul_of_nonneg_right (by linarith [mul_nonneg c0 y1]) (mul_nonneg hr ri')
    have t2 : (∑ j, wt₂ (ω j) w i' + ∑ j, p j i') * (r * ρi) ≤ A * ρi' * (r * ρi) :=
      mul_le_mul_of_nonneg_right (by linarith [mul_nonneg c0 y2]) (mul_nonneg hr ri)
    have t3 : (∑ j, μ j) * (r ^ 2 * Yw + r * ρi * (r * ρi')) ≤ A / 2 * (r * Yw + r * (ρi * ρi')) := by
      refine (mul_le_mul_of_nonneg_right hμ (by positivity)).trans (le_of_eq ?_)
      rw [← hAr]; ring
    -- the recursion for the triples
    have hY := Ysum_cons (G := G) (k := k) (u := w) hw.nd hiw hi'w hir hi'r
      (show ∑ l ∈ rest (w :: m), R G (zz k) univ m w l ≤ 2 * q from hw.row)
    have t4 := mul_le_mul_of_nonneg_left hY c0
    have t5 : 1700 * r * ρi * (A * (1100 * r) * Ysum G k m w i') ≤ 1700 * r * ρi * (A * ρi') :=
      mul_le_mul_of_nonneg_left (by linarith [sw i', sp i']) (by positivity)
    have t6 : 1700 * r * ρi' * (A * (1100 * r) * Ysum G k m w i) ≤ 1700 * r * ρi' * (A * ρi) :=
      mul_le_mul_of_nonneg_left (by linarith [sw i, sp i]) (by positivity)
    have t7 : A * (1100 * r) * (Yw + ρi * ρi') * (3400 * (r * q)) ≤ A * (1100 * r) * (Yw + ρi * ρi')
        * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith [hN.rq]) (by positivity)
    have hold := hω3 i hir i' hi'r hii
    have hR : R G (zz k) univ (w :: m) i i' = R G (zz k) univ m i i' + zz k * ρi * ρi' := by
      rw [R, ite_eq_left (mem_univ w), R_comm univ m i w]
    have hz : zz k = 6700 * r := rfl
    rw [hR]
    simp only [← hrdef] at t4 hold ⊢
    have t8 : zz k * ρi * ρi' * A = 6700 * r * ρi * ρi' * A := by rw [hz]
    linarith
  · -- the unary parts
    intro i hir hiw
    have hi : i ∈ Q := mem_erase.mpr ⟨hiw, hir⟩
    set ρi := R G (zz k) univ m w i
    have ri : 0 ≤ ρi := hRn _ _
    have key : ∀ j, |vs G E P₀ P₁ a₀ a₁ j (w :: m) i - vs G E P₀ P₁ a₀ a₁ j m i|
        ≤ 1100 * (wt₂ (ω j) w i + p j i + μ j * (r * ρi)) := by
      intro j
      have h1 : ∀ c, |una (Df G E P₀ P₁ a₀ a₁ j (w :: m)) i c - una (Df G E P₀ P₁ a₀ a₁ j m) i c|
          ≤ 1100 * (wt₂ (ω j) w i + p j i + μ j * (r * ρi)) := fun c => by
        refine (hω'3 j i hiw c).trans (le_of_eq ?_)
        simp only [κ, hi, ite_true, μ]
        rfl
      rw [abs_le]
      constructor
      · have : vs G E P₀ P₁ a₀ a₁ j m i ≤ vs G E P₀ P₁ a₀ a₁ j (w :: m) i
            + 1100 * (wt₂ (ω j) w i + p j i + μ j * (r * ρi)) := sup'_le _ _ fun c _ => by
          have h2 := abs_una_le_vs (G := G) (E := E) (P₀ := P₀) (P₁ := P₁) (a₀ := a₀) (a₁ := a₁) j (w :: m) i c
          have h3 := abs_le.mp (h1 c)
          have h4 := abs_le.mp h2
          rw [abs_le]; constructor <;> linarith
        linarith
      · have : vs G E P₀ P₁ a₀ a₁ j (w :: m) i ≤ vs G E P₀ P₁ a₀ a₁ j m i
            + 1100 * (wt₂ (ω j) w i + p j i + μ j * (r * ρi)) := sup'_le _ _ fun c _ => by
          have h2 := abs_una_le_vs (G := G) (E := E) (P₀ := P₀) (P₁ := P₁) (a₀ := a₀) (a₁ := a₁) j m i c
          have h3 := abs_le.mp (h1 c)
          have h4 := abs_le.mp h2
          rw [abs_le]; constructor <;> linarith
        linarith
    unfold vS
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => key j).trans ?_)
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← sum_mul]
    have c0 : 0 ≤ A * (1100 * r) := mul_nonneg hA0 (by linarith)
    have h1 := hωp i hi
    have h2 := mul_nonneg c0 (Ysum_nonneg (G := G) (k := k) m w i)
    have h3 := mul_le_mul_of_nonneg_right hμ (mul_nonneg hr ri)
    have h4 : 4 * (1 + 𝒱) * (r * ρi) = A / 2 * ρi := by rw [← hAr]; ring
    rw [h4] at h3
    linarith

end Fam

end Outerplanar.Wecc.Dichotomy
