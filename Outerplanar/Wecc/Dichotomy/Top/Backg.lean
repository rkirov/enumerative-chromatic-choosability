/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Top.Plan
import Outerplanar.Wecc.Dichotomy.Top.Third
import Outerplanar.Wecc.Dichotomy.Top.Vary

/-!
# One system along a list of admissible steps

`Fs G E P a m` is the function of the Gibbs law after the vertices in the list `m` are averaged out. For a list
all of whose steps are `Nice` (`Plan.lean`), `bg` bounds its pair weights by the recursion `R`, the single
weights for a change of many labels (`Marked`) and the weights of triples by the recursion `Y`.

The numbers are collected in `Num`: the product of `rate k = 48 / k` and `q` is at most `10⁻⁷`.

`Ysum_cons` is the recursion for the sum of `Y` over the third vertex.

## Provenance

Part of the proof in `Outerplanar/Wecc/LinearThreshold.md`. By Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k] {G : SimpleGraph V} {t q : ℕ}
  {E : Finset (V × V)} {P : V × V → Fin k → Fin k → ℝ} {a : V → Fin k → ℝ} {m : List V}
  {u v w y i j : V}

/-- The function after averaging out the vertices in the list. -/
noncomputable def Fs (G : SimpleGraph V) (E : Finset (V × V)) (P : V × V → Fin k → Fin k → ℝ)
    (a : V → Fin k → ℝ) : List V → (V → Fin k) → ℝ
  | [] => field a
  | u :: m => nxt u (Fs G E P a m) (mat E P u) (nbIn G (rest m) u)

/-- The larger step of the recursion for the differences. -/
noncomputable def zz (k : ℕ) : ℝ := 6700 * Quadratic.rate k

/-- The numerical hypotheses. -/
structure Num (k t q : ℕ) : Prop where
  lt : t + 1 ≤ q
  rq : Quadratic.rate k * q ≤ 1 / 10 ^ 7

namespace Num

variable (h : Num k t q)
include h

theorem rt : Quadratic.rate k * t ≤ 1 / 10 ^ 7 :=
  (mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.le_succ t).trans h.lt)
    (Quadratic.rate_nonneg k)).trans h.rq

theorem one_le : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.le_add_left 1 t).trans h.lt

theorem r_le : Quadratic.rate k ≤ 1 / 10 ^ 7 :=
  (le_mul_of_one_le_right (Quadratic.rate_nonneg k) h.one_le).trans h.rq

theorem small_step : Small (Quadratic.step k) t q :=
  ⟨Quadratic.step_nonneg k, by
    have := h.rq
    have e : 16 * Quadratic.step k * q = 528 * (Quadratic.rate k * q) := by
      rw [Quadratic.step]; ring
    rw [e]; linarith, h.lt⟩

theorem small_zz : Small (zz k) t q :=
  ⟨mul_nonneg (by norm_num) (Quadratic.rate_nonneg k), by
    have := h.rq
    have e : 16 * zz k * q = 107200 * (Quadratic.rate k * q) := by rw [zz]; ring
    rw [e]; linarith, h.lt⟩

theorem step_le : Quadratic.step k ≤ zz k := by
  have := Quadratic.rate_nonneg k
  unfold Quadratic.step zz; linarith

theorem qk : 48 * (q : ℝ) ≤ k := by
  have hk : (0 : ℝ) < k := k_pos
  have := h.rq
  rw [Quadratic.rate, div_mul_eq_mul_div, div_le_iff₀ hk] at this
  have : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  linarith

theorem beta : 104 * Quadratic.step k * t ≤ 1 / 2000 := by
  have e : 104 * Quadratic.step k * t = 3432 * (Quadratic.rate k * t) := by
    rw [Quadratic.step]; ring
  rw [e]; linarith [h.rt]

theorem err : 2 * (104 * Quadratic.step k * t) + 16 * q / k ≤ 1 / 500 := by
  have e : (16 : ℝ) * q / k = 1 / 3 * (Quadratic.rate k * q) := by rw [Quadratic.rate]; ring
  rw [e]; linarith [h.beta, h.rq]

end Num

/-! ### The recursion for triples -/

/-- The recursion for the weights of triples. -/
noncomputable def Y (G : SimpleGraph V) (k : ℕ) : List V → V → V → V → ℝ
  | [], _, _, _ => 0
  | u :: m, a, b, c => Y G k m a b c + 1700 * Quadratic.rate k
      * ((R G (zz k) univ m u a * Y G k m u b c + R G (zz k) univ m u b * Y G k m u a c
        + R G (zz k) univ m u c * Y G k m u a b)
        + R G (zz k) univ m u a * R G (zz k) univ m u b * R G (zz k) univ m u c)

theorem zz_nonneg (k : ℕ) : 0 ≤ zz k := mul_nonneg (by norm_num) (Quadratic.rate_nonneg k)

theorem Rz_nonneg (m : List V) (i j : V) : 0 ≤ R G (zz k) univ m i j := R_nonneg (zz_nonneg k) _ _ _ _

theorem Y_nonneg (m : List V) (a b c : V) : 0 ≤ Y G k m a b c := by
  induction m generalizing a b c with
  | nil => exact le_rfl
  | cons u m ih =>
    have h := fun i j => Rz_nonneg (G := G) (k := k) m i j
    have hr := Quadratic.rate_nonneg k
    rw [Y]
    have := ih a b c; have := ih u b c; have := ih u a c; have := ih u a b
    have := h u a; have := h u b; have := h u c
    positivity

theorem Y_symm (m : List V) : ∀ a b c : V, Y G k m a b c = Y G k m b a c ∧ Y G k m a b c = Y G k m a c b := by
  induction m with
  | nil => exact fun _ _ _ => ⟨rfl, rfl⟩
  | cons u m ih =>
    intro a b c
    constructor
    · rw [Y, Y, (ih a b c).1, (ih u a b).2]; ring
    · rw [Y, Y, (ih a b c).2, (ih u b c).2]; ring

/-- The sum over the third vertex. -/
noncomputable def Ysum (G : SimpleGraph V) (k : ℕ) (m : List V) (i j : V) : ℝ :=
  ∑ c ∈ (rest m).filter (fun c => c ≠ i ∧ c ≠ j), Y G k m c i j

theorem Ysum_nonneg (m : List V) (i j : V) : 0 ≤ Ysum G k m i j := sum_nonneg fun _ _ => Y_nonneg _ _ _ _

theorem Ysum_comm (m : List V) (i j : V) : Ysum G k m i j = Ysum G k m j i := by
  unfold Ysum
  refine sum_congr (by ext c; simp only [mem_filter]; tauto) fun c _ => (Y_symm m c i j).2

/-- **The recursion for the sum over the third vertex.** -/
theorem Ysum_cons {ρ : ℝ} (hu : u ∉ m) (hi : i ≠ u) (hj : j ≠ u) (hir : i ∈ rest m) (hjr : j ∈ rest m)
    (hρ : ∑ w ∈ rest (u :: m), R G (zz k) univ m u w ≤ ρ) :
    Ysum G k (u :: m) i j ≤ Ysum G k m i j - Y G k m u i j + 1700 * Quadratic.rate k
      * (R G (zz k) univ m u i * Ysum G k m u j + R G (zz k) univ m u j * Ysum G k m u i
        + (Y G k m u i j + R G (zz k) univ m u i * R G (zz k) univ m u j) * ρ) := by
  have hr := Quadratic.rate_nonneg k
  have hR := fun i j => Rz_nonneg (G := G) (k := k) m i j
  have hY := fun a b c => Y_nonneg (G := G) (k := k) m a b c
  set S := (rest (u :: m)).filter fun c => c ≠ i ∧ c ≠ j with hS
  have hSsub : S ⊆ rest (u :: m) := filter_subset _ _
  have hur : u ∈ rest m := mem_rest.mpr hu
  have e1 : ∑ c ∈ S, Y G k m c i j = Ysum G k m i j - Y G k m u i j := by
    have h1 : (rest m).filter (fun c => c ≠ i ∧ c ≠ j) = insert u S := by
      ext c
      simp only [hS, mem_filter, mem_insert, rest_cons, mem_erase]
      by_cases h : c = u
      · subst h; simp [hur, hi.symm, hj.symm]
      · simp [h]
    have h2 : u ∉ S := fun h => by
      have := hSsub h
      rw [rest_cons] at this
      exact (mem_erase.mp this).1 rfl
    rw [Ysum, h1, sum_insert h2]; ring
  have e2 : ∀ j', j' ∈ rest m → j' ≠ u → (∀ c ∈ S, c ≠ j') →
      ∑ c ∈ S, Y G k m u c j' ≤ Ysum G k m u j' := by
    intro j' _ _ hc
    rw [Ysum, sum_congr rfl fun c _ => (Y_symm m u c j').1]
    refine sum_le_sum_of_subset_of_nonneg (fun c hcS => ?_) fun _ _ _ => hY _ _ _
    have h1 := hSsub hcS
    rw [rest_cons] at h1
    exact mem_filter.mpr ⟨(mem_erase.mp h1).2, (mem_erase.mp h1).1, hc c hcS⟩
  have e3 : ∑ c ∈ S, R G (zz k) univ m u c ≤ ρ :=
    (sum_le_sum_of_subset_of_nonneg hSsub fun _ _ _ => hR _ _).trans hρ
  have e4 : Ysum G k (u :: m) i j = ∑ c ∈ S, Y G k m c i j + 1700 * Quadratic.rate k
      * (R G (zz k) univ m u i * ∑ c ∈ S, Y G k m u c j + R G (zz k) univ m u j * ∑ c ∈ S, Y G k m u c i
        + (Y G k m u i j + R G (zz k) univ m u i * R G (zz k) univ m u j)
          * ∑ c ∈ S, R G (zz k) univ m u c) := by
    rw [Ysum]
    simp only [Y, mul_sum]
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun c _ => by ring
  rw [e4, e1]
  have f1 := mul_le_mul_of_nonneg_left (e2 j hjr hj fun c hc => (mem_filter.mp hc).2.2) (hR u i)
  have f2 := mul_le_mul_of_nonneg_left (e2 i hir hi fun c hc => (mem_filter.mp hc).2.1) (hR u j)
  have f3 := mul_le_mul_of_nonneg_left e3 (add_nonneg (hY u i j) (mul_nonneg (hR u i) (hR u j)))
  have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add f1 f2) f3)
    (show 0 ≤ 1700 * Quadratic.rate k by linarith)
  linarith

/-! ### One system -/

/-- The bounds along a list. -/
structure Bg (G : SimpleGraph V) (E : Finset (V × V)) (P : V × V → Fin k → Fin k → ℝ)
    (a : V → Fin k → ℝ) (y : V) (m : List V) : Prop where
  state : State G E P a m (Fs G E P a m) (2 * m.length) m.length
  marked : Marked G y m (Fs G E P a m)
  third : ∀ i ∈ rest m, ∀ j ∈ rest m, ∀ l ∈ rest m, i ≠ j → i ≠ l → j ≠ l →
    pw₃ 8 i (Fs G E P a m) j l ≤ Quadratic.rate k ^ 2 * Y G k m i j l

variable (hO : Orients G E) (hP : ∀ e ∈ E, Adm k (P e)) (hP0 : ∀ e ∈ E, ∀ i j, 0 < P e i j)
  (ha : Balanced E P a) (hN : Num k t q)
include hO hP hP0 ha hN

/-- The density at the next vertex. -/
theorem Bg.density (H : Bg G E P a y m) (hv : Nice G k (zz k) t q y m v) (c : Fin k) :
    |Real.log (den (una (Fs G E P a m)) v c)| ≤ 2 * (104 * Quadratic.step k * t) + 16 * q / k :=
  H.state.density hO hP hP0 ha (mem_rest.mpr hv.nd) hv.card hN.qk
    (hv.sup _ H.state.dep H.marked H.state.pair) (by linarith [hN.beta]) c

theorem Bg.site (H : Bg G E P a y m) (hv : Nice G k (zz k) t q y m v) :
    Site v (Fs G E P a m) (mat E P v) (nbIn G (rest m) v) (den (una (Fs G E P a m)) v) q
      (104 * Quadratic.step k * t) := by
  have hr := Quadratic.rate_nonneg k
  refine (H.state.toSite hO hP hP0 ha (mem_rest.mpr hv.nd) hv.card hN.qk
    (hv.sup _ H.state.dep H.marked H.state.pair) (by linarith [hN.beta]) ?_).2
  have h1 : ∑ w ∈ (rest m).erase v, pw 8 (Fs G E P a m) v w
      ≤ Quadratic.rate k * ∑ w ∈ (rest m).erase v, R G (zz k) univ m v w := by
    rw [mul_sum]
    refine sum_le_sum fun w hw => ?_
    obtain ⟨hwv, hw⟩ := mem_erase.mp hw
    refine (H.state.pair v (mem_rest.mpr hv.nd) w hw hwv.symm).trans
      (mul_le_mul_of_nonneg_left ?_ hr)
    linarith [R_mono_step (G := G) (Quadratic.step_nonneg k) hN.step_le univ m v w,
      adjR_nonneg (G := G) v w]
  have h2 := hv.row
  rw [rest_cons] at h2
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 hr)
  have h4 : 48 / (k : ℝ) * q = Quadratic.rate k * q := rfl
  linarith [hN.rq]

omit hP hP0 ha hO in
/-- The interaction of the next vertex, against the recursions. -/
theorem Bg.kappa (H : Bg G E P a y m) (hv : v ∉ m) (hi : i ∈ rest m) (hiv : i ≠ v) :
    pwu 8 v (Fs G E P a m) i + (if i ∈ nbIn G (rest m) v then (48 / k : ℝ) else 0)
      ≤ Quadratic.rate k * R G (zz k) univ m v i :=
  (H.state.single_le (mem_rest.mpr hv) hi hiv).trans (mul_le_mul_of_nonneg_left
    (R_mono_step (Quadratic.step_nonneg k) hN.step_le _ _ _ _) (Quadratic.rate_nonneg k))

theorem Bg.cons (H : Bg G E P a y m) (hv : Nice G k (zz k) t q y m v) : Bg G E P a y (v :: m) := by
  have hS := H.site hO hP hP0 ha hN hv
  have hvr : v ∈ rest m := mem_rest.mpr hv.nd
  have hr := Quadratic.rate_nonneg k
  refine ⟨?_, H.marked.cons H.state hvr hS, ?_⟩
  · have h := H.state.elim hO hvr hS
    have e2 : (2 * ((v :: m).length : ℕ) : ℝ) = 2 * m.length + 2 := by
      rw [List.length_cons]; push_cast; ring
    have e3 : (((v :: m).length : ℕ) : ℝ) = m.length + 1 := by simp
    rw [e2, e3]; exact h
  · intro i hi j hj l hl hij hil hjl
    rw [rest_cons] at hi hj hl
    obtain ⟨hiv, hi⟩ := mem_erase.mp hi
    obtain ⟨hjv, hj⟩ := mem_erase.mp hj
    obtain ⟨hlv, hl⟩ := mem_erase.mp hl
    refine (third_update hS _ hij hil hjl).trans ?_
    have k0 : ∀ i, 0 ≤ pwu 8 v (Fs G E P a m) i + (if i ∈ nbIn G (rest m) v then (48 / k : ℝ) else 0) :=
      fun i => add_nonneg (pwu_nonneg i) (by split_ifs <;> positivity)
    have ki := H.kappa hN hv.nd hi hiv
    have kj := H.kappa hN hv.nd hj hjv
    have kl := H.kappa hN hv.nd hl hlv
    have t0 := H.third i hi j hj l hl hij hil hjl
    have t1 := H.third v hvr j hj l hl hjv.symm hlv.symm hjl
    have t2 := H.third v hvr i hi l hl hiv.symm hlv.symm hil
    have t3 := H.third v hvr i hi j hj hiv.symm hjv.symm hij
    have p := pw₃_nonneg (Λ := 8) v (Fs G E P a m)
    have r0 := fun i => mul_nonneg hr (Rz_nonneg (G := G) (k := k) m v i)
    have e1 := mul_le_mul ki t1 (p j l) (r0 i)
    have e2 := mul_le_mul kj t2 (p i l) (r0 j)
    have e3 := mul_le_mul kl t3 (p i j) (r0 l)
    have e4 := mul_le_mul (mul_le_mul ki kj (k0 j) (r0 i)) kl (k0 l) (mul_nonneg (r0 i) (r0 j))
    rw [Y]
    calc _ ≤ Quadratic.rate k ^ 2 * Y G k m i j l + 1700
          * ((Quadratic.rate k * R G (zz k) univ m v i * (Quadratic.rate k ^ 2 * Y G k m v j l)
          + Quadratic.rate k * R G (zz k) univ m v j * (Quadratic.rate k ^ 2 * Y G k m v i l)
          + Quadratic.rate k * R G (zz k) univ m v l * (Quadratic.rate k ^ 2 * Y G k m v i j))
          + Quadratic.rate k * R G (zz k) univ m v i * (Quadratic.rate k * R G (zz k) univ m v j)
            * (Quadratic.rate k * R G (zz k) univ m v l)) := by linarith
      _ = _ := by ring

omit hP hP0 hN hO in
theorem Bg.nil : Bg G E P a y [] := by
  refine ⟨?_, marked_init G y a, fun i _ j _ l _ hij _ _ => ?_⟩
  · have := State.init (G := G) (E := E) (P := P) ha.centred
    simpa [Fs] using this
  · have h := (State.init (G := G) (E := E) (P := P) ha.centred).pair i (by simp [mem_rest]) j
      (by simp [mem_rest]) hij
    have h1 : pw 8 (Fs G E P a []) i j ≤ 0 := by
      refine h.trans (le_of_eq ?_)
      change _ * (adjR G i j - adjR G i j) = 0
      rw [sub_self, mul_zero]
    have h2 : pw₃ 8 i (Fs G E P a []) j l ≤ pw 8 (Fs G E P a []) i j := by
      unfold pw₃ pw wt₂
      refine div_le_div_of_nonneg_right (sum_le_sum fun B _ => ?_) (by norm_num)
      refine mul_le_mul_of_nonneg_left ?_ (arr_nonneg _ _ _)
      refine mul_le_mul_of_nonneg_left ?_ (memb_nonneg _ _)
      refine mul_le_of_le_one_right (memb_nonneg _ _) ?_
      unfold memb; split_ifs <;> norm_num
    rw [Y, mul_zero]
    exact h2.trans h1

/-- **The bounds along a list of admissible steps.** -/
theorem bg : ∀ m : List V, (∀ w m', w :: m' <:+ m → Nice G k (zz k) t q y m' w) → Bg G E P a y m
  | [], _ => Bg.nil ha
  | v :: m, h => (bg m fun w m' hm => h w m' (hm.trans (List.suffix_cons v m))).cons hO hP hP0 ha hN
      (h v m (List.suffix_refl _))

omit hP hN hO ha in
/-- The function depends only on the set of the remaining vertices. -/
theorem Fs_congr {m m' : List V} {D γ D' γ' : ℝ} (H : State G E P a m (Fs G E P a m) D γ)
    (H' : State G E P a m' (Fs G E P a m') D' γ') (h : rest m = rest m') :
    Fs G E P a m = Fs G E P a m' := by
  funext x
  have h1 := H.repr x
  have h2 := H'.repr x
  rw [← h, h1] at h2
  have h3 : 0 < edgeProd (edgesIn E (rest m)) P x :=
    prod_pos fun e he => hP0 e (mem_filter.mp he).1 _ _
  exact Real.exp_injective (mul_right_cancel₀ h3.ne' h2)

end Outerplanar.Wecc.Dichotomy
