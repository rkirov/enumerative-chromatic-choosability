/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Conditional
import Outerplanar.Wecc.Dichotomy.Top.Dens
import Outerplanar.Wecc.Dichotomy.Top.Site
import Outerplanar.Wecc.Dichotomy.Top.Walks

/-!
# The Gibbs law after averaging out some of the vertices

`State G E P a θ S ρ b g W c D γ`: the average of the Gibbs density over the coordinates outside `S` is
`c * exp (∑ v ∈ S, b v (x v) + ∑ T, g T x)` times the matrices of the edges inside `S`. The unary
terms `b v` are arbitrary. The functions `g T` with `|T| ≥ 2` satisfy mixed bounds with weights
`W T`, and the total weight of the scopes containing `i` and `j`, together with the edge `i j`, is at
most `ρ i j`. The numbers `D` and `γ > 0` bound the change of the unary terms and the constant `c`;
they are only used to pass to a limit.

* `State.density`: under a balanced law the normalised `exp (b v)` is close to one.
* `State.elim`: one vertex `u` of `S` is averaged out; `ρ i j` becomes `ρ i j + z * ρ i u * ρ u j`.

## Provenance

`Outerplanar/Wecc/TopologicalDichotomy.md`, §§3–5 and 7 (Codex), for one vertex at a time.
Argument and formalization by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k] {G : SimpleGraph V}
  {E : Finset (V × V)} {P : V × V → Fin k → Fin k → ℝ} {a : V → Fin k → ℝ}

/-- The matrix of the edge `v j`, read from `v`. -/
def mat (E : Finset (V × V)) (P : V × V → Fin k → Fin k → ℝ) (v j : V) : Fin k → Fin k → ℝ :=
  if (v, j) ∈ E then P (v, j) else fun i c => P (j, v) c i

theorem Adm.swap {M : Fin k → Fin k → ℝ} (h : Adm k M) : Adm k fun i j => M j i :=
  ⟨fun i j => h.nonneg j i, fun i j => h.le j i, h.col, h.row, h.col_dev, h.row_dev⟩

theorem mat_adm (hO : Orients G E) (hP : ∀ e ∈ E, Adm k (P e)) {v j : V} (h : G.Adj v j) :
    Adm k (mat E P v j) := by
  unfold mat
  split_ifs with h'
  · exact hP _ h'
  · exact (hP _ (((hO.adj v j).mp h).resolve_left h')).swap

/-- The edges inside `S`. -/
def edgesIn (E : Finset (V × V)) (S : Finset V) : Finset (V × V) :=
  E.filter fun e => e.1 ∈ S ∧ e.2 ∈ S

open Classical in
/-- The neighbours of `v` in `S`. -/
noncomputable def nbIn (G : SimpleGraph V) (S : Finset V) (v : V) : Finset V :=
  (S.erase v).filter fun j => G.Adj v j

theorem mem_nbIn {S : Finset V} {v j : V} : j ∈ nbIn G S v ↔ (j ≠ v ∧ j ∈ S) ∧ G.Adj v j := by
  simp [nbIn]

theorem edgesIn_split (hO : Orients G E) (P : V × V → Fin k → Fin k → ℝ) {S : Finset V} {v : V}
    (hv : v ∈ S) (x : V → Fin k) : edgeProd (edgesIn E S) P x
      = (∏ j ∈ nbIn G S v, mat E P v j (x v) (x j)) * edgeProd (edgesIn E (S.erase v)) P x := by
  unfold edgeProd
  rw [← prod_filter_mul_prod_filter_not (edgesIn E S) (fun e => e.1 = v ∨ e.2 = v)]
  congr 1
  · refine prod_nbij' (fun e => if e.1 = v then e.2 else e.1)
      (fun j => if (v, j) ∈ E then (v, j) else (j, v)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨p, q⟩ he
      simp only [edgesIn, mem_filter] at he
      obtain ⟨⟨he, hp, hq⟩, h⟩ := he
      have hne : p ≠ q := hO.ne he
      have hadj : G.Adj p q := (hO.adj p q).mpr (Or.inl he)
      by_cases h1 : p = v
      · subst h1
        simp only [ite_true]
        exact mem_nbIn.mpr ⟨⟨hne.symm, hq⟩, hadj⟩
      · obtain rfl := h.resolve_left h1
        simp only [h1, ite_false]
        exact mem_nbIn.mpr ⟨⟨hne, hp⟩, hadj.symm⟩
    · intro j hj
      obtain ⟨⟨h1, h2⟩, h3⟩ := mem_nbIn.mp hj
      split_ifs with h
      · simp [edgesIn, h, hv, h2]
      · simp [edgesIn, ((hO.adj v j).mp h3).resolve_left h, hv, h2]
    · rintro ⟨p, q⟩ he
      simp only [edgesIn, mem_filter] at he
      obtain ⟨⟨he, hp, hq⟩, h⟩ := he
      by_cases h1 : p = v
      · subst h1; simp [he]
      · obtain rfl := h.resolve_left h1
        simp [h1, hO.asymm _ _ he]
    · intro j hj
      obtain ⟨⟨h1, h2⟩, h3⟩ := mem_nbIn.mp hj
      by_cases h : (v, j) ∈ E
      · simp [h]
      · simp [h, h1]
    · rintro ⟨p, q⟩ he
      simp only [edgesIn, mem_filter] at he
      obtain ⟨⟨he, hp, hq⟩, h⟩ := he
      by_cases h1 : p = v
      · subst h1; simp [mat, he]
      · obtain rfl := h.resolve_left h1
        simp [mat, h1, hO.asymm _ _ he]
  · refine prod_congr ?_ fun _ _ => rfl
    ext e
    simp only [edgesIn, mem_filter, mem_erase, not_or]
    tauto

/-- The density on the remaining coordinates. -/
noncomputable def act (E : Finset (V × V)) (P : V × V → Fin k → Fin k → ℝ) (S : Finset V)
    (b : V → Fin k → ℝ) (g : Finset V → (V → Fin k) → ℝ) (x : V → Fin k) : ℝ :=
  Real.exp (∑ v ∈ S, b v (x v) + ∑ T, g T x) * edgeProd (edgesIn E S) P x

/-- The functions whose scope contains `v`. -/
def at_ (g : Finset V → (V → Fin k) → ℝ) (v : V) (x : V → Fin k) : ℝ := ∑ T with v ∈ T, g T x

/-- The factors not involving `v`. -/
noncomputable def off (E : Finset (V × V)) (P : V × V → Fin k → Fin k → ℝ) (S : Finset V)
    (b : V → Fin k → ℝ) (g : Finset V → (V → Fin k) → ℝ) (v : V) (x : V → Fin k) : ℝ :=
  Real.exp (∑ w ∈ S.erase v, b w (x w) + ∑ T with v ∉ T, g T x)
    * edgeProd (edgesIn E (S.erase v)) P x

theorem act_split (hO : Orients G E) {S : Finset V} {v : V} (hv : v ∈ S) (b : V → Fin k → ℝ)
    (g : Finset V → (V → Fin k) → ℝ) (x : V → Fin k) : act E P S b g x = Real.exp (b v (x v))
      * (Real.exp (at_ g v x) * ∏ j ∈ nbIn G S v, mat E P v j (x v) (x j)) * off E P S b g v x := by
  rw [act, edgesIn_split hO P hv, off, at_, ← add_sum_erase S _ hv,
    ← sum_filter_add_sum_filter_not univ (fun T : Finset V => v ∈ T) fun T => g T x]
  have : b v (x v) + ∑ w ∈ S.erase v, b w (x w)
      + (∑ T with v ∈ T, g T x + ∑ T with v ∉ T, g T x)
      = b v (x v) + ∑ T with v ∈ T, g T x
        + (∑ w ∈ S.erase v, b w (x w) + ∑ T with v ∉ T, g T x) := by ring
  rw [this, Real.exp_add, Real.exp_add]
  ring

theorem off_dep {S : Finset V} {v : V} (b : V → Fin k → ℝ) {g : Finset V → (V → Fin k) → ℝ}
    (hg : ∀ T, Dep T (g T)) : Dep (univ.erase v) (off E P S b g v) := by
  have h1 : Dep (univ.erase v) fun x : V → Fin k => ∑ w ∈ S.erase v, b w (x w) :=
    Dep.sum fun w hw => dep_coord (mem_erase.mpr ⟨(mem_erase.mp hw).1, mem_univ _⟩) (b w)
  have h2 : Dep (univ.erase v) fun x : V → Fin k => ∑ T with v ∉ T, g T x :=
    Dep.sum fun T hT => (hg T).mono fun w hw => mem_erase.mpr
      ⟨fun e => (mem_filter.mp hT).2 (e ▸ hw), mem_univ _⟩
  have h3 : Dep (univ.erase v) (edgeProd (edgesIn E (S.erase v)) P) := dep_edgeProd (fun e he => by
    obtain ⟨-, h1, h2⟩ := mem_filter.mp he
    exact ⟨mem_erase.mpr ⟨(mem_erase.mp h1).1, mem_univ _⟩,
      mem_erase.mpr ⟨(mem_erase.mp h2).1, mem_univ _⟩⟩) P
  exact ((h1.add h2).map Real.exp).mul h3

/-- The law after averaging out the vertices outside `S`. -/
structure State (G : SimpleGraph V) (E : Finset (V × V)) (P : V × V → Fin k → Fin k → ℝ)
    (a : V → Fin k → ℝ) (θ : ℝ) (S : Finset V) (ρ : V → V → ℝ) (b : V → Fin k → ℝ)
    (g : Finset V → (V → Fin k) → ℝ) (W : Finset V → ℝ) (c D γ : ℝ) : Prop where
  γ_pos : 0 < γ
  c_ge : γ ≤ c
  drift : ∀ v i, |b v i - a v i| ≤ D
  dep : ∀ T, Dep T (g T)
  W_nonneg : ∀ T, 0 ≤ W T
  zero : ∀ T, ¬ (T ⊆ S ∧ 2 ≤ T.card) → (∀ x, g T x = 0) ∧ W T = 0
  bd : ∀ T, Bd θ T (g T) (W T / 2)
  pair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → adjR G i j + wt₂ W i j ≤ ρ i j
  repr : ∀ x, condE S (gibbs E P a) x = c * act E P S b g x

/-- The initial state. -/
theorem State.init {θ : ℝ} (hθ : 0 ≤ θ) :
    State G E P a θ univ (adjR G) a (fun _ _ => 0) (fun _ => 0) 1 0 1 where
  γ_pos := one_pos
  c_ge := le_rfl
  drift _ _ := by simp
  dep T := dep_const T 0
  W_nonneg _ := le_rfl
  zero _ _ := ⟨fun _ => rfl, rfl⟩
  bd T := by rw [zero_div]; exact Bd.zero hθ le_rfl
  pair i _ j _ _ := by simp [wt₂]
  repr x := by
    rw [condE_univ, one_mul, act, gibbs, field]
    simp [edgesIn]

namespace State

variable {θ β : ℝ} {S : Finset V} {ρ : V → V → ℝ} {b : V → Fin k → ℝ}
  {g : Finset V → (V → Fin k) → ℝ} {W : Finset V → ℝ} {c D γ : ℝ} {q : ℕ}

theorem c_pos (H : State G E P a θ S ρ b g W c D γ) : 0 < c := H.γ_pos.trans_le H.c_ge

/-- The mean of the unary weight is bounded below. -/
theorem mean_ge (H : State G E P a θ S ρ b g W c D γ) (ha0 : ∀ v, ∑ i, a v i = 0) (u : V) :
    Real.exp (-D) ≤ 𝔼 i, Real.exp (b u i) := by
  have h1 : ∀ i, Real.exp (-D) * (a u i + 1) ≤ Real.exp (b u i) := fun i => by
    have h2 := neg_le_of_abs_le (H.drift u i)
    calc _ ≤ Real.exp (-D) * Real.exp (a u i) :=
          mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
      _ = Real.exp (-D + a u i) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  refine le_trans (le_of_eq ?_) (expect_le_expect fun i _ => h1 i)
  rw [← mul_expect, expect_add_distrib, expect_eq_zero_of_sum (ha0 u), Fintype.expect_const,
    zero_add, mul_one]

/-- The weight at one vertex. -/
theorem load (H : State G E P a θ S ρ b g W c D γ) {v : V} (hv : v ∈ S) :
    ∑ T, W T * memb v T ≤ ∑ w ∈ S.erase v, (ρ v w - adjR G v w) := by
  calc ∑ T, W T * memb v T ≤ ∑ T, ∑ w ∈ S.erase v, W T * (memb v T * memb w T) := by
        refine sum_le_sum fun T _ => ?_
        by_cases h : T ⊆ S ∧ 2 ≤ T.card
        swap
        · simp [(H.zero T h).2]
        by_cases hvT : v ∈ T
        swap
        · simp [memb, hvT]
        obtain ⟨w, hw, hwv⟩ := exists_mem_ne (by omega : 1 < T.card) v
        refine le_trans (le_of_eq ?_) (single_le_sum (f := fun w => W T * (memb v T * memb w T))
          (fun w _ => mul_nonneg (H.W_nonneg T) (mul_nonneg (memb_nonneg _ _) (memb_nonneg _ _)))
          (mem_erase.mpr ⟨hwv, h.1 hw⟩))
        simp [memb, hvT, hw]
    _ = ∑ w ∈ S.erase v, wt₂ W v w := sum_comm
    _ ≤ _ := sum_le_sum fun w hw => by
        obtain ⟨h1, h2⟩ := mem_erase.mp hw
        linarith [H.pair v hv w h2 h1.symm]

theorem abs_g_le (H : State G E P a θ S ρ b g W c D γ) (T : Finset V) (x : V → Fin k) :
    |g T x| ≤ W T / 2 := by
  by_cases h : T ⊆ S ∧ 2 ≤ T.card
  · exact (H.bd T).abs_le (card_pos.mp (by omega)) x
  · rw [(H.zero T h).1, (H.zero T h).2]; simp

theorem abs_at_le (H : State G E P a θ S ρ b g W c D γ) {v : V} (hv : v ∈ S)
    (hβ : ∑ w ∈ S.erase v, (ρ v w - adjR G v w) ≤ β) (x : V → Fin k) : |at_ g v x| ≤ β / 2 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∑ T with v ∈ T, |g T x| ≤ ∑ T, W T * memb v T / 2 := by
    rw [sum_filter]
    refine sum_le_sum fun T _ => ?_
    unfold memb
    split_ifs
    · rw [mul_one]; exact H.abs_g_le T x
    · simp
  rw [← sum_div] at h1
  linarith [H.load hv]

/-- The normalised unary density. -/
noncomputable def den (b : V → Fin k → ℝ) (v : V) (i : Fin k) : ℝ :=
  Real.exp (b v i) / 𝔼 j, Real.exp (b v j)

omit [Fintype V] [DecidableEq V] in
theorem mean_pos (b : V → Fin k → ℝ) (v : V) : 0 < 𝔼 j, Real.exp (b v j) :=
  expect_pos (fun _ _ => Real.exp_pos _) univ_nonempty

omit [Fintype V] [DecidableEq V] in
theorem den_avg (b : V → Fin k → ℝ) (v : V) : 𝔼 i, den b v i = 1 := by
  unfold den
  rw [← expect_div, div_self (mean_pos b v).ne']

/-- **Balance makes the unary densities close to one.** -/
theorem density (H : State G E P a θ S ρ b g W c D γ) (hO : Orients G E) (hP : ∀ e ∈ E, Adm k (P e))
    (hP0 : ∀ e ∈ E, ∀ i j, 0 < P e i j) (ha : Balanced E P a) {v : V} (hv : v ∈ S)
    (hq : (nbIn G S v).card ≤ q) (hqk : 48 * (q : ℝ) ≤ k)
    (hβ : ∑ w ∈ S.erase v, (ρ v w - adjR G v w) ≤ β) (hβ1 : β ≤ 1 / 4) (i : Fin k) :
    |Real.log (den b v i)| ≤ β + 16 * q / k := by
  have hA := mean_pos b v
  have hoff : ∀ x, 0 < off E P S b g v x := fun x =>
    mul_pos (Real.exp_pos _) (prod_pos fun e he => hP0 e (mem_filter.mp he).1 _ _)
  have key : ∀ x, den b v (x v) * (Real.exp (at_ g v x) * ∏ j ∈ nbIn G S v, mat E P v j (x v) (x j))
      * (c * (𝔼 j, Real.exp (b v j)) * off E P S b g v x) = condE S (gibbs E P a) x := by
    intro x
    rw [H.repr, act_split hO hv, den]
    field_simp
  have hmarg : ∀ w ∈ S, ∀ φ : Fin k → ℝ,
      𝔼 x, den b v (x v) * (Real.exp (at_ g v x) * ∏ j ∈ nbIn G S v, mat E P v j (x v) (x j))
        * (c * (𝔼 j, Real.exp (b v j)) * off E P S b g v x) * φ (x w) = Zf E P a * 𝔼 i, φ i := by
    intro w hw φ
    simp only [key]
    rw [← ha.unif w φ]
    simp only [mul_comm _ (φ _)]
    exact ((dep_coord hw φ).expect_mul _).symm
  have := density_bounds (s := den b v) (h := at_ g v) (M := mat E P v) (N := nbIn G S v) (v := v)
    (r := fun x => c * (𝔼 j, Real.exp (b v j)) * off E P S b g v x) (b := β / 2) (q := q)
    (Z := Zf E P a) (fun x => mul_pos (mul_pos H.c_pos hA) (hoff x))
    ((dep_const _ _).mul (off_dep b H.dep)) (fun i => div_pos (Real.exp_pos _) hA) (den_avg b v)
    (H.abs_at_le hv hβ) (fun j hj => mat_adm hO hP (mem_nbIn.mp hj).2)
    (fun h => (mem_nbIn.mp h).1.1 rfl) hq ha.pos (by linarith) hqk (hmarg v hv)
    (fun j hj => hmarg j (mem_nbIn.mp hj).1.2) i
  linarith

end State

/-! ### The factors at the vertex averaged out -/

theorem mat_bd {M : Fin k → Fin k → ℝ} (hM : Adm k M) {u j : V} (huj : u ≠ j) (hk : 4 ≤ k) :
    Bd (3 / k : ℝ) {u, j} (fun x : V → Fin k => M (x u) (x j) - 1) 1 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  intro B hB x
  rcases B.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · rw [card_empty, pow_zero, mul_one]
    refine (condE_mono (fun y => ?_) x).trans (le_of_eq (condE_const _ 1 x))
    have h1 := hM.nonneg (y u) (y j)
    have h2 := hM.le (y u) (y j)
    have h3 : (4 : ℝ) / k ≤ 1 := by rw [div_le_one hk0]; exact_mod_cast hk
    rw [abs_le]; constructor <;> linarith
  · have h1 : B.card = 1 := by
      have h2 := card_lt_card hB
      rw [card_pair huj] at h2
      have := card_pos.mpr ⟨p, hp⟩
      omega
    rw [h1, pow_one, one_mul]
    refine condE_dev (e := (u, j)) huj (fun h => ?_) hM x
    rcases mem_insert.mp (hB.1 hp) with rfl | h2
    · exact mem_compl.mp h.1 hp
    · rw [mem_singleton.mp h2] at hp
      exact mem_compl.mp h.2 hp

/-- The factors at `u`: the edges, and the exponentials of the functions containing `u`. -/
noncomputable def fφ (E : Finset (V × V)) (P : V × V → Fin k → Fin k → ℝ)
    (g : Finset V → (V → Fin k) → ℝ) (u : V) (N : Finset V) : V ⊕ Finset V → (V → Fin k) → ℝ
  | .inl j, x => if j ∈ N then mat E P u j (x u) (x j) - 1 else 0
  | .inr T, x => if u ∈ T then Real.exp (g T x) - 1 else 0

/-- Their scopes. -/
def fsc (S : Finset V) (u : V) (N : Finset V) : V ⊕ Finset V → Finset V
  | .inl j => if j ∈ N then {u, j} else {u}
  | .inr T => if u ∈ T ∧ T ⊆ S then T else {u}

/-- Their weights; an edge has weight `l`. -/
noncomputable def fw (W : Finset V → ℝ) (u : V) (N : Finset V) (l : ℝ) : V ⊕ Finset V → ℝ
  | .inl j => if j ∈ N then l else 0
  | .inr T => if u ∈ T then W T else 0

theorem prod_fφ (g : Finset V → (V → Fin k) → ℝ) (u : V) (N : Finset V) (x : V → Fin k) :
    ∏ f, (1 + fφ E P g u N f x)
      = Real.exp (at_ g u x) * ∏ j ∈ N, mat E P u j (x u) (x j) := by
  rw [Fintype.prod_sum_type, mul_comm]
  congr 1
  · rw [at_, Real.exp_sum, prod_filter]
    refine prod_congr rfl fun T _ => ?_
    simp only [fφ]
    split_ifs <;> ring
  · have hN : N = univ.filter fun j => j ∈ N := by ext j; simp
    conv_rhs => rw [hN, prod_filter]
    refine prod_congr rfl fun j _ => ?_
    simp only [fφ]
    split_ifs <;> ring

/-- The numerical parameters: `θ = 3 / k`, `Λ = 32 q`, `z = 2064 θ Λ ^ q`. -/
structure Num (k q : ℕ) (z : ℝ) : Prop where
  four : 4 ≤ k
  q_pos : 1 ≤ q
  z_eq : z = 2064 * (3 / k * (32 * q) ^ q)
  z_le : z ≤ 1

theorem Num.par {q : ℕ} {z : ℝ} (hn : Num k q z) {N : Finset V} (hN : N.card ≤ q) :
    Par (3 / k : ℝ) (32 * q) N where
  pos := by
    have : (0 : ℝ) < k := by exact_mod_cast (by have := hn.four; omega : 0 < k)
    positivity
  one_le := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hn.q_pos
    linarith
  small := by
    have h1 : (1 : ℝ) ≤ 32 * q := by
      have : (1 : ℝ) ≤ q := by exact_mod_cast hn.q_pos
      linarith
    have h2 : (3 / k : ℝ) * (32 * q) ^ N.card ≤ 3 / k * (32 * q) ^ q :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hN) (by positivity)
    have h3 := hn.z_eq ▸ hn.z_le
    linarith

/-- Splitting a sum over the scopes into singletons and larger scopes. -/
theorem sum_scopes {S : Finset V} (D : Finset V → ℝ) (h0 : D ∅ = 0) (hS : ∀ T, ¬ T ⊆ S → D T = 0) :
    ∑ T, D T = ∑ w ∈ S, D {w} + ∑ T, if T ⊆ S ∧ 2 ≤ T.card then D T else 0 := by
  have h1 : ∑ w ∈ S, D {w} = ∑ T, if T ⊆ S ∧ 2 ≤ T.card then 0 else D T := by
    have h2 : ∑ w ∈ S, D {w} = ∑ T ∈ S.image fun w => ({w} : Finset V), D T :=
      (sum_image fun a _ b _ h => singleton_injective h).symm
    rw [h2]
    have h3 : ∑ T ∈ S.image fun w => ({w} : Finset V), D T
        = ∑ T ∈ S.image fun w => ({w} : Finset V), if T ⊆ S ∧ 2 ≤ T.card then 0 else D T := by
      refine sum_congr rfl fun T hT => ?_
      obtain ⟨w, -, rfl⟩ := mem_image.mp hT
      simp
    rw [h3]
    refine sum_subset (subset_univ _) fun T _ hT => ?_
    split_ifs with h
    · rfl
    · by_cases hTS : T ⊆ S
      · have hc : T.card < 2 := by
          by_contra hc; exact h ⟨hTS, by omega⟩
        rcases Nat.lt_or_ge T.card 1 with h4 | h4
        · rw [card_eq_zero.mp (by omega : T.card = 0), h0]
        · obtain ⟨w, rfl⟩ := card_eq_one.mp (by omega : T.card = 1)
          exact absurd (mem_image.mpr ⟨w, singleton_subset_iff.mp hTS, rfl⟩) hT
      · exact hS T hTS
  rw [h1, ← sum_add_distrib]
  exact sum_congr rfl fun T _ => by split_ifs <;> simp

namespace State

variable {β z : ℝ} {S : Finset V} {ρ : V → V → ℝ} {b : V → Fin k → ℝ}
  {g : Finset V → (V → Fin k) → ℝ} {W : Finset V → ℝ} {c D γ : ℝ} {q : ℕ}

theorem W_le (H : State G E P a (3 / k) S ρ b g W c D γ) {u : V}
    (hload : ∑ T, W T * memb u T ≤ 1 / 32) {T : Finset V} (hT : u ∈ T) : W T ≤ 1 / 32 := by
  refine le_trans ?_ ((single_le_sum (f := fun T => W T * memb u T)
    (fun T _ => mul_nonneg (H.W_nonneg T) (memb_nonneg _ _)) (mem_univ T)).trans hload)
  simp [memb, hT]

theorem site (H : State G E P a (3 / k) S ρ b g W c D γ) (hn : Num k q z) (hO : Orients G E)
    (hP : ∀ e ∈ E, Adm k (P e)) {u : V} (hq : (nbIn G S u).card ≤ q)
    (hload : ∑ T, W T * memb u T ≤ 1 / 32) (hs : ∀ i, den b u i ≤ 2) :
    Site (3 / k : ℝ) (32 * q) (nbIn G S u) (S.erase u) u (fφ E P g u (nbIn G S u))
      (fsc S u (nbIn G S u)) (fw W u (nbIn G S u) 1) (fw W u (nbIn G S u) (32 * q)⁻¹)
      ((nbIn G S u).image Sum.inl) (Sum.elim id fun _ => u) (den b u) := by
  have hpar := hn.par hq
  have hΛ := hpar.Λ_pos
  have hnu : ∀ j ∈ nbIn G S u, j ≠ u := fun j hj => (mem_nbIn.mp hj).1.1
  have hL : ∀ j, fφ E P g u (nbIn G S u) (.inl j)
      = fun x => if j ∈ nbIn G S u then mat E P u j (x u) (x j) - 1 else 0 := fun j => rfl
  have hR : ∀ T, fφ E P g u (nbIn G S u) (.inr T)
      = fun x => if u ∈ T then Real.exp (g T x) - 1 else 0 := fun T => rfl
  refine ⟨hpar, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hs, den_avg b u⟩
  · rintro (j | T) <;> simp only [fsc] <;> split_ifs with h <;> simp [h]
  · rintro (j | T) <;> simp only [fsc] <;> split_ifs with h
    · intro w hw
      simp only [mem_erase, mem_insert, mem_singleton] at hw
      obtain rfl := hw.2.resolve_left hw.1
      exact mem_erase.mpr ⟨hw.1, (mem_nbIn.mp h).1.2⟩
    · simp
    · exact erase_subset_erase _ h.2
    · simp
  · rintro (j | T)
    · by_cases h : j ∈ nbIn G S u
      · intro e
        have : j ∈ ({u, j} : Finset V) := by simp
        simp only [fsc, h, ite_true] at e
        rw [e] at this
        exact absurd (mem_singleton.mp this) (hnu j h)
      · intro _ x; simp only [fφ, h, ite_false]
    · intro e x
      by_cases h : u ∈ T
      · have h2 : ¬ (T ⊆ S ∧ 2 ≤ T.card) := by
          rintro ⟨h2, h3⟩
          simp only [fsc, h, h2, and_self, ite_true] at e
          rw [e, card_singleton] at h3; omega
        simp only [fφ, h, ite_true, (H.zero T h2).1, Real.exp_zero, sub_self]
      · simp only [fφ, h, ite_false]
  · rintro (j | T)
    · rw [hL]
      by_cases h : j ∈ nbIn G S u
      · simp only [fsc, h, ite_true]
        intro x y hxy
        simp only [hxy u (by simp), hxy j (by simp)]
      · simp only [fsc, h, ite_false]
        exact dep_const _ _
    · rw [hR]
      by_cases h : u ∈ T
      · by_cases h2 : T ⊆ S
        · simp only [fsc, h, h2, and_self, ite_true]
          exact (H.dep T).map fun r => Real.exp r - 1
        · simp only [fsc, h, h2, and_false, ite_false, ite_true, (H.zero T fun h' => h2 h'.1).1]
          exact dep_const _ _
      · simp only [fsc, h, false_and, ite_false]
        exact dep_const _ _
  · rintro (j | T)
    · rw [hL]
      by_cases h : j ∈ nbIn G S u
      · simp only [fsc, fw, h, ite_true]
        exact mat_bd (mat_adm hO hP (mem_nbIn.mp h).2) (hnu j h).symm hn.four
      · simp only [fsc, fw, h, ite_false]
        exact Bd.zero hpar.pos.le le_rfl
    · rw [hR]
      by_cases h : u ∈ T
      · by_cases h2 : T ⊆ S
        · simp only [fsc, fw, h, h2, and_self, ite_true]
          have h1 := (H.bd T).const_mul 2
          have h2 : |(2 : ℝ)| * (W T / 2) = W T := by rw [abs_of_pos two_pos]; ring
          rw [h2] at h1
          refine h1.of_abs_le fun x => ?_
          have h3 := H.abs_g_le T x
          have h4 := H.W_le hload h
          rw [abs_mul, abs_of_pos (two_pos (α := ℝ))]
          exact Real.abs_exp_sub_one_le (by linarith)
        · have h3 := H.zero T fun h' => h2 h'.1
          simp only [fsc, fw, h, h2, and_false, ite_false, ite_true, h3.1, h3.2, Real.exp_zero,
            sub_self]
          exact Bd.zero hpar.pos.le le_rfl
      · simp only [fsc, fw, h, false_and, ite_false]
        exact Bd.zero hpar.pos.le le_rfl
  · rintro (j | T) <;> simp only [fw] <;> split_ifs
    · exact zero_le_one
    · exact le_rfl
    · exact H.W_nonneg T
    · exact le_rfl
  · rintro (j | T) <;> simp only [fw] <;> split_ifs
    · positivity
    · exact le_rfl
    · exact H.W_nonneg T
    · exact le_rfl
  · rintro (j | T)
    · by_cases h : j ∈ nbIn G S u
      · simp only [fw, h, ite_true, mem_image, Sum.inl.injEq, exists_eq_right]
        rw [inv_mul_cancel₀ hΛ.ne']
      · simp [fw, h]
    · simp [fw]
  · rintro f hf f' hf' e
    obtain ⟨j, -, rfl⟩ := mem_image.mp hf
    obtain ⟨j', -, rfl⟩ := mem_image.mp hf'
    exact congrArg _ e
  · rintro f hf
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hf
    exact ⟨by simp [fsc, hj], hj, hnu j hj⟩
  · rw [Fintype.sum_sum_type]
    have h1 : ∑ T, fw W u (nbIn G S u) (32 * q)⁻¹ (.inr T) ≤ 1 / 32 := by
      refine le_trans (le_of_eq (sum_congr rfl fun T _ => ?_)) hload
      simp [fw, memb]
    have h2 : ∑ j, fw W u (nbIn G S u) (32 * q)⁻¹ (.inl j) = (nbIn G S u).card * (32 * q : ℝ)⁻¹ := by
      simp [fw]
    have h3 : ((nbIn G S u).card : ℝ) * (32 * q : ℝ)⁻¹ ≤ 1 / 32 := by
      have h4 : ((nbIn G S u).card : ℝ) ≤ q := by exact_mod_cast hq
      rw [← div_eq_mul_inv, div_le_iff₀ hΛ]
      linarith
    rw [h2]; linarith
  · exact fun i => (div_pos (Real.exp_pos _) (mean_pos b u)).le

/-- The single weights of the factors. -/
theorem sum_fw_le (H : State G E P a (3 / k) S ρ b g W c D γ) (hn : Num k q z) {u i : V} (hu : u ∈ S)
    (hi : i ∈ S) (hiu : i ≠ u) :
    ∑ f, fw W u (nbIn G S u) (32 * q)⁻¹ f * memb i (fsc S u (nbIn G S u) f) ≤ ρ u i := by
  refine le_trans ?_ (H.pair u hu i hi hiu.symm)
  have hl : (32 * q : ℝ)⁻¹ ≤ 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hn.q_pos
    exact inv_le_one_of_one_le₀ (by linarith)
  have hl0 : (0 : ℝ) ≤ (32 * q : ℝ)⁻¹ := by positivity
  rw [Fintype.sum_sum_type]
  refine add_le_add ?_ (sum_le_sum fun T _ => ?_)
  · have : ∀ j, fw W u (nbIn G S u) (32 * q)⁻¹ (.inl j) * memb i (fsc S u (nbIn G S u) (.inl j))
        = if i = j then (if i ∈ nbIn G S u then (32 * q : ℝ)⁻¹ else 0) else 0 := by
      intro j
      by_cases h : j ∈ nbIn G S u
      · by_cases hij : i = j
        · subst hij; simp [fw, fsc, memb, h]
        · simp [fw, fsc, memb, h, hij, hiu]
      · by_cases hij : i = j
        · subst hij; simp [fw, h]
        · simp [fw, h, hij]
    simp only [this, sum_ite_eq, mem_univ, ite_true]
    split_ifs with h
    · rw [adjR, ite_eq_left (mem_nbIn.mp h).2]; exact hl
    · exact adjR_nonneg _ _
  · by_cases h : u ∈ T
    · by_cases h2 : T ⊆ S
      · simp [fw, fsc, memb, h, h2]
      · simp [fw, h, (H.zero T fun h' => h2 h'.1).2]
    · simp [fw, h, memb]

/-- The pair weights of the factors. -/
theorem sum_fw₂_le (H : State G E P a (3 / k) S ρ b g W c D γ) {u i j : V} (l : ℝ) (hij : i ≠ j)
    (hiu : i ≠ u) (hju : j ≠ u) :
    ∑ f, fw W u (nbIn G S u) l f * (memb i (fsc S u (nbIn G S u) f)
      * memb j (fsc S u (nbIn G S u) f)) ≤ ∑ T with u ∈ T, W T * (memb i T * memb j T) := by
  rw [Fintype.sum_sum_type, sum_filter]
  have h1 : ∀ p, fw W u (nbIn G S u) l (.inl p) * (memb i (fsc S u (nbIn G S u) (.inl p))
      * memb j (fsc S u (nbIn G S u) (.inl p))) = 0 := by
    intro p
    by_cases h : p ∈ nbIn G S u
    · by_cases h1 : i = p
      · have h2 : j ≠ p := fun e => hij (h1.trans e.symm)
        simp [fsc, memb, h, h2, hju]
      · simp [fsc, memb, h, h1, hiu]
    · simp [fw, h]
  simp only [h1, sum_const_zero, zero_add]
  refine sum_le_sum fun T _ => ?_
  by_cases h : u ∈ T
  · by_cases h2 : T ⊆ S
    · simp [fw, fsc, h, h2]
    · simp [fw, h, (H.zero T fun h' => h2 h'.1).2]
  · simp [fw, h]

/-- **One elimination step.** -/
theorem elim (H : State G E P a (3 / k) S ρ b g W c D γ) (hn : Num k q z) (hO : Orients G E)
    (hP : ∀ e ∈ E, Adm k (P e)) (ha0 : ∀ v, ∑ i, a v i = 0)
    (hρ : ∀ i j, ρ i j = ρ j i) {u : V} (hu : u ∈ S)
    (hq : (nbIn G S u).card ≤ q) (hload : ∑ T, W T * memb u T ≤ 1 / 32)
    (hs : ∀ i, den b u i ≤ 2) : ∃ b' g' W' c',
      State G E P a (3 / k) (S.erase u) (fun i j => ρ i j + z * ρ i u * ρ u j) b' g' W' c'
        (D + 2) (γ * Real.exp (-D)) := by
  have hpar := hn.par hq
  obtain ⟨Δ, Ω, hE, hval, hΔ2, hwt⟩ := (H.site hn hO hP hq hload hs).elim
  set ζ : ℝ := 3 / k * (32 * q) ^ q with hζ
  have hζ0 : 0 ≤ ζ := by positivity
  have hcst : ∀ T, cst (3 / k : ℝ) (32 * q) (nbIn G S u) T ≤ ζ := fun T =>
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hpar.one_le
      ((card_le_card inter_subset_right).trans hq)) hpar.pos.le
  have hA := mean_pos b u
  refine ⟨fun w i => b w i + Δ {w} (fun _ => i),
    fun T x => if T ⊆ S.erase u ∧ 2 ≤ T.card then g T x + Δ T x else 0,
    fun T => if T ⊆ S.erase u ∧ 2 ≤ T.card then W T + 2 * (Ω T * ζ) else 0,
    c * 𝔼 i, Real.exp (b u i), mul_pos H.γ_pos (Real.exp_pos _), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mul_le_mul H.c_ge (H.mean_ge ha0 u) (Real.exp_pos _).le H.c_pos.le
  · intro w i
    have h1 := H.drift w i
    have h2 := hΔ2 {w} fun _ => i
    calc |b w i + Δ {w} (fun _ => i) - a w i|
        = |(b w i - a w i) + Δ {w} fun _ => i| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h2)
  · intro T
    by_cases h : T ⊆ S.erase u ∧ 2 ≤ T.card
    · simp only [h, and_self, ite_true]; exact (H.dep T).add (hE.dep T)
    · simp only [h, ite_false]; exact dep_const _ _
  · intro T
    split_ifs
    · have := H.W_nonneg T
      have := hE.nonneg T
      positivity
    · exact le_rfl
  · intro T h
    simp [h]
  · intro T
    by_cases h : T ⊆ S.erase u ∧ 2 ≤ T.card
    · simp only [h, and_self, ite_true]
      refine ((H.bd T).add (hE.bd T)).mono hpar.pos.le ?_
      have := mul_le_mul_of_nonneg_left (hcst T) (hE.nonneg T)
      linarith
    · simp only [h, ite_false, zero_div]
      exact Bd.zero hpar.pos.le le_rfl
  · intro i hi j hj hij
    obtain ⟨hiu, hiS⟩ := mem_erase.mp hi
    obtain ⟨hju, hjS⟩ := mem_erase.mp hj
    have h0 : ∀ T, 0 ≤ memb i T * memb j T := fun T => mul_nonneg (memb_nonneg _ _) (memb_nonneg _ _)
    have h1 : wt₂ (fun T => if T ⊆ S.erase u ∧ 2 ≤ T.card then W T + 2 * (Ω T * ζ) else 0) i j
        ≤ ∑ T with u ∉ T, W T * (memb i T * memb j T) + 2 * ζ * wt₂ Ω i j := by
      rw [wt₂, sum_filter, wt₂, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun T _ => ?_
      have hΩ := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hζ0) (hE.nonneg T)) (h0 T)
      have hW := mul_nonneg (H.W_nonneg T) (h0 T)
      by_cases h : T ⊆ S.erase u ∧ 2 ≤ T.card
      · have huT : u ∉ T := fun h' => (mem_erase.mp (h.1 h')).1 rfl
        simp only [h, huT, and_self, ite_true, not_false_eq_true]
        linarith
      · simp only [h, ite_false, zero_mul]
        split_ifs <;> linarith
    have h2 : ∑ T with u ∈ T, W T * (memb i T * memb j T)
        + ∑ T with u ∉ T, W T * (memb i T * memb j T) = wt₂ W i j :=
      sum_filter_add_sum_filter_not univ _ _
    set L := ∑ T with u ∈ T, W T * (memb i T * memb j T)
    have hL : 0 ≤ L := sum_nonneg fun T _ => mul_nonneg (H.W_nonneg T) (h0 T)
    have h3 := H.sum_fw₂_le (32 * q)⁻¹ hij hiu hju
    have h4 := H.sum_fw_le hn hu hiS hiu
    have h5 := H.sum_fw_le hn hu hjS hju
    have hv : ∀ f, 0 ≤ fw W u (nbIn G S u) (32 * q)⁻¹ f := by
      rintro (p | T) <;> simp only [fw] <;> split_ifs
      · positivity
      · exact le_rfl
      · exact H.W_nonneg T
      · exact le_rfl
    have h6 := mul_le_mul h4 h5 (sum_nonneg fun f _ => mul_nonneg (hv f) (memb_nonneg _ _))
      ((sum_nonneg fun f _ => mul_nonneg (hv f) (memb_nonneg _ _)).trans h4)
    have h7 : wt₂ Ω i j ≤ 1032 * (L + ρ i u * ρ u j) := by
      rw [hρ i u]
      exact (hwt i j).trans (by linarith)
    have h8 := mul_le_mul_of_nonneg_left h7 (mul_nonneg zero_le_two hζ0)
    have hz : z = 2064 * ζ := hn.z_eq
    have h9 : z * L ≤ L := mul_le_of_le_one_left hL hn.z_le
    have h10 := H.pair i hiS j hjS hij
    have e : 2 * ζ * (1032 * (L + ρ i u * ρ u j)) = z * L + z * ρ i u * ρ u j := by rw [hz]; ring
    linarith
  · intro x
    have hS : S.erase u = (univ.erase u) ∩ S := by ext w; simp [mem_erase]
    have h1 : condE (S.erase u) (gibbs E P a) x
        = 𝔼 i, condE S (gibbs E P a) (Function.update x u i) := by
      rw [hS, ← condE_condE, condE_erase]
    have h2 : ∀ i, condE S (gibbs E P a) (Function.update x u i)
        = c * (𝔼 i, Real.exp (b u i)) * off E P S b g u x
          * (den b u i * ∏ f, (1 + fφ E P g u (nbIn G S u) f (Function.update x u i))) := by
      intro i
      have hoff : off E P S b g u (Function.update x u i) = off E P S b g u x :=
        off_dep b H.dep _ _ fun w hw => Function.update_of_ne (ne_of_mem_erase hw) _ _
      rw [H.repr, act_split hO hu, prod_fφ, hoff, Function.update_self, den]
      field_simp
    simp only [h1, h2]
    rw [← mul_expect, hval, mul_assoc]
    congr 1
    have hΔ := sum_scopes (S := S.erase u) (fun T => Δ T x) (hE.empty x) fun T hT => hE.supp T hT x
    have hg : ∑ T with u ∉ T, g T x
        = ∑ T, if T ⊆ S.erase u ∧ 2 ≤ T.card then g T x else 0 := by
      rw [sum_filter]
      refine sum_congr rfl fun T _ => ?_
      by_cases h : T ⊆ S ∧ 2 ≤ T.card
      · by_cases huT : u ∈ T
        · have : ¬ T ⊆ S.erase u := fun h' => (mem_erase.mp (h' huT)).1 rfl
          simp [huT, this]
        · have : T ⊆ S.erase u := fun w hw => mem_erase.mpr ⟨fun e => huT (e ▸ hw), h.1 hw⟩
          simp [huT, this, h.2]
      · simp [(H.zero T h).1]
    have hsum : ∑ w ∈ S.erase u, (b w (x w) + Δ {w} fun _ => x w)
        + ∑ T, (if T ⊆ S.erase u ∧ 2 ≤ T.card then g T x + Δ T x else 0)
        = ∑ w ∈ S.erase u, b w (x w) + ∑ T with u ∉ T, g T x + ∑ T, Δ T x := by
      have e1 : ∀ w, Δ {w} (fun _ => x w) = Δ {w} x := fun w =>
        hE.dep {w} _ _ fun w' hw' => by rw [mem_singleton.mp hw']
      have e2 : ∀ T : Finset V, (if T ⊆ S.erase u ∧ 2 ≤ T.card then g T x + Δ T x else 0)
          = (if T ⊆ S.erase u ∧ 2 ≤ T.card then g T x else 0)
            + if T ⊆ S.erase u ∧ 2 ≤ T.card then Δ T x else 0 := fun T => by
        split_ifs <;> simp
      simp only [e1, e2, sum_add_distrib]
      rw [hΔ, hg]; ring
    rw [act, hsum, off, Real.exp_add (_ + _)]
    ring

end State

end Outerplanar.Wecc.Dichotomy
