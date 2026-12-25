/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Top.Influence

/-!
# The unary parts, and the influence at an edge

`Fam.closing` bounds the sum over the family of the changes of the unary parts at every vertex `u`, at the time
when `u` would be averaged out. Let `𝓔` be the largest of these sums, over all vertices and times, with `u`
postponed. If all other vertices are averaged out, the function that remains depends on the label at `u` only
and is constant, by balance. Each earlier step changes the unary part at `u` by a multiple of the pair recursion
between `u` and the vertex of that step (`Fam.step`), and these numbers have a bounded sum (`post_row`). The
density needed in that step is controlled by `𝓔` itself. This gives `𝓔 ≤ c * (1 + 𝓔)` with a small constant `c`.

`Fam.influence` is the resulting estimate at an edge `x y`.

## Provenance

Part of the proof in `Outerplanar/Wecc/LinearThreshold.md`. By Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k] {G : SimpleGraph V} {t q : ℕ}
  {E : Finset (V × V)} {P : V × V → Fin k → Fin k → ℝ} {a : V → Fin k → ℝ} {m L : List V} {u w x y : V}

/-! ### Lists -/

/-- The steps of a plan. -/
theorem Plan.nice (h : Plan G k (zz k) t q y L) (hm : m <:+ L) (w : V) (m' : List V)
    (hw : w :: m' <:+ m) : Nice G k (zz k) t q y m' w := h.head (hw.trans hm)

/-- The steps of a plan with one vertex left out. -/
theorem Plan.nice_erase (h : Plan G k (zz k) t q y L) (u : V) :
    ∀ {m : List V}, m <:+ L → u ∈ m → ∀ (w : V) (m' : List V), w :: m' <:+ m.erase u →
      Nice G k (zz k) t q y m' w
  | [], _, hu => absurd hu List.not_mem_nil
  | c :: m, hm, hu => by
    intro w m' hw
    have hm' : m <:+ L := (List.suffix_cons c m).trans hm
    by_cases hc : c = u
    · subst hc
      rw [List.erase_cons_head] at hw
      exact h.nice hm' w m' hw
    · have hum : u ∈ m := (List.mem_cons.mp hu).resolve_left fun e => hc e.symm
      rw [List.erase_cons_tail (by simpa using hc)] at hw
      rcases List.suffix_cons_iff.mp hw with e | hw
      · obtain ⟨rfl, rfl⟩ := List.cons.inj e
        exact h.step w m u hm hum
      · exact h.nice_erase u hm' hum w m' hw

/-- The outgoing weight of a postponed vertex decreases by half of the weight at every step. -/
theorem post_row (hq : 4 * zz k * q ≤ 1) (huw : u ≠ w) (hw : w ∉ m)
    (hrow : ∑ l ∈ rest (w :: m), R G (zz k) univ m w l ≤ 2 * q) :
    ∑ l ∈ rest (u :: w :: m), R G (zz k) univ (w :: m) u l
      ≤ ∑ l ∈ rest (u :: m), R G (zz k) univ m u l - R G (zz k) univ m w u / 2 := by
  have hz := zz_nonneg k
  have hR := fun i j => Rz_nonneg (G := G) (k := k) m i j
  have h1 : rest (u :: m) = insert w (rest (u :: w :: m)) := by
    ext v; simp only [mem_rest, mem_insert, List.mem_cons, not_or]
    by_cases h : v = w
    · subst h; simp [hw, huw.symm]
    · simp [h]
  have h2 : w ∉ rest (u :: w :: m) := fun h => mem_rest.mp h (by simp)
  rw [h1, sum_insert h2]
  have h3 : ∑ l ∈ rest (u :: w :: m), R G (zz k) univ m w l ≤ 2 * q := by
    refine (sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun _ _ _ => hR _ _).trans hrow
    rw [mem_rest] at hv ⊢
    exact fun h => hv (List.mem_cons_of_mem _ h)
  simp only [R, mem_univ, ite_true, sum_add_distrib, ← mul_sum]
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hz (hR u w))
  have h5 := mul_le_mul_of_nonneg_right hq (hR u w)
  rw [R_comm univ m w u]
  linarith

/-! ### The last vertex -/

/-- If one vertex remains, balance makes the function constant. -/
theorem una_last (hO : Orients G E) (ha : Balanced E P a) {F : (V → Fin k) → ℝ} {D γ : ℝ}
    (H : State G E P a m F D γ) (hm : rest m = {u}) (c : Fin k) : una F u c = 0 := by
  have he : edgesIn E ({u} : Finset V) = ∅ := by
    refine eq_empty_of_forall_notMem fun e he => ?_
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp he
    exact hO.ne h1 ((mem_singleton.mp h2).trans (mem_singleton.mp h3).symm)
  have h1 : ∀ x, Real.exp (F x) = 𝔼 y, gibbs E P a (Function.update y u (x u)) := fun x => by
    have := H.repr x
    rw [hm, he] at this
    simp only [edgeProd, prod_empty, mul_one] at this
    rw [← this]
    refine expect_congr rfl fun y _ => congrArg _ (funext fun v => ?_)
    by_cases h : v = u
    · subst h; simp
    · simp [h]
  have h2 : ∀ c, 𝔼 y, gibbs E P a (Function.update y u c) = Zf E P a := by
    intro c
    have h3 := ha.unif u (Pi.single c 1)
    rw [expect_update u] at h3
    simp only [Function.update_self] at h3
    have h4 : ∀ x, 𝔼 l, gibbs E P a (Function.update x u l) * (Pi.single c 1 : Fin k → ℝ) l
        = gibbs E P a (Function.update x u c) * 𝔼 l, (Pi.single c 1 : Fin k → ℝ) l := fun x => by
      rw [mul_expect]
      refine expect_congr rfl fun l _ => ?_
      by_cases hl : l = c
      · subst hl; rfl
      · rw [Pi.single_eq_of_ne hl, mul_zero, mul_zero]
    simp only [h4] at h3
    rw [← expect_mul] at h3
    have h5 : (𝔼 l, (Pi.single c 1 : Fin k → ℝ) l) ≠ 0 := by
      rw [Fintype.expect_eq_sum_div_card, sum_pi_single']
      simp [NeZero.ne k]
    exact mul_right_cancel₀ h5 h3
  have h3 : ∀ x, F x = Real.log (Zf E P a) := fun x => by
    rw [← h2 (x u), ← h1, Real.log_exp]
  simp only [una, h3, sub_self]

/-! ### The unary parts -/

variable {J : Type} [Fintype J] {P₀ P₁ : J → V × V → Fin k → Fin k → ℝ} {a₀ a₁ : J → V → Fin k → ℝ}

namespace Fam

variable (hF : Fam E P₀ P₁ a₀ a₁) (hO : Orients G E) (hN : Num k t q)
include hF hO hN

theorem vS_congr {m' : List V} (hm : ∀ w l, w :: l <:+ m → Nice G k (zz k) t q y l w)
    (hm' : ∀ w l, w :: l <:+ m' → Nice G k (zz k) t q y l w) (h : rest m = rest m') (v : V) :
    vS G E P₀ P₁ a₀ a₁ m v = vS G E P₀ P₁ a₀ a₁ m' v := by
  refine sum_congr rfl fun j _ => ?_
  have e0 := Fs_congr (hF.pos₀ j) (hF.bg₀ hO hN j hm).state (hF.bg₀ hO hN j hm').state h
  have e1 := Fs_congr (hF.pos₁ j) (hF.bg₁ hO hN j hm).state (hF.bg₁ hO hN j hm').state h
  have : Df G E P₀ P₁ a₀ a₁ j m = Df G E P₀ P₁ a₀ a₁ j m' := by
    funext x; rw [Df, Df, e0, e1]
  unfold vs; rw [this]

/-- **The unary parts are controlled.** -/
theorem closing (hp : Plan G k (zz k) t q y L) :
    ∃ 𝓔 : ℝ, 0 ≤ 𝓔 ∧ 𝓔 ≤ 112200 * (Quadratic.rate k * q) ∧
      ∀ m, m <:+ L → Inv G E P₀ P₁ a₀ a₁ (8 * Quadratic.rate k * (1 + (2 * 𝓔 + 1))) m ∧
        ∀ u ∈ m, vS G E P₀ P₁ a₀ a₁ (m.erase u) u ≤ 𝓔 := by
  classical
  have hr := Quadratic.rate_nonneg k
  set r := Quadratic.rate k with hrdef
  -- the largest value
  obtain ⟨𝓔, h𝓔0, h𝓔, hmax⟩ : ∃ 𝓔 : ℝ, 0 ≤ 𝓔 ∧ (∀ m, m <:+ L → ∀ u ∈ m,
      vS G E P₀ P₁ a₀ a₁ (m.erase u) u ≤ 𝓔) ∧
      (𝓔 = 0 ∨ ∃ m, m <:+ L ∧ ∃ u ∈ m, vS G E P₀ P₁ a₀ a₁ (m.erase u) u = 𝓔) := by
    set S := (L.tails.toFinset ×ˢ (univ : Finset V)).filter fun p => p.2 ∈ p.1
    have hS : ∀ {m u}, (m, u) ∈ S ↔ m <:+ L ∧ u ∈ m := by
      intro m u; simp [S]
    rcases S.eq_empty_or_nonempty with he | hne
    · exact ⟨0, le_rfl, fun m hm u hu => absurd (hS.mpr ⟨hm, hu⟩) (by rw [he]; exact notMem_empty _),
        Or.inl rfl⟩
    · obtain ⟨⟨m, u⟩, hmu, h⟩ := exists_max_image S
        (fun p => vS G E P₀ P₁ a₀ a₁ (p.1.erase p.2) p.2) hne
      exact ⟨_, vS_nonneg _ _, fun m' hm' u' hu' => h (m', u') (hS.mpr ⟨hm', hu'⟩),
        Or.inr ⟨m, (hS.mp hmu).1, u, (hS.mp hmu).2, rfl⟩⟩
  set 𝒱 := 2 * 𝓔 + 1 with h𝒱
  have h𝒱0 : 0 ≤ 𝒱 := by linarith
  set A := 8 * r * (1 + 𝒱) with hA
  have hA0 : 0 ≤ A := by positivity
  have hAq : A * q ≤ (1 + 𝓔) / 10 ^ 5 := by
    have e : A * q = 16 * (r * q) * (1 + 𝓔) := by rw [hA, h𝒱]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_right (show 16 * (r * q) ≤ 1 / 10 ^ 5 by linarith [hN.rq])
      (show 0 ≤ 1 + 𝓔 by linarith)
    linarith
  -- a postponed vertex is close to the original order
  have post : ∀ m u w, w :: m <:+ L → u ∈ m → Inv G E P₀ P₁ a₀ a₁ A (m.erase u) →
      vS G E P₀ P₁ a₀ a₁ (m.erase u) w ≤ 𝒱 := by
    intro m u w hwm hu hI
    have hm : m <:+ L := (List.suffix_cons w m).trans hwm
    have hnd := hp.nodup.sublist hwm.sublist
    obtain ⟨hwm', hnm⟩ := List.nodup_cons.mp hnd
    have huw : w ≠ u := fun e => hwm' (e ▸ hu)
    have hlate := hp.late m u hm hu
    have hwr : w ∈ rest (m.erase u) := mem_rest.mpr fun h => hwm' (List.mem_of_mem_erase h)
    have h1 := (hF.step hO hN h𝒱0 (hp.nice_erase u hm hu) hlate ((h𝓔 m hm u hu).trans (by linarith))
      hI).2 w hwr huw
    have h2 : vS G E P₀ P₁ a₀ a₁ (u :: m.erase u) w = vS G E P₀ P₁ a₀ a₁ m w := by
      refine hF.vS_congr hO hN (y := y) (fun w' l hl => ?_) (hp.nice hm) ?_ w
      · rcases List.suffix_cons_iff.mp hl with e | hl
        · obtain ⟨rfl, rfl⟩ := List.cons.inj e; exact hlate
        · exact hp.nice_erase u hm hu w' l hl
      · rw [rest_cons, rest_erase hnm hu, erase_insert fun h => mem_rest.mp h hu]
    have h3 := h𝓔 (w :: m) hwm w List.mem_cons_self
    rw [List.erase_cons_head] at h3
    have h4 : R G (zz k) univ (m.erase u) u w ≤ 2 * q :=
      (single_le_sum (f := fun l => R G (zz k) univ (m.erase u) u l) (fun _ _ => Rz_nonneg _ _ _)
        (by rw [rest_cons]; exact mem_erase.mpr ⟨huw, hwr⟩)).trans hlate.row
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1650 * A by linarith)
    rw [h2] at h1
    have h6 := (abs_le.mp h1).1
    linarith
  -- the invariants
  have inv : ∀ m, m <:+ L → Inv G E P₀ P₁ a₀ a₁ A m ∧ ∀ u ∈ m, Inv G E P₀ P₁ a₀ a₁ A (m.erase u) := by
    intro m
    induction m with
    | nil => exact fun _ => ⟨inv_nil, fun u hu => absurd hu List.not_mem_nil⟩
    | cons w m ih =>
      intro hwm
      have hm : m <:+ L := (List.suffix_cons w m).trans hwm
      obtain ⟨i1, i2⟩ := ih hm
      refine ⟨(hF.step hO hN h𝒱0 (hp.nice hm) (hp.head hwm) ?_ i1).1, fun u hu => ?_⟩
      · have := h𝓔 (w :: m) hwm w List.mem_cons_self
        rw [List.erase_cons_head] at this
        linarith
      · by_cases hwu : w = u
        · subst hwu; rwa [List.erase_cons_head]
        · have hum : u ∈ m := (List.mem_cons.mp hu).resolve_left fun e => hwu e.symm
          rw [List.erase_cons_tail (by simpa using hwu)]
          exact (hF.step hO hN h𝒱0 (hp.nice_erase u hm hum) (hp.step w m u hwm hum)
            (post m u w hwm hum (i2 u hum)) (i2 u hum)).1
  -- the budget of a postponed vertex
  have budget : ∀ (pre m : List V), pre ++ m = L → ∀ u ∈ m, vS G E P₀ P₁ a₀ a₁ (m.erase u) u
      ≤ 3300 * A * ∑ l ∈ rest (u :: m.erase u), R G (zz k) univ (m.erase u) u l := by
    intro pre
    induction pre using List.reverseRecOn with
    | nil =>
      rintro m rfl u hu
      rw [List.nil_append] at hp
      have hn : m.Nodup := hp.nodup
      have hre : rest (m.erase u) = {u} := by
        rw [rest_erase hn hu]
        have : rest m = ∅ := eq_empty_of_forall_notMem fun v hv => mem_rest.mp hv (hp.full v)
        rw [this]; rfl
      have hs := hp.nice_erase u (List.suffix_refl m) hu
      have : vS G E P₀ P₁ a₀ a₁ (m.erase u) u = 0 := by
        refine sum_eq_zero fun j _ => le_antisymm (sup'_le _ _ fun c _ => ?_) (vs_nonneg _ _ _)
        rw [una_Df, una_last hO (hF.bal₁ j) (hF.bg₁ hO hN j hs).state hre,
          una_last hO (hF.bal₀ j) (hF.bg₀ hO hN j hs).state hre, sub_zero, abs_zero]
      rw [this, rest_cons, hre, erase_singleton, sum_empty, mul_zero]
    | append_singleton pre w ih =>
      intro m hm u hu
      have hwm : w :: m <:+ L := ⟨pre, by rw [← hm]; simp⟩
      have hmL : m <:+ L := (List.suffix_cons w m).trans hwm
      have hnd := hp.nodup.sublist hwm.sublist
      obtain ⟨hwm', hnm⟩ := List.nodup_cons.mp hnd
      have huw : u ≠ w := fun e => hwm' (e ▸ hu)
      have hstep := hp.step w m u hwm hu
      have h1 := ih (w :: m) (by rw [← hm]; simp) u (List.mem_cons_of_mem _ hu)
      rw [List.erase_cons_tail (by simpa using huw.symm)] at h1
      have hur : u ∈ rest (m.erase u) := mem_rest.mpr hnm.not_mem_erase
      have h2 := (hF.step hO hN h𝒱0 (hp.nice_erase u hmL hu) hstep
        (post m u w hwm hu ((inv m hmL).2 u hu)) ((inv m hmL).2 u hu)).2 u hur huw
      have h3 := post_row (G := G) (k := k) (m := m.erase u) (u := u) (w := w) (q := q)
        (by linarith [hN.small_zz.z_le]) huw hstep.nd hstep.row
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 3300 * A by linarith)
      have h5 := (abs_le.mp h2).1
      linarith
  -- the conclusion
  have hall : ∀ m, m <:+ L → ∀ u ∈ m, vS G E P₀ P₁ a₀ a₁ (m.erase u) u ≤ 6600 * (A * q) := by
    rintro m ⟨pre, hpre⟩ u hu
    have h1 := budget pre m hpre u hu
    have h2 := mul_le_mul_of_nonneg_left (hp.late m u ⟨pre, hpre⟩ hu).row
      (show 0 ≤ 3300 * A by linarith)
    linarith
  have h𝓔1 : 𝓔 ≤ 6600 * (A * q) := by
    rcases hmax with h | ⟨m, hm, u, hu, h⟩
    · rw [h]; positivity
    · rw [← h]; exact hall m hm u hu
  refine ⟨𝓔, h𝓔0, ?_, fun m hm => ⟨(inv m hm).1, h𝓔 m hm⟩⟩
  have h1 : 𝓔 ≤ 1 / 14 := by linarith
  have e : A * q = 16 * (1 + 𝓔) * (r * q) := by rw [hA, h𝒱]; ring
  rw [e] at h𝓔1
  have h2 : 0 ≤ r * q := mul_nonneg hr (Nat.cast_nonneg q)
  have h3 : 𝓔 ≤ 6600 * (16 * (1 + 1 / 14) * (r * q)) := h𝓔1.trans (by
    have := mul_le_mul_of_nonneg_right h1 h2
    linarith)
  have h4 : 𝓔 ≤ 1 / 80 := by linarith [hN.rq]
  have := mul_le_mul_of_nonneg_right h4 h2
  linarith

/-- **The influence at an edge**, in terms of the functions at the end of the order. -/
theorem influence {l : List V} (hxy : x ≠ y) (hl : rest l = {x, y})
    (hp : Plan G k (zz k) t q y (y :: x :: l))
    (hR : R G (zz k) univ l x y ≤ adjR G x y + 8 * zz k * t) :
    vS G E P₀ P₁ a₀ a₁ l x ≤ 10 ^ 6 * (Quadratic.rate k * q) ∧
      vS G E P₀ P₁ a₀ a₁ l y ≤ 10 ^ 6 * (Quadratic.rate k * q) ∧
      ∀ z : J → V → Fin k, ∑ j, |inter x (Df G E P₀ P₁ a₀ a₁ j l) (z j)|
        ≤ 3 * 10 ^ 6 * (Quadratic.rate k * q) := by
  have hr := Quadratic.rate_nonneg k
  obtain ⟨𝓔, h0, h𝓔, h⟩ := hF.closing hO hN hp
  have s1 : x :: l <:+ y :: x :: l := List.suffix_cons _ _
  have s0 : l <:+ y :: x :: l := (List.suffix_cons _ _).trans s1
  have hxl : x ∈ rest l := by rw [hl]; simp
  have hyl : y ∈ rest l := by rw [hl]; simp
  have hrq : 0 ≤ Quadratic.rate k * q := mul_nonneg hr (Nat.cast_nonneg q)
  have hrt : Quadratic.rate k * t ≤ Quadratic.rate k * q :=
    mul_le_mul_of_nonneg_left hN.small_zz.t_le hr
  have h𝓔2 : 𝓔 ≤ 1 / 80 := by linarith [hN.rq]
  have h1 := (h _ s1).2 x List.mem_cons_self
  have h2 := (h _ (List.suffix_refl _)).2 y List.mem_cons_self
  rw [List.erase_cons_head] at h1 h2
  have hx1 : vS G E P₀ P₁ a₀ a₁ l x ≤ 10 ^ 6 * (Quadratic.rate k * q) := by linarith
  refine ⟨hx1, ?_, fun z => ?_⟩
  · have h3 := (hF.step hO hN (𝒱 := 2 * 𝓔 + 1) (by linarith) (hp.nice s0) (hp.head s1)
      (h1.trans (by linarith)) (h l s0).1).2 y hyl hxy.symm
    have h4 : R G (zz k) univ l x y ≤ 2 * q :=
      (single_le_sum (f := fun v => R G (zz k) univ l x v) (fun _ _ => Rz_nonneg _ _ _)
        (by rw [rest_cons]; exact mem_erase.mpr ⟨hxy.symm, hyl⟩)).trans (hp.head s1).row
    have h5 := mul_le_mul_of_nonneg_left h4
      (show 0 ≤ 1650 * (8 * Quadratic.rate k * (1 + (2 * 𝓔 + 1))) by positivity)
    have h6 := (abs_le.mp h3).1
    have h7 := mul_le_mul_of_nonneg_right h𝓔2 hrq
    linarith
  · obtain ⟨ω, w1, w2, w3⟩ := (h l s0).1
    have hω0 : ∀ j B, 0 ≤ ω j B := fun j => (w1 j).nonneg
    have hdep : ∀ j, Dep {x, y} (Df G E P₀ P₁ a₀ a₁ j l) := fun j => by
      have d0 := (hF.bg₀ hO hN j (hp.nice s0)).state.dep
      have d1 := (hF.bg₁ hO hN j (hp.nice s0)).state.dep
      rw [hl] at d0 d1
      exact d1.sub d0
    have h3 := fun j => (w1 j).abs_inter_le hxy (hdep j) (by rw [← hl]; exact w2 j) (z j)
    refine (sum_le_sum fun j _ => h3 j).trans ?_
    rw [← mul_sum]
    have h4 := w3 x hxl y hyl hxy
    have hA0 : 0 ≤ 8 * Quadratic.rate k * (1 + (2 * 𝓔 + 1)) := by positivity
    have h5 := mul_nonneg (mul_nonneg hA0 (show 0 ≤ 1100 * Quadratic.rate k by linarith))
      (Ysum_nonneg (G := G) (k := k) l x y)
    have h6 := mul_le_mul_of_nonneg_left (show R G (zz k) univ l x y - adjR G x y ≤ 8 * zz k * t by
      linarith) hA0
    have hk : (0 : ℝ) < k := k_pos
    have hkr : (k : ℝ) * Quadratic.rate k = 48 := by
      rw [Quadratic.rate]; field_simp
    have h7 : ∑ j, wt₂ (ω j) x y ≤ 8 * Quadratic.rate k * (1 + (2 * 𝓔 + 1)) * (8 * zz k * t) := by
      linarith
    refine (mul_le_mul_of_nonneg_left h7 (by positivity)).trans ?_
    have e : (k : ℝ) / 16 * (8 * Quadratic.rate k * (1 + (2 * 𝓔 + 1)) * (8 * zz k * t))
        = (k * Quadratic.rate k) * (53600 * (1 + 𝓔)) * (Quadratic.rate k * t) := by rw [zz]; ring
    rw [e, hkr]
    have h8 : 0 ≤ Quadratic.rate k * t := mul_nonneg hr (Nat.cast_nonneg t)
    have h9 := mul_le_mul_of_nonneg_right h𝓔2 h8
    linarith

end Fam

end Outerplanar.Wecc.Dichotomy
