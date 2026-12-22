/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Outerplanar.Wecc.Dichotomy.Messages

/-!
# The fixed point of the balanced messages

`exists_fixed`: for a tree decomposition with bags of size at most `b` and pair multiplicity at
most `p`, and `(cC b p)² ≤ k`, there are unary fields `a i v` and raw functions `r i d` of size at
most `cR b / k` which reproduce themselves under the simultaneous updates of §3.2 (`Fixed`). The
updates are contractions with constant `1/2` on a box in the sup norm. No constant depends on the
size of the tree.

The explicit constants are `cR`, `cA` and `cC`.

## Provenance

`Outerplanar/Wecc/MinorDichotomy.md`, §3.2, refereed in
`ai_research_notes/REFEREE_MINOR_DICHOTOMY.md`. The constant `cA` has `2 b` in place of `b`, because
the exponent of the unary update is centred here. Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset
open scoped BigOperators NNReal

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k]

/-! ### Constants -/

/-- `R`: `R / k` bounds the fields and the raw messages. -/
noncomputable def cR (b : ℕ) : ℝ := 16 * (6 * b ^ 2 + 1)

/-- `A`: `A / k` bounds the exponents. -/
noncomputable def cA (b p : ℕ) : ℝ := (2 * b + 4 * b ^ 3 * p) * cR b

/-- `C`: the constant of the edge estimate. -/
noncomputable def cC (b p : ℕ) : ℝ := 8 * (cA b p + 8 * (6 * b ^ 2 + 1))

theorem cR_ge (b : ℕ) : 16 ≤ cR b := by
  have : (0 : ℝ) ≤ (b : ℝ) ^ 2 := by positivity
  rw [cR]; linarith

theorem cA_nonneg (b p : ℕ) : 0 ≤ cA b p := by
  have := cR_ge b
  unfold cA; positivity

theorem cC_ge (b p : ℕ) : 64 ≤ cC b p := by
  have h1 := cA_nonneg b p
  have : (0 : ℝ) ≤ (b : ℝ) ^ 2 := by positivity
  rw [cC]; linarith

/-- The numerical consequences of `C² ≤ k`. -/
structure Large (b p k : ℕ) : Prop where
  k_m : 2 * (12 * b ^ 2 + 1) ≤ k
  k_A : 2 * cA b p ≤ k
  k_sq : cA b p ^ 2 ≤ k
  contr : (6 * (b : ℝ) ^ 2 + cA b p) * cA b p ≤ k
  k_C : cC b p ≤ k

theorem large_of_le {b p k : ℕ} (hk : cC b p ^ 2 ≤ k) : Large b p k := by
  have h1 := cA_nonneg b p
  have h2 : (0 : ℝ) ≤ (b : ℝ) ^ 2 := by positivity
  have h3 := cC_ge b p
  have h4 : cC b p ≤ k := le_trans (by nlinarith) hk
  have h5 : cC b p = 8 * (cA b p + 8 * (6 * b ^ 2 + 1)) := rfl
  refine ⟨?_, by linarith, le_trans ?_ hk, le_trans ?_ hk, h4⟩
  · have : (2 : ℝ) * (12 * (b : ℝ) ^ 2 + 1) ≤ k := by linarith
    exact_mod_cast this
  · exact pow_le_pow_left₀ h1 (by linarith) 2
  · calc (6 * (b : ℝ) ^ 2 + cA b p) * cA b p ≤ cC b p * cC b p :=
          mul_le_mul (by linarith) (by linarith) h1 (by linarith)
      _ = cC b p ^ 2 := (sq _).symm

/-! ### The updates -/

variable {G : SimpleGraph V}

variable {T : TreeDec G} {E : Finset (V × V)} {P : V × V → Fin k → Fin k → ℝ} {b p : ℕ}

/-- The exponent of the raw message from `i` in the direction `d`. -/
noncomputable def hRaw (a : T.I → V → Fin k → ℝ) (r : T.I → T.I → (V → Fin k) → ℝ) (i d : T.I)
    (x : V → Fin k) : ℝ :=
  ufld (T.bag i) (a i) x + msg T (univ.filter fun w => w ≠ i ∧ T.nxt i w ≠ d) r i x

/-- The exponent of the unary field at `v` in the bag `i`. -/
noncomputable def hUni (a : T.I → V → Fin k → ℝ) (r : T.I → T.I → (V → Fin k) → ℝ) (i : T.I)
    (v : V) (x : V → Fin k) : ℝ :=
  ufld ((T.bag i).erase v) (a i) x + msg T (univ.erase i) r i x

/-- The new raw functions. -/
noncomputable def upR (E : Finset (V × V)) (P : V × V → Fin k → Fin k → ℝ)
    (a : T.I → V → Fin k → ℝ) (r : T.I → T.I → (V → Fin k) → ℝ) (i d : T.I) :
    (V → Fin k) → ℝ :=
  lg (T.bag i ∩ T.bag d) (outE E (T.bag i) (T.bag i ∩ T.bag d)) P (hRaw a r i d)

/-- The logarithm of the marginal at `v` without the field at `v`. -/
noncomputable def upL (E : Finset (V × V)) (P : V × V → Fin k → Fin k → ℝ)
    (a : T.I → V → Fin k → ℝ) (r : T.I → T.I → (V → Fin k) → ℝ) (i : T.I) (v : V)
    (t : Fin k) : ℝ :=
  lg {v} (outE E (T.bag i) {v}) P (hUni a r i v) fun _ => t

/-- The new unary fields. -/
noncomputable def upA (E : Finset (V × V)) (P : V × V → Fin k → Fin k → ℝ)
    (a : T.I → V → Fin k → ℝ) (r : T.I → T.I → (V → Fin k) → ℝ) (i : T.I) (v : V)
    (t : Fin k) : ℝ :=
  (𝔼 s, upL E P a r i v s) - upL E P a r i v t

theorem smallBag_outE (hP : ∀ e ∈ E, Adm k (P e)) (hne : ∀ e ∈ E, e.1 ≠ e.2)
    (hL : Large b p k) {B : Finset V} (hB : B.card ≤ b) (S : Finset V) :
    SmallBag S (outE E B S) P (b ^ 2) (cA b p) :=
  ⟨card_outE_le hB, fun e he => hP e (mem_outE.mp he).1.1,
    fun e he => ⟨hne e (mem_outE.mp he).1.1, (mem_outE.mp he).2⟩, cA_nonneg b p, hL.k_m, hL.k_A,
    hL.k_sq⟩

section Bounds

variable {a a' : T.I → V → Fin k → ℝ} {r r' : T.I → T.I → (V → Fin k) → ℝ} {ρ : ℝ}

theorem abs_hRaw_le (hT : T.Bounded b p) (hρ : 0 ≤ ρ) (ha : ∀ i v t, |a i v t| ≤ ρ)
    (hr : ∀ i d x, |r i d x| ≤ ρ) (i d : T.I) (x : V → Fin k) :
    |hRaw a r i d x| ≤ (b + 2 * b ^ 3 * p) * ρ := by
  refine (abs_add_le _ _).trans ?_
  have h1 := abs_ufld_le (hT.card_bag i) hρ (ha i) x
  have h2 := abs_msg_le hT hρ hr (univ.filter fun w => w ≠ i ∧ T.nxt i w ≠ d) i x
  linarith

theorem abs_hUni_le (hT : T.Bounded b p) (hρ : 0 ≤ ρ) (ha : ∀ i v t, |a i v t| ≤ ρ)
    (hr : ∀ i d x, |r i d x| ≤ ρ) (i : T.I) (v : V) (x : V → Fin k) :
    |hUni a r i v x| ≤ (b + 2 * b ^ 3 * p) * ρ := by
  refine (abs_add_le _ _).trans ?_
  have h1 := abs_ufld_le ((Finset.card_le_card (Finset.erase_subset v _)).trans (hT.card_bag i))
    hρ (ha i) x
  have h2 := abs_msg_le hT hρ hr (univ.erase i) i x
  linarith

theorem abs_hRaw_sub_le (hT : T.Bounded b p) (hρ : 0 ≤ ρ)
    (ha : ∀ i v t, |a i v t - a' i v t| ≤ ρ) (hr : ∀ i d x, |r i d x - r' i d x| ≤ ρ)
    (i d : T.I) (x : V → Fin k) :
    |hRaw a r i d x - hRaw a' r' i d x| ≤ (b + 2 * b ^ 3 * p) * ρ := by
  have e : hRaw a r i d x - hRaw a' r' i d x
      = hRaw (fun i v t => a i v t - a' i v t) (fun i d x => r i d x - r' i d x) i d x := by
    unfold hRaw
    rw [← ufld_sub, ← msg_sub]; ring
  rw [e]
  exact abs_hRaw_le hT hρ ha hr i d x

theorem abs_hUni_sub_le (hT : T.Bounded b p) (hρ : 0 ≤ ρ)
    (ha : ∀ i v t, |a i v t - a' i v t| ≤ ρ) (hr : ∀ i d x, |r i d x - r' i d x| ≤ ρ)
    (i : T.I) (v : V) (x : V → Fin k) :
    |hUni a r i v x - hUni a' r' i v x| ≤ (b + 2 * b ^ 3 * p) * ρ := by
  have e : hUni a r i v x - hUni a' r' i v x
      = hUni (fun i v t => a i v t - a' i v t) (fun i d x => r i d x - r' i d x) i v x := by
    unfold hUni
    rw [← ufld_sub, ← msg_sub]; ring
  rw [e]
  exact abs_hUni_le hT hρ ha hr i v x

end Bounds

/-- The size of the exponents for fields and messages in the box. -/
theorem box_eq (b p k : ℕ) : (b + 2 * b ^ 3 * p) * (cR b / k) = cA b p / k / 2 := by
  rw [cA]; ring

theorem abs_expect_sub_le {φ : Fin k → ℝ} {c : ℝ} (h : ∀ t, |φ t| ≤ c) (t : Fin k) :
    |(𝔼 s, φ s) - φ t| ≤ 2 * c := by
  have h1 : |𝔼 s, φ s| ≤ c := (Finset.abs_expect_le _ _).trans
    ((Finset.expect_le_expect fun s _ => h s).trans (le_of_eq (Fintype.expect_const c)))
  have := abs_sub (𝔼 s, φ s) (φ t)
  linarith [h t]

/-! ### The fixed point -/

/-- Fields and raw messages of the size `cR b / k` reproduced by the updates. -/
structure Fixed (T : TreeDec G) (E : Finset (V × V)) (P : V × V → Fin k → Fin k → ℝ) (b : ℕ)
    (a : T.I → V → Fin k → ℝ) (r : T.I → T.I → (V → Fin k) → ℝ) : Prop where
  abs_a : ∀ i v t, |a i v t| ≤ cR b / k
  abs_r : ∀ i d x, |r i d x| ≤ cR b / k
  eq_a : ∀ i v t, upA E P a r i v t = a i v t
  eq_r : ∀ i d x, upR E P a r i d x = r i d x

/-- The two updates together. -/
noncomputable def step (T : TreeDec G) (E : Finset (V × V)) (P : V × V → Fin k → Fin k → ℝ)
    (s : (T.I → V → Fin k → ℝ) × (T.I → T.I → (V → Fin k) → ℝ)) :
    (T.I → V → Fin k → ℝ) × (T.I → T.I → (V → Fin k) → ℝ) :=
  (upA E P s.1 s.2, upR E P s.1 s.2)

theorem dist_state_le {s s' : (T.I → V → Fin k → ℝ) × (T.I → T.I → (V → Fin k) → ℝ)} {c : ℝ}
    (hc : 0 ≤ c) : dist s s' ≤ c ↔ (∀ i v t, |s.1 i v t - s'.1 i v t| ≤ c) ∧
      ∀ i d x, |s.2 i d x - s'.2 i d x| ≤ c := by
  simp only [Prod.dist_eq, max_le_iff, dist_pi_le_iff hc, Real.dist_eq]

theorem step_box (hT : T.Bounded b p) (hP : ∀ e ∈ E, Adm k (P e)) (hne : ∀ e ∈ E, e.1 ≠ e.2)
    (hL : Large b p k) {a : T.I → V → Fin k → ℝ} {r : T.I → T.I → (V → Fin k) → ℝ}
    (ha : ∀ i v t, |a i v t| ≤ cR b / k) (hr : ∀ i d x, |r i d x| ≤ cR b / k) :
    (∀ i v t, |upA E P a r i v t| ≤ cR b / k) ∧ ∀ i d x, |upR E P a r i d x| ≤ cR b / k := by
  have hR := cR_ge b
  have hρ : 0 ≤ cR b / k := div_nonneg (by linarith) (Nat.cast_nonneg k)
  have e : 2 * (8 * (6 * ((b ^ 2 : ℕ) : ℝ) + 1) / k) = cR b / k := by rw [cR]; push_cast; ring
  constructor
  · intro i v t
    rw [← e]
    refine abs_expect_sub_le (fun s => ?_) t
    exact abs_lg_le (smallBag_outE hP hne hL (hT.card_bag i) _)
      (fun x => (abs_hUni_le hT hρ ha hr i v x).trans (box_eq b p k).le) _
  · intro i d x
    have h1 := abs_lg_le (smallBag_outE hP hne hL (hT.card_bag i) (T.bag i ∩ T.bag d))
      (fun x => (abs_hRaw_le hT hρ ha hr i d x).trans (box_eq b p k).le) x
    refine h1.trans ?_
    rw [← e] at hρ ⊢
    linarith

theorem step_contract (hT : T.Bounded b p) (hP : ∀ e ∈ E, Adm k (P e))
    (hne : ∀ e ∈ E, e.1 ≠ e.2) (hL : Large b p k)
    {a a' : T.I → V → Fin k → ℝ} {r r' : T.I → T.I → (V → Fin k) → ℝ}
    (ha : ∀ i v t, |a i v t| ≤ cR b / k) (hr : ∀ i d x, |r i d x| ≤ cR b / k)
    (ha' : ∀ i v t, |a' i v t| ≤ cR b / k) (hr' : ∀ i d x, |r' i d x| ≤ cR b / k)
    {η : ℝ} (hη : 0 ≤ η) (hda : ∀ i v t, |a i v t - a' i v t| ≤ η)
    (hdr : ∀ i d x, |r i d x - r' i d x| ≤ η) :
    (∀ i v t, |upA E P a r i v t - upA E P a' r' i v t| ≤ 1 / 2 * η) ∧
      ∀ i d x, |upR E P a r i d x - upR E P a' r' i d x| ≤ 1 / 2 * η := by
  have hR := cR_ge b
  have hk := k_pos (k := k)
  have hρ : 0 ≤ cR b / k := div_nonneg (by linarith) (Nat.cast_nonneg k)
  set c : ℝ := 4 * (6 * ((b ^ 2 : ℕ) : ℝ) + cA b p) / k * (2 * ((b + 2 * b ^ 3 * p) * η)) with hc
  have hA := cA_nonneg b p
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hc2 : 2 * c ≤ 1 / 2 * η := by
    have h1 : 2 * c * (cR b * k) = 8 * ((6 * (b : ℝ) ^ 2 + cA b p) * cA b p) * η := by
      rw [hc]; push_cast; field_simp; rw [cA]; ring
    have h2 : 8 * ((6 * (b : ℝ) ^ 2 + cA b p) * cA b p) * η ≤ 8 * k * η := by
      have := hL.contr
      gcongr
    have h3 : 8 * k * η ≤ 1 / 2 * η * (cR b * k) := by
      nlinarith [mul_nonneg (mul_nonneg hk.le hη) (sub_nonneg.mpr hR)]
    have h4 : 0 < cR b * k := by positivity
    exact le_of_mul_le_mul_right (by linarith) h4
  constructor
  · intro i v t
    refine le_trans ?_ hc2
    have e : upA E P a r i v t - upA E P a' r' i v t
        = (𝔼 s, (upL E P a r i v s - upL E P a' r' i v s))
          - (upL E P a r i v t - upL E P a' r' i v t) := by
      rw [Finset.expect_sub_distrib]; unfold upA; ring
    rw [e]
    refine abs_expect_sub_le (φ := fun s => upL E P a r i v s - upL E P a' r' i v s)
      (fun s => ?_) t
    exact abs_lg_sub_le (smallBag_outE hP hne hL (hT.card_bag i) _)
      (fun x => (abs_hUni_le hT hρ ha hr i v x).trans (box_eq b p k).le)
      (fun x => (abs_hUni_le hT hρ ha' hr' i v x).trans (box_eq b p k).le)
      (abs_hUni_sub_le hT hη hda hdr i v) _
  · intro i d x
    have h1 := abs_lg_sub_le (smallBag_outE hP hne hL (hT.card_bag i) (T.bag i ∩ T.bag d))
      (fun x => (abs_hRaw_le hT hρ ha hr i d x).trans (box_eq b p k).le)
      (fun x => (abs_hRaw_le hT hρ ha' hr' i d x).trans (box_eq b p k).le)
      (abs_hRaw_sub_le hT hη hda hdr i d) x
    refine le_trans h1 (le_trans ?_ hc2)
    linarith

/-- **The fixed point of the balanced messages.** -/
theorem exists_fixed (hT : T.Bounded b p) (hP : ∀ e ∈ E, Adm k (P e))
    (hne : ∀ e ∈ E, e.1 ≠ e.2) (hL : Large b p k) : ∃ a r, Fixed T E P b a r := by
  have hρ : 0 ≤ cR b / k := div_nonneg (by linarith [cR_ge b]) (Nat.cast_nonneg k)
  have hbox : ∀ s : (T.I → V → Fin k → ℝ) × (T.I → T.I → (V → Fin k) → ℝ),
      s ∈ Metric.closedBall 0 (cR b / k) ↔ (∀ i v t, |s.1 i v t| ≤ cR b / k) ∧
        ∀ i d x, |s.2 i d x| ≤ cR b / k := by
    intro s
    rw [Metric.mem_closedBall, dist_state_le hρ]
    simp
  have hmaps : Set.MapsTo (step T E P) (Metric.closedBall 0 (cR b / k))
      (Metric.closedBall 0 (cR b / k)) := by
    intro s hs
    rw [hbox] at hs ⊢
    exact step_box hT hP hne hL hs.1 hs.2
  have hcon : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict (step T E P) _ _) := by
    refine ⟨by rw [div_lt_one (by norm_num)]; norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    rintro ⟨s, hs⟩ ⟨s', hs'⟩
    rw [hbox] at hs hs'
    have h1 := (dist_state_le (s := s) (s' := s') dist_nonneg).mp le_rfl
    have h2 := step_contract hT hP hne hL hs.1 hs.2 hs'.1 hs'.2 dist_nonneg h1.1 h1.2
    have h3 : dist (step T E P s) (step T E P s') ≤ 1 / 2 * dist s s' :=
      (dist_state_le (by positivity)).mpr h2
    simpa [Subtype.dist_eq] using h3
  obtain ⟨s, hs, hfix, -⟩ := hcon.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hmaps
    (Metric.mem_closedBall_self hρ) (edist_ne_top _ _)
  rw [hbox] at hs
  refine ⟨s.1, s.2, hs.1, hs.2, fun i v t => ?_, fun i d x => ?_⟩
  · exact congrFun (congrFun (congrFun (congrArg Prod.fst hfix) i) v) t
  · exact congrFun (congrFun (congrFun (congrArg Prod.snd hfix) i) d) x

end Outerplanar.Wecc.Dichotomy
