/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Extend
import Outerplanar.Wecc.Dichotomy.FixedPoint

/-!
# Bag densities and their calibration on the whole cube

At a fixed point of the messages, the density of the bag `i` is `dens i`: the product of all
matrices inside the bag and the exponential of its fields and incoming messages, with average
`Zb i > 0`. For a neighbour `d` the reduced marginal `red i d` is the conditional average, given
the separator `bag i ∩ bag d`, of `dens i` without the factors inside the separator.

* `Sys.expect_dens_coord`: all one-vertex marginals of the bag densities are uniform.
* `Sys.red_eq`, `Sys.pstar_log_red`: the projection of `log (red i d)` is `frm i d + frm d i`, the
  sum of the messages arriving through the two sides of the tree edge. This is where the recursion of
  the messages is used; it follows from the two-sidedness of the tree edges.
* `Sys.calibration`: `red i d / Zb i = red d i / Zb d` **at every configuration**, including those
  at which a matrix vanishes.

## Provenance

`Outerplanar/Wecc/MinorDichotomy.md`, §3.3, refereed in
`ai_research_notes/REFEREE_MINOR_DICHOTOMY.md`; the passage from the support to the whole cube is
`reduced_marginal_unique`. Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k]

variable {G : SimpleGraph V} {T : TreeDec G} {E : Finset (V × V)}
  {P : V × V → Fin k → Fin k → ℝ} {b p : ℕ} {a : T.I → V → Fin k → ℝ}
  {r : T.I → T.I → (V → Fin k) → ℝ}

/-- The standing hypotheses of §3.3 and §3.4: admissible matrices without loops, a bounded tree
decomposition, a large `k`, and a fixed point of the messages. -/
structure Sys (T : TreeDec G) (E : Finset (V × V)) (P : V × V → Fin k → Fin k → ℝ) (b p : ℕ)
    (a : T.I → V → Fin k → ℝ) (r : T.I → T.I → (V → Fin k) → ℝ) : Prop where
  bdd : T.Bounded b p
  adm : ∀ e ∈ E, Adm k (P e)
  ne : ∀ e ∈ E, e.1 ≠ e.2
  large : Large b p k
  fixed : Fixed T E P b a r

/-! ### Exponents -/

/-- The exponent of the bag `i`: its fields and all incoming messages. -/
noncomputable def expo (a : T.I → V → Fin k → ℝ) (r : T.I → T.I → (V → Fin k) → ℝ) (i : T.I)
    (x : V → Fin k) : ℝ :=
  ufld (T.bag i) (a i) x + msg T (univ.erase i) r i x

/-- The messages arriving at `i` through the neighbour `d`. -/
noncomputable def frm (r : T.I → T.I → (V → Fin k) → ℝ) (i d : T.I) (x : V → Fin k) : ℝ :=
  msg T (univ.filter fun w => w ≠ i ∧ T.nxt i w = d) r i x

theorem dep_expo (a : T.I → V → Fin k → ℝ) (r : T.I → T.I → (V → Fin k) → ℝ) (i : T.I) :
    Dep (T.bag i) (expo a r i) :=
  (dep_ufld _ _).add (dep_msg _ _ _)

theorem expo_eq_frm (a : T.I → V → Fin k → ℝ) (r : T.I → T.I → (V → Fin k) → ℝ) (i d : T.I)
    (x : V → Fin k) : expo a r i x = frm r i d x + hRaw a r i d x := by
  have h : msg T (univ.erase i) r i x = msg T (univ.filter fun w => w ≠ i ∧ T.nxt i w = d) r i x
      + msg T (univ.filter fun w => w ≠ i ∧ T.nxt i w ≠ d) r i x := by
    unfold msg
    rw [← Finset.sum_filter_add_sum_filter_not (univ.erase i) (fun w => T.nxt i w = d)]
    congr 1 <;>
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext w; simp
  rw [expo, frm, hRaw, h]; ring

theorem expo_eq_uni (a : T.I → V → Fin k → ℝ) (r : T.I → T.I → (V → Fin k) → ℝ) {i : T.I}
    {v : V} (hv : v ∈ T.bag i) (x : V → Fin k) :
    expo a r i x = a i v (x v) + hUni a r i v x := by
  have h : ufld (T.bag i) (a i) x = a i v (x v) + ufld ((T.bag i).erase v) (a i) x :=
    (Finset.add_sum_erase (T.bag i) (fun w => a i w (x w)) hv).symm
  rw [expo, hUni, h]; ring

/-- Messages arriving through `d` depend on the separator only, by running intersection. -/
theorem inter_subset_of_nxt {i d w : T.I} (h : T.Adj i d) (hw : w ≠ i) (hn : T.nxt i w = d) :
    T.bag w ∩ T.bag i ⊆ T.bag i ∩ T.bag d := by
  intro v hv
  rw [Finset.mem_inter] at hv ⊢
  exact ⟨hv.2, TreeDec.mem_of_nxt h hw hn hv.1 hv.2⟩

theorem dep_frm (r : T.I → T.I → (V → Fin k) → ℝ) {i d : T.I} (h : T.Adj i d) :
    Dep (T.bag i ∩ T.bag d) (frm r i d) :=
  Dep.sum fun w hw => by
    have hw' := (Finset.mem_filter.mp hw).2
    exact (dep_pstar _ _).mono (inter_subset_of_nxt h hw'.1 hw'.2)

/-- **The recursion of the messages**: beyond the raw function of `i`, the messages arriving at
`d` through `i` are the projections of the other messages arriving at `i`. -/
theorem frm_eq (r : T.I → T.I → (V → Fin k) → ℝ) {i d : T.I} (h : T.Adj i d) (x : V → Fin k) :
    frm r d i x = pstar (T.bag i ∩ T.bag d) (r i d) x
      + pstar (T.bag i ∩ T.bag d)
        (msg T (univ.filter fun w => w ≠ i ∧ T.nxt i w ≠ d) r i) x := by
  have hi : i ∈ univ.filter fun w => w ≠ d ∧ T.nxt d w = i :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm.ne, TreeDec.nxt_self_of_adj h.symm⟩
  have hs : (univ.filter fun w => w ≠ d ∧ T.nxt d w = i).erase i
      = univ.filter fun w => w ≠ i ∧ T.nxt i w ≠ d := by
    ext w
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right fun hw => (TreeDec.nxt_ne_iff h hw).symm
  rw [frm, msg, ← Finset.add_sum_erase _ _ hi, hs, TreeDec.nxt_self_of_adj h]
  congr 1
  unfold msg
  rw [pstar_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  obtain ⟨hw1, hw2⟩ := (Finset.mem_filter.mp hw).2
  obtain ⟨hw3, hw4⟩ := (TreeDec.nxt_ne_iff h hw1).mp hw2
  have hsub := inter_subset_of_nxt h.symm hw3 hw4
  rw [pstar_pstar, TreeDec.nxt_eq_nxt h hw1 hw3]
  congr 1
  ext v
  have := @hsub v
  simp only [Finset.mem_inter] at this ⊢
  tauto

namespace Sys

variable (h : Sys T E P b p a r)
include h

theorem rho_nonneg : 0 ≤ cR b / k :=
  div_nonneg (by linarith [cR_ge b]) (Nat.cast_nonneg k)

theorem smallBag (i : T.I) (S : Finset V) :
    SmallBag S (outE E (T.bag i) S) P (b ^ 2) (cA b p) :=
  smallBag_outE h.adm h.ne h.large (h.bdd.card_bag i) S

theorem abs_expo_le (i : T.I) (x : V → Fin k) : |expo a r i x| ≤ cA b p / k / 2 := by
  rw [← box_eq]
  refine (abs_add_le _ _).trans ?_
  have h1 := abs_ufld_le (h.bdd.card_bag i) h.rho_nonneg (h.fixed.abs_a i) x
  have h2 := abs_msg_le h.bdd h.rho_nonneg h.fixed.abs_r (univ.erase i) i x
  linarith

theorem abs_hRaw_le' (i d : T.I) (x : V → Fin k) : |hRaw a r i d x| ≤ cA b p / k / 2 :=
  (abs_hRaw_le h.bdd h.rho_nonneg h.fixed.abs_a h.fixed.abs_r i d x).trans (box_eq b p k).le

theorem abs_hUni_le' (i : T.I) (v : V) (x : V → Fin k) :
    |hUni a r i v x| ≤ cA b p / k / 2 :=
  (abs_hUni_le h.bdd h.rho_nonneg h.fixed.abs_a h.fixed.abs_r i v x).trans (box_eq b p k).le

/-- The fields of the fixed point are centred. -/
theorem centred (i : T.I) (v : V) : ∑ t, a i v t = 0 := by
  have h1 : ∀ t, a i v t = (𝔼 s, upL E P a r i v s) - upL E P a r i v t := fun t =>
    (h.fixed.eq_a i v t).symm
  simp only [h1]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Fintype.expect_eq_sum_div_card,
    Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀, sub_self]
  rw [Fintype.card_fin]; exact (k_pos (k := k)).ne'

theorem condE_hUni (i : T.I) (v : V) (x : V → Fin k) : condE {v} (hUni a r i v) x = 0 := by
  unfold hUni
  rw [condE_add]
  unfold ufld msg
  rw [condE_sum, condE_sum, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
  · exact fun w _ => condE_singleton_pstar v _ _ x
  · intro w hw
    rw [(dep_coord (Finset.mem_singleton_self w) (a i w)).condE_eq_inter,
      Finset.singleton_inter_of_notMem (by
        rw [Finset.mem_singleton]; exact (Finset.ne_of_mem_erase hw).symm), condE_empty,
      expect_coord w (a i w), expect_eq_zero_of_sum (h.centred i w)]

end Sys

/-! ### Bag densities -/

/-- The density of the bag `i`, not normalised. -/
noncomputable def dens (E : Finset (V × V)) (P : V × V → Fin k → Fin k → ℝ)
    (a : T.I → V → Fin k → ℝ) (r : T.I → T.I → (V → Fin k) → ℝ) (i : T.I) (x : V → Fin k) : ℝ :=
  edgeProd (inE E (T.bag i)) P x * Real.exp (expo a r i x)

/-- The average of the bag density. -/
noncomputable def Zb (E : Finset (V × V)) (P : V × V → Fin k → Fin k → ℝ)
    (a : T.I → V → Fin k → ℝ) (r : T.I → T.I → (V → Fin k) → ℝ) (i : T.I) : ℝ :=
  𝔼 x, dens E P a r i x

/-- The reduced marginal of the bag `i` on its separator with `d`. -/
noncomputable def red (E : Finset (V × V)) (P : V × V → Fin k → Fin k → ℝ)
    (a : T.I → V → Fin k → ℝ) (r : T.I → T.I → (V → Fin k) → ℝ) (i d : T.I) :
    (V → Fin k) → ℝ :=
  condE (T.bag i ∩ T.bag d) fun y =>
    edgeProd (outE E (T.bag i) (T.bag i ∩ T.bag d)) P y * Real.exp (expo a r i y)

theorem dep_dens (i : T.I) : Dep (T.bag i) (dens E P a r i) :=
  (dep_inE E _ P).mul ((dep_expo a r i).map Real.exp)

theorem dep_red (i d : T.I) : Dep (T.bag i ∩ T.bag d) (red E P a r i d) := dep_condE _ _

/-- The bag density against functions of the separator. -/
theorem expect_dens_sep (i d : T.I) {g : (V → Fin k) → ℝ} (hg : Dep (T.bag i ∩ T.bag d) g) :
    𝔼 x, dens E P a r i x * g x
      = 𝔼 x, edgeProd (inE E (T.bag i ∩ T.bag d)) P x * red E P a r i d x * g x := by
  have h1 : ∀ x, dens E P a r i x * g x
      = (edgeProd (inE E (T.bag i ∩ T.bag d)) P x * g x)
        * (edgeProd (outE E (T.bag i) (T.bag i ∩ T.bag d)) P x * Real.exp (expo a r i x)) := by
    intro x
    rw [dens, edgeProd_split Finset.inter_subset_left]; ring
  simp only [h1]
  rw [((dep_inE E _ P).mul hg).expect_mul]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [red]; ring

namespace Sys

variable (h : Sys T E P b p a r)
include h

theorem Zb_eq (i : T.I) : Zb E P a r i
    = Real.exp (condE ∅ (expo a r i) 0 + lg ∅ (outE E (T.bag i) ∅) P (expo a r i) 0) := by
  rw [← condE_exp_eq (h.smallBag i ∅) (h.abs_expo_le i), condE_empty,
    outE_eq_inE h.ne (by simp)]
  rfl

theorem Zb_pos (i : T.I) : 0 < Zb E P a r i := by
  rw [h.Zb_eq]; exact Real.exp_pos _

/-- **The one-vertex marginals of the bag densities are uniform.** -/
theorem expect_dens_coord (i : T.I) (v : V) (u : Fin k → ℝ) :
    𝔼 x, dens E P a r i x * u (x v) = Zb E P a r i * 𝔼 t, u t := by
  by_cases hv : v ∈ T.bag i
  · have h1 : ∀ x, condE {v} (dens E P a r i) x = Real.exp (𝔼 s, upL E P a r i v s) := by
      intro x
      have e : dens E P a r i = fun y => Real.exp (a i v (y v))
          * (edgeProd (outE E (T.bag i) {v}) P y * Real.exp (hUni a r i v y)) := by
        funext y
        rw [dens, expo_eq_uni a r hv, Real.exp_add, outE_eq_inE h.ne (by simp)]; ring
      rw [e, ((dep_coord (Finset.mem_singleton_self v) (a i v)).map Real.exp).condE_mul,
        condE_exp_eq (h.smallBag i {v}) (h.abs_hUni_le' i v), h.condE_hUni, zero_add,
        ← Real.exp_add]
      congr 1
      have h2 : lg {v} (outE E (T.bag i) {v}) P (hUni a r i v) x = upL E P a r i v (x v) :=
        dep_lg _ _ _ _ _ _ fun w hw => by rw [Finset.mem_singleton.mp hw]
      rw [h2, ← h.fixed.eq_a i v (x v), upA]; ring
    have h3 : ∀ u : Fin k → ℝ, 𝔼 x, dens E P a r i x * u (x v)
        = Real.exp (𝔼 s, upL E P a r i v s) * 𝔼 t, u t := by
      intro u
      simp only [mul_comm (dens E P a r i _)]
      rw [(dep_coord (Finset.mem_singleton_self v) u).expect_mul]
      simp only [h1]
      rw [← Finset.expect_mul, expect_coord v u, mul_comm]
    have h4 := h3 fun _ => 1
    simp only [mul_one, Fintype.expect_const] at h4
    rw [h3, Zb, h4]
  · exact (dep_dens i).expect_mul_coord hv u

/-- **The reduced marginal at a fixed point.** -/
theorem red_eq {i d : T.I} (hid : T.Adj i d) (x : V → Fin k) :
    red E P a r i d x = Real.exp (frm r i d x
      + (condE (T.bag i ∩ T.bag d) (hRaw a r i d) x + r i d x)) := by
  have e : (fun y => edgeProd (outE E (T.bag i) (T.bag i ∩ T.bag d)) P y
        * Real.exp (expo a r i y))
      = fun y => Real.exp (frm r i d y) * (edgeProd (outE E (T.bag i) (T.bag i ∩ T.bag d)) P y
        * Real.exp (hRaw a r i d y)) := by
    funext y
    rw [expo_eq_frm a r i d, Real.exp_add]; ring
  rw [red, e, ((dep_frm r hid).map Real.exp).condE_mul,
    condE_exp_eq (h.smallBag i _) (h.abs_hRaw_le' i d), ← Real.exp_add]
  congr 3
  exact h.fixed.eq_r i d x

theorem red_pos {i d : T.I} (hid : T.Adj i d) (x : V → Fin k) : 0 < red E P a r i d x := by
  rw [h.red_eq hid]; exact Real.exp_pos _

/-- **The high-order part of the logarithm of the reduced marginal** is the sum of the messages
through the two sides of the tree edge. -/
theorem pstar_log_red {i d : T.I} (hid : T.Adj i d) (x : V → Fin k) :
    pstar (T.bag i ∩ T.bag d) (fun y => Real.log (red E P a r i d y)) x
      = frm r i d x + frm r d i x := by
  have e : (fun y => Real.log (red E P a r i d y)) = fun y => frm r i d y
      + (condE (T.bag i ∩ T.bag d) (hRaw a r i d) y + r i d y) := by
    funext y; rw [h.red_eq hid, Real.log_exp]
  have h1 : pstar (T.bag i ∩ T.bag d) (frm r i d) x = frm r i d x := by
    unfold frm msg
    rw [pstar_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hw' := (Finset.mem_filter.mp hw).2
    rw [pstar_pstar, Finset.inter_eq_right.mpr (inter_subset_of_nxt hid hw'.1 hw'.2)]
  have h2 : pstar (T.bag i ∩ T.bag d) (ufld (T.bag i) (a i)) x = 0 := by
    unfold ufld
    rw [pstar_sum]
    exact Finset.sum_eq_zero fun v _ =>
      pstar_of_dep_singleton (dep_coord (Finset.mem_singleton_self v) (a i v)) _ _
  rw [e, pstar_add, pstar_add, h1, pstar_condE, Finset.inter_self, frm_eq r hid]
  unfold hRaw
  rw [pstar_add, h2]; ring

/-- **Calibration on the whole cube.** -/
theorem calibration {i d : T.I} (hid : T.Adj i d) (x : V → Fin k) :
    red E P a r i d x / Zb E P a r i = red E P a r d i x / Zb E P a r d := by
  have hS : T.bag d ∩ T.bag i = T.bag i ∩ T.bag d := Finset.inter_comm _ _
  set S := T.bag i ∩ T.bag d with hSdef
  have hZi := h.Zb_pos i
  have hZd := h.Zb_pos d
  -- the logarithms differ by a unary function
  have hdepi : Dep S fun y => Real.log (red E P a r i d y) := (dep_red i d).map Real.log
  have hdepd : Dep S fun y => Real.log (red E P a r d i y) := by
    rw [← hS]; exact (dep_red d i).map Real.log
  have hpi := h.pstar_log_red hid
  have hpd := h.pstar_log_red hid.symm
  rw [hS] at hpd
  rw [← hSdef] at hpi
  have hun := (hdepi.unary_sub_pstar.sub hdepd.unary_sub_pstar).add
    (unary_const (Real.log (Zb E P a r d) - Real.log (Zb E P a r i)))
  obtain ⟨c, α, -, hα⟩ := hun
  -- the marginals against functions of one coordinate
  have marg : ∀ j e : T.I, T.bag j ∩ T.bag e = S → ∀ (v : V) (u : Fin k → ℝ),
      𝔼 y, edgeProd (inE E S) P y * (red E P a r j e y / Zb E P a r j) * u (y v)
        = 𝔼 t, u t := by
    intro j e hje v u
    have hZ := h.Zb_pos j
    have h1 : ∀ y, edgeProd (inE E S) P y * (red E P a r j e y / Zb E P a r j) * u (y v)
        = (Zb E P a r j)⁻¹ * (edgeProd (inE E S) P y * red E P a r j e y * u (y v)) := by
      intro y; ring
    simp only [h1]
    rw [← Finset.mul_expect]
    have h2 : 𝔼 y, edgeProd (inE E S) P y * red E P a r j e y * u (y v)
        = Zb E P a r j * 𝔼 t, u t := by
      by_cases hv : v ∈ S
      · have := expect_dens_sep (E := E) (P := P) (a := a) (r := r) j e
          (g := fun y => u (y v)) (by rw [hje]; exact dep_coord hv u)
        rw [hje] at this
        rw [← this]; exact h.expect_dens_coord j v u
      · have hd : Dep S fun y => edgeProd (inE E S) P y * red E P a r j e y :=
          (dep_inE E S P).mul (by rw [← hje]; exact dep_red j e)
        rw [hd.expect_mul_coord hv u]
        have := expect_dens_sep (E := E) (P := P) (a := a) (r := r) j e
          (g := fun _ => 1) (dep_const _ _)
        simp only [mul_one, hje] at this
        rw [← this, Zb]
    rw [h2, inv_mul_cancel_left₀ hZ.ne']
  have hcard : Fintype.card (V → Fin k) ≠ 0 := Fintype.card_ne_zero
  have toSum : ∀ φ ψ : (V → Fin k) → ℝ, 𝔼 y, φ y = 𝔼 y, ψ y → ∑ y, φ y = ∑ y, ψ y := by
    intro φ ψ hφ
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card] at hφ
    exact (div_left_inj' (by exact_mod_cast hcard)).mp hφ
  have hadm : ∀ e ∈ inE E S, Adm k (P e) := fun e he => h.adm e (mem_inE.mp he).1
  have hcardS : 6 * (inE E S).card < k := by
    have h1 : (inE E S).card ≤ b ^ 2 := card_inE_le
      ((Finset.card_le_card Finset.inter_subset_left).trans (h.bdd.card_bag i))
    have h2 := h.large.k_m
    clear * - h1 h2
    omega
  have hext := commonExtension_edgeProd hadm (fun e he => h.ne e (mem_inE.mp he).1) hcardS
  have hpos : ∃ y, 0 < edgeProd (inE E S) P y := by
    rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
    · refine ⟨fun v => (hV.false v).elim, ?_⟩
      rw [edgeProd, Finset.prod_eq_one fun e _ => (hV.false e.1).elim]
      exact one_pos
    · obtain ⟨y, -, hy, -⟩ := hext v 0 0
      exact ⟨y, hy⟩
  have key := reduced_marginal_unique (edgeProd (inE E S) P)
    (fun y => red E P a r i d y / Zb E P a r i) (fun y => red E P a r d i y / Zb E P a r d)
    (edgeProd_nonneg hadm) (fun y => div_pos (h.red_pos hid y) hZi)
    (fun y => div_pos (h.red_pos hid.symm y) hZd) hext hpos ?_ ?_ c α ?_
  · exact congrFun key x
  · refine toSum _ _ ?_
    rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
    · have h1 := expect_dens_sep (E := E) (P := P) (a := a) (r := r) i d
        (g := fun _ => 1) (dep_const _ _)
      have h2 := expect_dens_sep (E := E) (P := P) (a := a) (r := r) d i
        (g := fun _ => 1) (dep_const _ _)
      simp only [mul_one, hS] at h1 h2
      simp only [← mul_div_assoc, ← Finset.expect_div]
      rw [← hSdef] at h1
      rw [← h1, ← h2]
      change Zb E P a r i / _ = Zb E P a r d / _
      rw [div_self hZi.ne', div_self hZd.ne']
    · have h1 := marg i d rfl v fun _ => 1
      have h2 := marg d i hS v fun _ => 1
      simp only [mul_one] at h1 h2
      rw [h1, h2]
  · intro v u
    exact toSum _ _ ((marg i d rfl v u).trans (marg d i hS v u).symm)
  · intro y
    rw [Real.log_div (h.red_pos hid y).ne' hZi.ne', Real.log_div (h.red_pos hid.symm y).ne' hZd.ne']
    have h1 := hα y
    dsimp only at h1
    rw [hpi, hpd] at h1
    change _ = c + ∑ v, α v (y v) at h1
    linarith

end Sys

end Outerplanar.Wecc.Dichotomy
