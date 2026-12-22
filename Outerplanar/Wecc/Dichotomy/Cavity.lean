/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Conditional
import Outerplanar.Wecc.Dichotomy.Strip

/-!
# The edge estimate on tree decompositions of bounded pair multiplicity

* `Sys.unary_log_mu`: the messages cancel in the logarithm of the global weight, which is a
  constant plus centred fields. Every message arriving at a bag arrives through exactly one tree
  edge (`sum_msg_eq`).
* `Sys.expect_global`: the stripping identity for the whole tree.
* `edgeEstimate_of_treeDec`: **the edge estimate (7)**. If `G` has a tree decomposition with bags of
  at most `b` vertices such that every pair of distinct vertices lies in at most `p` bags, and
  `(cC b p)² ≤ k`, then `EdgeEstimate E k (cC b p)` holds for every orientation `E` of the edges.
* `wecc_of_treeDec`: such a graph is weighted `k`-ECC once
  `(21504 (6 b² + 1) (8 b³ p + 4 b + 1))² ≤ k`. The threshold depends on `b` and `p` only.

These statements are unconditional for a graph given with such a decomposition. The existence of
decompositions for graphs without a `K₂,ₜ` minor (§2 of the note) is not proved here.

## Provenance

`Outerplanar/Wecc/MinorDichotomy.md`, §3.4, refereed in
`ai_research_notes/REFEREE_MINOR_DICHOTOMY.md`. Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k]

variable {G : SimpleGraph V} {T : TreeDec G} {E : Finset (V × V)}
  {P P' : V × V → Fin k → Fin k → ℝ} {b p : ℕ} {a : T.I → V → Fin k → ℝ}
  {r : T.I → T.I → (V → Fin k) → ℝ}

/-! ### Cancellation of the messages -/

theorem frm_eq_zero (r : T.I → T.I → (V → Fin k) → ℝ) {i d : T.I} (h : ¬ T.Adj i d)
    (x : V → Fin k) : frm r i d x = 0 := by
  rw [frm, msg, Finset.filter_eq_empty_iff.mpr, Finset.sum_empty]
  rintro w - ⟨hw, rfl⟩
  exact h (TreeDec.adj_nxt hw)

/-- The messages arriving at all bags, sorted by the tree edges through which they arrive. -/
theorem sum_msg_eq (r : T.I → T.I → (V → Fin k) → ℝ) (x : V → Fin k) :
    ∑ i, msg T (univ.erase i) r i x
      = ∑ c ∈ univ.erase T.root, (frm r c (T.par c) x + frm r (T.par c) c x) := by
  have h1 : ∀ i, msg T (univ.erase i) r i x = ∑ d, frm r i d x := by
    intro i
    rw [msg, ← Finset.sum_fiberwise (univ.erase i) (T.nxt i)]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr ?_ fun _ _ => rfl
    ext w; simp
  have h2 : ∀ i d, frm r i d x = (if i ≠ T.root ∧ T.par i = d then frm r i d x else 0)
      + if d ≠ T.root ∧ T.par d = i then frm r i d x else 0 := by
    intro i d
    by_cases h3 : i ≠ T.root ∧ T.par i = d
    · have h4 : ¬ (d ≠ T.root ∧ T.par d = i) := by
        rintro ⟨-, h5⟩
        rw [← h3.2] at h5
        exact TreeDec.par_par_ne h3.1 h5
      rw [ite_eq_left h3, ite_eq_right h4, add_zero]
    · by_cases h4 : d ≠ T.root ∧ T.par d = i
      · rw [ite_eq_right h3, ite_eq_left h4, zero_add]
      · rw [ite_eq_right h3, ite_eq_right h4, add_zero]
        exact frm_eq_zero r (fun h => h.elim h3 h4) x
  have h3 : ∑ i, ∑ d, (if i ≠ T.root ∧ T.par i = d then frm r i d x else 0)
      = ∑ c ∈ univ.erase T.root, frm r c (T.par c) x := by
    rw [← Finset.filter_ne', Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ite_and]
    split_ifs
    · rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    · exact Finset.sum_const_zero
  have h4 : ∑ i, ∑ d, (if d ≠ T.root ∧ T.par d = i then frm r i d x else 0)
      = ∑ c ∈ univ.erase T.root, frm r (T.par c) c x := by
    rw [Finset.sum_comm, ← Finset.filter_ne', Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [ite_and]
    split_ifs
    · rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    · exact Finset.sum_const_zero
  rw [Finset.sum_add_distrib, ← h3, ← h4, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h1, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun d _ => h2 i d

theorem unary_ufld (s : Finset V) (α : V → Fin k → ℝ) : Unary (ufld s α) :=
  Unary.sum fun v _ => unary_of_dep_singleton (dep_coord (Finset.mem_singleton_self v) (α v))

theorem inJ_univ (hO : Orients G E) : inJ T E univ = E := by
  refine Finset.filter_true_of_mem fun e he => ?_
  obtain ⟨i, hi⟩ := T.cover e.1 e.2 ((hO.adj _ _).mpr (Or.inl he))
  exact ⟨i, Finset.mem_univ _, hi⟩

namespace Sys

variable (h : Sys T E P b p a r)
include h

/-- **Global cancellation**: the logarithm of the global weight is unary. -/
theorem unary_log_mu : Unary fun x => Real.log (mu E P a r univ x) := by
  have e : (fun x => Real.log (mu E P a r univ x)) = fun x =>
      (∑ i, (ufld (T.bag i) (a i) x - Real.log (Zb E P a r i)))
        - ∑ c ∈ univ.erase T.root, ((Real.log (red E P a r c (T.par c) x)
          - pstar (T.bag c ∩ T.bag (T.par c))
            (fun y => Real.log (red E P a r c (T.par c) y)) x)
          - Real.log (Zb E P a r c)) := by
    funext x
    have h1 : ∀ i, Real.log (wt E P a r i x)
        = (ufld (T.bag i) (a i) x - Real.log (Zb E P a r i)) + msg T (univ.erase i) r i x := by
      intro i
      rw [wt, Real.log_div (Real.exp_pos _).ne' (h.Zb_pos i).ne', Real.log_exp, expo]; ring
    have h2 : ∀ c ∈ univ.erase T.root, Real.log (sepW E P a r c x)
        = ((Real.log (red E P a r c (T.par c) x)
          - pstar (T.bag c ∩ T.bag (T.par c))
            (fun y => Real.log (red E P a r c (T.par c) y)) x)
          - Real.log (Zb E P a r c)) + (frm r c (T.par c) x + frm r (T.par c) c x) := by
      intro c hc
      have hadj : T.Adj c (T.par c) := Or.inl ⟨Finset.ne_of_mem_erase hc, rfl⟩
      rw [sepW, Real.log_div (h.red_pos hadj x).ne' (h.Zb_pos c).ne', h.pstar_log_red hadj]
      ring
    rw [mu, Real.log_div (Finset.prod_pos fun j _ => h.wt_pos j x).ne'
      (Finset.prod_pos fun c hc => h.sepW_pos (Finset.ne_of_mem_erase hc) x).ne',
      Real.log_prod fun j _ => (h.wt_pos j x).ne',
      Real.log_prod fun c hc => (h.sepW_pos (Finset.ne_of_mem_erase hc) x).ne',
      Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_congr rfl h2,
      Finset.sum_add_distrib, Finset.sum_add_distrib, sum_msg_eq]
    ring
  rw [e]
  refine (Unary.sum fun i _ => (unary_ufld _ _).sub (unary_const _)).sub
    (Unary.sum fun c _ => Unary.sub ?_ (unary_const _))
  exact ((dep_red c (T.par c)).map Real.log).unary_sub_pstar

/-- The stripping identity for the whole tree, with the global fields. -/
theorem expect_global (hO : Orients G E) {c : ℝ} {α : V → Fin k → ℝ}
    (hα : ∀ x, Real.log (mu E P a r univ x) = c + field α x) (i : T.I)
    (hP' : ∀ e ∈ E, ¬ (e.1 ∈ T.bag i ∧ e.2 ∈ T.bag i) → P' e = P e)
    {g : (V → Fin k) → ℝ} (hg : Dep (T.bag i) g) :
    𝔼 x, Real.exp (field α x) * edgeProd E P' x * g x
      = Real.exp (-c) * 𝔼 x, wt E P a r i x * edgeProd (inE E (T.bag i)) P' x * g x := by
  rw [← h.strip univ TreeDec.closed_univ i (Finset.mem_univ i) P' hP' g hg, inJ_univ hO,
    Finset.mul_expect]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [← Real.exp_log (h.mu_pos univ x), hα, Real.exp_add, Real.exp_neg]
  have := (Real.exp_pos c).ne'
  field_simp

theorem expect_wt (i : T.I) (g : (V → Fin k) → ℝ) :
    𝔼 x, wt E P a r i x * edgeProd (inE E (T.bag i)) P x * g x
      = (Zb E P a r i)⁻¹ * 𝔼 x, dens E P a r i x * g x := by
  rw [Finset.mul_expect]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [wt, dens]; ring

/-- The fields of the global weight are balanced. -/
theorem balanced (hO : Orients G E) {c : ℝ} {α : V → Fin k → ℝ} (hα0 : ∀ v, ∑ t, α v t = 0)
    (hα : ∀ x, Real.log (mu E P a r univ x) = c + field α x) :
    Zf E P α = Real.exp (-c) ∧ Balanced E P α := by
  have hZ : Zf E P α = Real.exp (-c) := by
    have h1 := h.expect_global hO hα T.root (P' := P) (fun _ _ _ => rfl) (g := fun _ => 1)
      (dep_const _ _)
    rw [h.expect_wt] at h1
    simp only [mul_one] at h1
    have h2 : 𝔼 x, dens E P a r T.root x = Zb E P a r T.root := rfl
    rw [h2, inv_mul_cancel₀ (h.Zb_pos T.root).ne', mul_one] at h1
    exact h1
  refine ⟨hZ, hα0, by rw [hZ]; exact Real.exp_pos _, fun v u => ?_⟩
  by_cases hv : ∃ i, v ∈ T.bag i
  · obtain ⟨i, hi⟩ := hv
    have h1 := h.expect_global hO hα i (P' := P) (fun _ _ _ => rfl) (g := fun x => u (x v))
      (dep_coord hi u)
    rw [h.expect_wt, h.expect_dens_coord i v u, inv_mul_cancel_left₀ (h.Zb_pos i).ne'] at h1
    rw [hZ]; exact h1
  · -- a vertex in no bag
    have hdep : Dep (univ.biUnion T.bag) (gibbs E P α) := by
      have e : gibbs E P α = fun x => Real.exp (-c)
          * (mu E P a r univ x * edgeProd (inJ T E univ) P x) := by
        funext x
        rw [gibbs, inJ_univ hO, ← Real.exp_log (h.mu_pos univ x), hα, Real.exp_add, Real.exp_neg]
        have := (Real.exp_pos c).ne'
        field_simp
      rw [e]
      exact (dep_const _ _).mul ((dep_mu univ).mul (dep_inJ univ P))
    refine hdep.expect_mul_coord (fun h' => hv ?_) u
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp h'
    exact ⟨i, hi⟩

/-- The cavity of a bag at two pinned vertices is close to one. -/
theorem abs_cavity_sub_one_le (i : T.I) (S : Finset V) (x : V → Fin k) :
    |condE S (fun y => edgeProd (outE E (T.bag i) S) P y * wt E P a r i y) x - 1|
      ≤ cC b p / k := by
  have hk := k_pos (k := k)
  have e : condE S (fun y => edgeProd (outE E (T.bag i) S) P y * wt E P a r i y) x
      = Real.exp ((condE S (expo a r i) x + lg S (outE E (T.bag i) S) P (expo a r i) x)
        - (condE ∅ (expo a r i) 0 + lg ∅ (outE E (T.bag i) ∅) P (expo a r i) 0)) := by
    have e1 : (fun y => edgeProd (outE E (T.bag i) S) P y * wt E P a r i y)
        = fun y => (Zb E P a r i)⁻¹
          * (edgeProd (outE E (T.bag i) S) P y * Real.exp (expo a r i y)) := by
      funext y; rw [wt]; ring
    rw [e1, condE_const_mul, condE_exp_eq (h.smallBag i S) (h.abs_expo_le i), h.Zb_eq,
      Real.exp_sub]
    ring
  rw [e]
  set θ := (condE S (expo a r i) x + lg S (outE E (T.bag i) S) P (expo a r i) x)
        - (condE ∅ (expo a r i) 0 + lg ∅ (outE E (T.bag i) ∅) P (expo a r i) 0) with hθ
  have h1 := abs_condE_le_of_bound (h.abs_expo_le i) S x
  have h2 := abs_condE_le_of_bound (h.abs_expo_le i) ∅ 0
  have h3 := abs_lg_le (h.smallBag i S) (h.abs_expo_le i) x
  have h4 := abs_lg_le (h.smallBag i ∅) (h.abs_expo_le i) 0
  have h5 : |θ| ≤ cA b p / k + 2 * (8 * (6 * ((b ^ 2 : ℕ) : ℝ) + 1) / k) := by
    refine (abs_sub _ _).trans ?_
    have h6 := abs_add_le (condE S (expo a r i) x) (lg S (outE E (T.bag i) S) P (expo a r i) x)
    have h7 := abs_add_le (condE ∅ (expo a r i) 0) (lg ∅ (outE E (T.bag i) ∅) P (expo a r i) 0)
    linarith
  have h6 : 2 * (cA b p / k + 2 * (8 * (6 * ((b ^ 2 : ℕ) : ℝ) + 1) / k)) ≤ cC b p / k := by
    have : 2 * (cA b p / k + 2 * (8 * (6 * ((b ^ 2 : ℕ) : ℝ) + 1) / k))
        = (2 * cA b p + 32 * (6 * (b : ℝ) ^ 2 + 1)) / k := by push_cast; ring
    rw [this, cC]
    apply div_le_div_of_nonneg_right _ hk.le
    have := cA_nonneg b p
    have : (0 : ℝ) ≤ (b : ℝ) ^ 2 := by positivity
    linarith
  have h7 : cC b p / k ≤ 1 := (div_le_one hk).mpr h.large.k_C
  exact (Real.abs_exp_sub_one_le (by linarith)).trans (by linarith)

/-- **The cavity bound** at an edge inside the bag `i`. -/
theorem cavityBound (hO : Orients G E) {c : ℝ} {α : V → Fin k → ℝ}
    (hα0 : ∀ v, ∑ t, α v t = 0)
    (hα : ∀ x, Real.log (mu E P a r univ x) = c + field α x) {e : V × V} (he : e ∈ E) {i : T.I}
    (h1 : e.1 ∈ T.bag i) (h2 : e.2 ∈ T.bag i) : CavityBound E P α e (cC b p / k) := by
  have hne := h.ne e he
  set S : Finset V := {e.1, e.2} with hS
  have hSB : S ⊆ T.bag i := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact h1
    · rw [Finset.mem_singleton.mp hv]; exact h2
  set K := condE S fun y => edgeProd (outE E (T.bag i) S) P y * wt E P a r i y with hK
  have hKdep : Dep S K := dep_condE _ _
  have hinS : inE E S = {e} := by
    ext f
    rw [mem_inE, Finset.mem_singleton]
    constructor
    · rintro ⟨hf, h3, h4⟩
      have hfne := h.ne f hf
      rw [hS, Finset.mem_insert, Finset.mem_singleton] at h3 h4
      rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4
      · exact absurd (h3.trans h4.symm) hfne
      · exact Prod.ext h3 h4
      · refine absurd ?_ (hO.asymm e.1 e.2 he)
        rwa [← h3, ← h4]
      · exact absurd (h3.trans h4.symm) hfne
    · rintro rfl
      exact ⟨he, Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  refine ⟨fun s t => K (Function.update (fun _ => t) e.1 s),
    fun s t => h.abs_cavity_sub_one_le i S _, fun U => ?_⟩
  have hKx : ∀ x : V → Fin k, K (Function.update (fun _ => x e.2) e.1 (x e.1)) = K x := by
    intro x
    refine hKdep _ _ fun v hv => ?_
    rcases Finset.mem_insert.mp hv with rfl | hv
    · rw [Function.update_self]
    · rw [Finset.mem_singleton.mp hv, Function.update_of_ne hne.symm]
  have hU : ∀ f ∈ E, ¬ (f.1 ∈ T.bag i ∧ f.2 ∈ T.bag i) → Function.update P e U f = P f := by
    intro f _ hf
    refine Function.update_of_ne ?_ _ _
    rintro rfl
    exact hf ⟨h1, h2⟩
  have hg := h.expect_global hO hα i hU (g := fun _ => 1) (dep_const _ _)
  simp only [mul_one] at hg
  have e1 : ∀ x : V → Fin k, Real.exp (field α x) * U (x e.1) (x e.2) * edgeProd (E.erase e) P x
      = Real.exp (field α x) * edgeProd E (Function.update P e U) x := by
    intro x
    rw [edgeProd_erase he, Function.update_self, mul_assoc,
      edgeProd_congr fun f hf => Function.update_of_ne (Finset.ne_of_mem_erase hf) U P]
  have e2 : ∀ x : V → Fin k,
      wt E P a r i x * edgeProd (inE E (T.bag i)) (Function.update P e U) x
        = U (x e.1) (x e.2) * (edgeProd (outE E (T.bag i) S) P x * wt E P a r i x) := by
    intro x
    have h3 : ∀ f ∈ outE E (T.bag i) S, Function.update P e U f = P f := by
      intro f hf
      refine Function.update_of_ne ?_ _ _
      rintro rfl
      exact (mem_outE.mp hf).2 (mem_inE.mp (hinS ▸ Finset.mem_singleton_self f)).2
    rw [edgeProd_split hSB, hinS, edgeProd_congr h3, edgeProd, Finset.prod_singleton,
      Function.update_self]
    ring
  have hUdep : Dep S fun x : V → Fin k => U (x e.1) (x e.2) := fun x y hxy => by
    dsimp only
    rw [hxy e.1 (Finset.mem_insert_self _ _),
      hxy e.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
  simp only [e1]
  rw [hg, (h.balanced hO hα0 hα).1]
  simp only [e2]
  rw [hUdep.expect_mul, avg₂, ← expect_coord₂ (V := V) hne
    fun s t => U s t * K (Function.update (fun _ => t) e.1 s)]
  simp only [hKx]
  rfl

end Sys

/-! ### The main theorems -/

/-- **The edge estimate (7)** for a graph with a tree decomposition with bags of at most `b`
vertices in which every pair of distinct vertices lies in at most `p` bags. -/
theorem edgeEstimate_of_treeDec (hO : Orients G E) (T : TreeDec G) (hT : T.Bounded b p)
    (hk : cC b p ^ 2 ≤ k) : EdgeEstimate E k (cC b p) := by
  intro P hP e he
  have hL := large_of_le hk
  obtain ⟨a, r, hF⟩ := exists_fixed hT hP (fun e he => hO.ne he) hL
  have h : Sys T E P b p a r := ⟨hT, hP, fun e he => hO.ne he, hL, hF⟩
  obtain ⟨c, α, hα0, hα⟩ := h.unary_log_mu
  obtain ⟨i, h1, h2⟩ := T.cover e.1 e.2 ((hO.adj _ _).mpr (Or.inl he))
  exact ⟨α, (h.balanced hO hα0 hα).2, h.cavityBound hO hα0 hα he h1 h2⟩

omit [NeZero k] in
/-- **Weighted `k`-ECC from a tree decomposition of bounded bag size and pair multiplicity**, for
all `k` beyond an explicit threshold depending on the two bounds only. -/
theorem wecc_of_treeDec [DecidableRel G.Adj] (T : TreeDec G) (hT : T.Bounded b p)
    (hk : (21504 * (6 * b ^ 2 + 1) * (8 * b ^ 3 * p + 4 * b + 1)) ^ 2 ≤ k) : WECC G k := by
  have : NeZero k := ⟨by
    have : 0 < (21504 * (6 * b ^ 2 + 1) * (8 * b ^ 3 * p + 4 * b + 1)) ^ 2 := by positivity
    omega⟩
  have hC := cC_ge b p
  have hk' : (336 * cC b p) ^ 2 ≤ k := by
    have e : 336 * cC b p
        = ((21504 * (6 * b ^ 2 + 1) * (8 * b ^ 3 * p + 4 * b + 1) : ℕ) : ℝ) := by
      rw [cC, cA, cR]; push_cast; ring
    rw [e]; exact_mod_cast hk
  refine wecc_of_forall_edgeEstimate (C := cC b p) (by linarith) hk' fun E hO =>
    edgeEstimate_of_treeDec hO T hT (le_trans ?_ hk')
  exact pow_le_pow_left₀ (by linarith) (by linarith) 2

/-- **Sanity check**: the hypotheses hold for every finite graph, with a single bag. -/
example [DecidableRel G.Adj] {k : ℕ}
    (hk : (21504 * (6 * Fintype.card V ^ 2 + 1)
      * (8 * Fintype.card V ^ 3 * 1 + 4 * Fintype.card V + 1)) ^ 2 ≤ k) : WECC G k :=
  wecc_of_treeDec (TreeDec.single G) (TreeDec.single_bounded G) hk

end Outerplanar.Wecc.Dichotomy

#print axioms Outerplanar.Wecc.Dichotomy.edgeEstimate_of_treeDec
#print axioms Outerplanar.Wecc.Dichotomy.wecc_of_treeDec
