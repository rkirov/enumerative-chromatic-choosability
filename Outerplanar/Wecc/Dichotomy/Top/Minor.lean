/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Top.Layers
import Outerplanar.Wecc.Dichotomy.Top.Main
import Outerplanar.Wecc.Dichotomy.Top.Mark

/-!
# Ordinary minors: a threshold of order `t log t`

* `edgeEstimate_of_not_minor`: for graphs without a `K₂,ₜ` **minor** the edge estimate holds with the constant
  `minC t = 200000 * (3 * t + 2)` as soon as `k ≥ 500 * minC t`, which is linear in `t`;
* `wecc_of_not_minor_log`: such graphs are weighted `k`-ECC if `197 * minC t * (1 + log k) ≤ k`;
* `wecc_of_not_minor_explicit`: in particular for all `k ≥ 10 ^ 10 * (t + 1) * (1 + log (t + 1))`.

For topological minors a threshold of this order is impossible (`exists_not_eccAt_of_log` in
`Ordered.lean`).

The vertices are averaged out along the order of `Layers.lean`. Besides the pair weights of `State` we
control the change of the interaction when **all** labels in a set `T` of remaining vertices change
(`Marked`). The bound is the pair recursion in the contraction of `T`, whose value is at most `8 z t`.
This replaces the sum over all remaining vertices in `Quadratic.lean`, and saves a factor `t`.

## Provenance

`Outerplanar/Wecc/ConnectedBoundary.md` (Codex). Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k] {G : SimpleGraph V} {t q : ℕ}
  {E : Finset (V × V)} {P : V × V → Fin k → Fin k → ℝ} {a : V → Fin k → ℝ}
  {F : (V → Fin k) → ℝ} {S : Finset V} {m : List V} {y : V}

/-! ### The interaction and the marked weight -/

/-- The interaction at `u` is bounded by the single weight for a change of all other labels. -/
theorem abs_inter_le_mark (hF : Dep S F) (u : V) {β : ℝ}
    (h : ∀ τ₀ τ₁, wt₁ (arr 8 ∅ (dl (S.erase u) τ₀ τ₁ F)) u / 8 ≤ β) (x : V → Fin k) :
    |inter u F x| ≤ β := by
  set T := S.erase u with hT
  have huT : u ∉ T := notMem_erase u S
  -- one rectangular difference
  have h1 : ∀ (x' : V → Fin k) (c : Fin k),
      |F x - F (Function.update x u c)
        - (F (Function.update x' u (x u)) - F (Function.update x' u c))| ≤ β := by
    intro x' c
    set g := dl T x' x F with hg
    have hpx : ∀ c, pin T x (Function.update x u c) = Function.update x u c := fun c => by
      rw [pin_update huT]; congr 1; exact piecewise_same T x
    have hpx' : ∀ c, F (pin T x' (Function.update x u c)) = F (Function.update x' u c) := fun c => by
      refine hF _ _ fun v hv => ?_
      rw [pin_update huT]
      by_cases hvu : v = u
      · subst hvu; simp
      · rw [Function.update_of_ne hvu, Function.update_of_ne hvu]
        exact piecewise_eq_of_mem _ _ _ (mem_erase.mpr ⟨hvu, hv⟩)
    have hgc : ∀ c, g (Function.update x u c)
        = F (Function.update x u c) - F (Function.update x' u c) := fun c => by
      rw [hg, dl, hpx, hpx']
    have hgx := hgc (x u)
    rw [Function.update_eq_self] at hgx
    have e1 : dif {u} g x (fun _ => c) = F x - F (Function.update x u c)
        - (F (Function.update x' u (x u)) - F (Function.update x' u c)) := by
      have := dif_insert (notMem_empty u) g x fun _ => c
      rw [insert_empty_eq, dif_empty, dif_empty, hgx, hgc] at this
      rw [this]; ring
    rw [← e1]
    let w : V × Bool → Fin k := fun e => if e.2 = true then c else x u
    have h2 : |dif {u} g x fun _ => c| ≤ mx ∅ {u} g w := by
      refine abs_dif_le_mx (fun v hv => ?_) fun v _ => by simp [w]
      rw [union_empty, mem_singleton] at hv
      simp [w, hv]
    have h3 : mx ∅ {u} g w ≤ nm ∅ {u} g := by
      have hd : Dep (blk (some u)) (mx ∅ {u} g) := (dep_mx ∅ {u} g).mono fun e he => by
        rw [mem_blk]
        rcases mem_keep.mp he with h | h
        · rw [mem_singleton.mp h]
        · exact absurd h.1 (notMem_empty _)
      have := condE_blk_le (R := ∅) (B := {u}) (f := g) (some u) w
      rwa [hd.condE_eq] at this
    have h4 : arr 8 ∅ g {u} ≤ wt₁ (arr 8 ∅ g) u := by
      refine le_trans (le_of_eq ?_) (single_le_sum (f := fun B => arr 8 ∅ g B * memb u B)
        (fun B _ => mul_nonneg (arr_nonneg _ _ _) (memb_nonneg _ _)) (mem_univ {u}))
      simp [memb]
    rw [arr_empty_left, card_singleton, pow_one, Nat.cast_ofNat] at h4
    linarith [h x' x]
  -- the interaction is an average of them
  have h5 : inter u F x = 𝔼 x', 𝔼 c, (F x - F (Function.update x u c)
      - (F (Function.update x' u (x u)) - F (Function.update x' u c))) := by
    simp only [expect_sub_distrib, Fintype.expect_const]
    rw [inter, eu, una, ← expect_update u F]
  rw [h5]
  refine (abs_expect_le _ _).trans ((expect_le_expect fun x' _ => (abs_expect_le _ _).trans
    (expect_le_expect fun c _ => h1 x' c)).trans (le_of_eq ?_))
  simp only [Fintype.expect_const]

/-- For two coordinates the interaction is symmetric. -/
theorem inter_swap {x y : V} (hxy : x ≠ y) (hF : Dep {x, y} F) (z : V → Fin k) :
    inter y F z = inter x F z := by
  have key : ∀ {x y : V}, x ≠ y → Dep {x, y} F →
      inter x F z = F z - (𝔼 z, F z) - una F x (z x) - una F y (z y) := by
    intro x y hxy hF
    have ex : ({x, y} : Finset V).erase x = {y} := by
      rw [erase_insert_eq_erase, erase_eq_of_notMem (by simpa using hxy)]
    have h2 := (ex ▸ hF.eu (u := x) : Dep {y} (eu x F)).eq_una z
    rw [expect_eu, una_eu hxy.symm] at h2
    rw [inter, h2]; ring
  rw [key hxy hF, key hxy.symm (pair_comm x y ▸ hF)]; ring

/-! ### The second invariant -/

/-- The single weights for a change of all labels in a set `T` of remaining vertices containing `y`, against
the pair recursion in the contraction of `T` to `y`. -/
def Marked (G : SimpleGraph V) (y : V) (m : List V) (F : (V → Fin k) → ℝ) : Prop :=
  ∀ T : Finset V, y ∈ T → T ⊆ rest m → ∀ τ₀ τ₁, ∀ i ∈ rest m, i ∉ T →
    wt₁ (arr 8 ∅ (dl T τ₀ τ₁ F)) i / 8
      ≤ R (ctr G T y) (Quadratic.step k) univ m i y - adjR (ctr G T y) i y

theorem marked_init (G : SimpleGraph V) (y : V) (a : V → Fin k → ℝ) : Marked G y [] (field a) := by
  intro T _ _ τ₀ τ₁ i _ _
  have h : dl T τ₀ τ₁ (field a)
      = fun _ => ∑ v, if v ∈ T then a v (τ₁ v) - a v (τ₀ v) else 0 := by
    funext x
    rw [dl, field, field, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ T
    · simp [pin, hv]
    · rw [pin_of_notMem hv, pin_of_notMem hv, ite_eq_right hv, sub_self]
  rw [h, wt₁_arr_const, R, sub_self, zero_div]

/-- The invariant is preserved. -/
theorem Marked.cons {D γ b : ℝ} {u : V} (hM : Marked G y m F) (H : State G E P a m F D γ)
    (hu : u ∈ rest m)
    (hS : Site u F (mat E P u) (nbIn G (rest m) u) (den (una F) u) q b) :
    Marked G y (u :: m) (nxt u F (mat E P u) (nbIn G (rest m) u)) := by
  intro T hy hT τ₀ τ₁ i hi hiT
  rw [rest_cons] at hT hi
  obtain ⟨hiu, hi⟩ := mem_erase.mp hi
  have huT : u ∉ T := fun h => notMem_erase u _ (hT h)
  have hTm : T ⊆ rest m := hT.trans (erase_subset _ _)
  have hm : ∀ w ∈ m, w ∉ T := fun w hw h => mem_rest.mp (hTm h) hw
  have hz := Quadratic.step_nonneg k
  have h1 := hM T hy hTm τ₀ τ₁ i hi hiT
  have h2 := hM T hy hTm τ₀ τ₁ u hu huT
  have h3 := H.single_le hu hi hiu
  rw [← R_ctr hy hm huT hiT, R_comm] at h3
  have h4 := mark_update (τ₀ := τ₀) (τ₁ := τ₁) (i := i) (e := adjR (ctr G T y) u y) hS huT
    (adjR_nonneg _ _) (fun j hj hjT => by
      rw [adjR, ite_eq_left (ctr_adj_of_mem hy huT hjT (mem_nbIn.mp hj).2)])
    (Real.log (𝔼 j, Real.exp (una F u j)))
  have h5 : 0 ≤ adjR (ctr G T y) u y + wt₁ (arr 8 ∅ (dl T τ₀ τ₁ F)) u / 8 :=
    add_nonneg (adjR_nonneg _ _) (div_nonneg (wt₁_nonneg (arr_nonneg _ _) _) (by norm_num))
  have h6 := mul_le_mul h3 (show adjR (ctr G T y) u y + wt₁ (arr 8 ∅ (dl T τ₀ τ₁ F)) u / 8
      ≤ R (ctr G T y) (Quadratic.step k) univ m u y by linarith) h5
    (mul_nonneg (Quadratic.rate_nonneg k) (R_nonneg hz _ _ _ _))
  refine h4.trans ?_
  rw [R, ite_eq_left (mem_univ u)]
  have hstep : Quadratic.step k = 33 * Quadratic.rate k := rfl
  set r1 := R (ctr G T y) (Quadratic.step k) univ m i u
  set r2 := R (ctr G T y) (Quadratic.step k) univ m u y
  have h7 : Quadratic.step k * r1 * r2 = 33 * (Quadratic.rate k * r1 * r2) := by rw [hstep]; ring
  linarith

/-- **The interaction at the next vertex.** -/
theorem Marked.inter_le (hG : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G)
    (hz : Small (Quadratic.step k) t q) (hM : Marked G y m F) (hF : Dep (rest m) F) (hn : m.Nodup)
    (hc : CellList G q m) {v : V} (hv : v ∈ rest m) (hvy : v ≠ y) (hy : y ∉ m)
    (hcore : ∃ S, Core G ((rest m).erase v) S) (x : V → Fin k) :
    |inter v F x| ≤ 8 * Quadratic.step k * t := by
  obtain ⟨S, hS⟩ := hcore
  have hyT : y ∈ (rest m).erase v := mem_erase.mpr ⟨hvy.symm, mem_rest.mpr hy⟩
  have hm : ∀ w ∈ m, w ∉ (rest m).erase v := fun w hw h => mem_rest.mp (mem_of_mem_erase h) hw
  refine abs_inter_le_mark hF v (fun τ₀ τ₁ => (hM _ hyT (erase_subset _ _) τ₀ τ₁ v hv
    (notMem_erase v _)).trans ?_) x
  have := R_le (fun h => hG (isMinor_of_ctr hyT hS h)) hz hn (hc.ctr hyT hm) hvy (mem_rest.mp hv) hy
  linarith

/-! ### The elimination -/

/-- The constant of the edge estimate, linear in `t`. -/
noncomputable def minC (t : ℕ) : ℝ := 200000 * (3 * t + 2)

theorem one_le_minC (t : ℕ) : 1 ≤ minC t := by
  have h : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  unfold minC; linarith

section Numbers

variable (hk : 500 * minC t ≤ k)
include hk

theorem minC_big : 10 ^ 8 * ((3 * t + 2 : ℕ) : ℝ) ≤ k := by
  refine le_trans (le_of_eq ?_) hk
  unfold minC; push_cast; ring

theorem minC_small : Small (Quadratic.step k) t (3 * t + 2) := by
  have hk0 : (0 : ℝ) < k := k_pos
  refine ⟨Quadratic.step_nonneg k, ?_, by omega⟩
  rw [Quadratic.step_eq, ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hk0]
  have := minC_big hk
  have : (0 : ℝ) ≤ ((3 * t + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

theorem minC_qk : 48 * ((3 * t + 2 : ℕ) : ℝ) ≤ k := by
  have := minC_big hk
  have : (0 : ℝ) ≤ ((3 * t + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

theorem minC_beta : 8 * Quadratic.step k * t ≤ 1 / 128 := by
  have hk0 : (0 : ℝ) < k := k_pos
  have h1 := minC_big hk
  push_cast at h1
  have h2 : 8 * Quadratic.step k * t = 12672 * t / k := by rw [Quadratic.step_eq]; ring
  rw [h2, div_le_iff₀ hk0]
  have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  linarith

end Numbers

/-- The elimination along a layer list. -/
theorem exists_marked_state (hG : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G)
    (hk : 500 * minC t ≤ k) (hO : Orients G E) (hP : ∀ e ∈ E, Adm k (P e))
    (hP0 : ∀ e ∈ E, ∀ i j, 0 < P e i j) (ha : Balanced E P a) :
    ∀ m : List V, m.Nodup → y ∉ m → LayerList G t m →
      (∃ F, State G E P a m F (2 * m.length) m.length ∧ Marked G y m F) ∧
        ∀ v ∈ m, ∀ i, |a v i| ≤ 1 + 4 * m.length
  | [], _, _, _ => by
    refine ⟨⟨field a, ?_, marked_init G y a⟩, by simp⟩
    rw [List.length_nil, Nat.cast_zero, mul_zero]
    exact State.init ha.centred
  | v :: m, hn, hy, hl => by
    have hcl := hl.cellList hG hn hy
    obtain ⟨hvm, hn'⟩ := List.nodup_cons.mp hn
    have hy' : y ∉ m := fun h => hy (List.mem_cons_of_mem _ h)
    have hvy : v ≠ y := fun e => hy (e ▸ List.mem_cons_self)
    obtain ⟨⟨F, H, hM⟩, hB⟩ := exists_marked_state hG hk hO hP hP0 ha m hn' hy' hl.1
    have hv : v ∈ rest m := mem_rest.mpr hvm
    have hz := minC_small hk
    have hGt : ¬ HasTopK2t G t := fun h => hG h.isMinor
    obtain ⟨f1, f2⟩ := fwd_le hGt hz hn hcl
    have hq : (nbIn G (rest m) v).card ≤ 3 * t + 2 := by
      rw [rest_cons, adj_sum] at f2; exact_mod_cast f2
    have hb := hM.inter_le hG hz H.dep hn' hcl.1 hv hvy hy' (by
      rw [← rest_cons]; exact hl.head.core)
    have hout : ∑ w ∈ (rest m).erase v, pw 8 F v w + 48 / k * ((3 * t + 2 : ℕ) : ℝ) ≤ 1 / 128 := by
      have h1 : ∑ w ∈ (rest m).erase v, pw 8 F v w ≤ Quadratic.rate k
          * ∑ w ∈ (rest m).erase v, (R G (Quadratic.step k) univ m v w - adjR G v w) := by
        rw [mul_sum]
        refine sum_le_sum fun w hw => ?_
        obtain ⟨hwv, hw⟩ := mem_erase.mp hw
        exact H.pair v hv w hw hwv.symm
      rw [rest_cons] at f1
      have h2 := h1.trans (mul_le_mul_of_nonneg_left f1 (Quadratic.rate_nonneg k))
      set Q : ℝ := ((3 * t + 2 : ℕ) : ℝ) with hQ
      have hQ0 : 0 ≤ Q := Nat.cast_nonneg _
      have h3 : 8 * Quadratic.step k * Q * (t + Q) ≤ Q := by
        have h4 := mul_le_mul_of_nonneg_left hz.t_le
          (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hz.z_nonneg) hQ0)
        have h5 := mul_le_mul_of_nonneg_right hz.z_le hQ0
        linarith
      have h4 := mul_le_mul_of_nonneg_left h3 (Quadratic.rate_nonneg k)
      have h5 : Quadratic.rate k * Q ≤ 1 / 256 := by
        have hk0 : (0 : ℝ) < k := k_pos
        rw [Quadratic.rate, div_mul_eq_mul_div, div_le_iff₀ hk0]
        linarith [minC_big hk]
      have h6 : 48 / (k : ℝ) * Q = Quadratic.rate k * Q := rfl
      linarith
    obtain ⟨hden, hS⟩ := H.toSite hO hP hP0 ha hv hq (minC_qk hk) hb (minC_beta hk) hout
    refine ⟨⟨nxt v F (mat E P v) (nbIn G (rest m) v), ?_, hM.cons H hv hS⟩, ?_⟩
    · have e2 : (2 * ((v :: m).length : ℕ) : ℝ) = 2 * m.length + 2 := by
        rw [List.length_cons]; push_cast; ring
      have e3 : (((v :: m).length : ℕ) : ℝ) = m.length + 1 := by simp
      rw [e2, e3]
      exact H.elim hO hv hS
    · intro w hw i
      have hlen : (((v :: m).length : ℕ) : ℝ) = m.length + 1 := by simp
      rw [hlen]
      rcases List.mem_cons.mp hw with rfl | hw
      · have := abs_field_le ha.centred (H.drift w hv) hden i
        linarith
      · linarith [hB w hw i]

/-- The estimate for positive matrices. -/
theorem cavity_of_not_minor (hG : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G)
    (hk : 500 * minC t ≤ k) (hO : Orients G E) {e : V × V} (he : e ∈ E) :
    ∃ B γ : ℝ, 0 < γ ∧ ∀ (P : V × V → Fin k → Fin k → ℝ) (a : V → Fin k → ℝ),
      (∀ e ∈ E, Adm k (P e)) → (∀ e ∈ E, ∀ i j, 0 < P e i j) → Balanced E P a →
      (∀ v i, |a v i| ≤ B) ∧ γ ≤ Zf E P a ∧ CavityBound E P a e (minC t / k) := by
  obtain ⟨x, y⟩ := e
  have hxy : x ≠ y := hO.ne he
  obtain ⟨l, hn, hl, hlay⟩ := exists_layer_order hG ((hO.adj x y).mpr (Or.inl he))
  have hrest : rest l = {x, y} := by ext v; rw [mem_rest, hl, not_not]
  have hk0 : (0 : ℝ) < k := k_pos
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hyl : y ∉ l := fun h => (hl y).mp h (by simp)
  refine ⟨1 + 2 * (2 * l.length), Real.exp (-l.length) * Real.exp (-1), by positivity, ?_⟩
  intro P a hP hP0 ha
  obtain ⟨⟨F, H, hM⟩, hB⟩ := exists_marked_state (y := y) hG hk hO hP hP0 ha l hn hyl hlay
  have hx : x ∈ rest l := by rw [hrest]; simp
  have ex : (rest l).erase x = {y} := by
    rw [hrest, erase_insert_eq_erase, erase_eq_of_notMem (by simpa using hxy)]
  have hintx := hM.inter_le hG (minC_small hk) H.dep hn (hlay.cellList hG hn hyl) hx hxy hyl
    ⟨{y}, by rw [ex], by rw [coe_singleton]; exact isConn_singleton G y,
      fun s hs _ _ _ => by rwa [ex] at hs⟩
  refine cavity_of_state hO he hrest hP hP0 ha H.toLaw (β := 8 * Quadratic.step k * t) (q := 3 * t + 2)
    (fun v hv i => (hB v hv i).trans (by linarith)) hintx (fun z => ?_) (by omega) (minC_qk hk) ?_ ?_
  · rw [inter_swap hxy (hrest ▸ H.dep)]; exact hintx z
  · have : 4 * (2 * (2 * (8 * Quadratic.step k * (t : ℝ)) + 16 * (3 * t + 2 : ℕ) / k)
        + 8 * Quadratic.step k * t) = (253440 * t + 128 * (3 * t + 2)) / k := by
      rw [Quadratic.step_eq]; push_cast; ring
    rw [this]
    refine div_le_div_of_nonneg_right ?_ hk0.le
    unfold minC
    linarith
  · rw [div_le_div_iff₀ hk0 (by norm_num)]
    linarith

/-- **The edge estimate for graphs without a `K₂,ₜ` minor**, for `k` at least linear in `t`. -/
theorem edgeEstimate_of_not_minor (hG : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G)
    (hk : 500 * minC t ≤ k) (hO : Orients G E) : EdgeEstimate E k (minC t) :=
  edgeEstimate_of_pos fun _ he => cavity_of_not_minor hG hk hO he

/-- **Graphs without a `K₂,ₜ` minor are weighted `k`-ECC** if `197 * minC t * (1 + log k) ≤ k`. -/
theorem wecc_of_not_minor_log [DecidableRel G.Adj]
    (hG : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G)
    (hk : 197 * minC t * (1 + Real.log k) ≤ k) : WECC G k := by
  obtain ⟨E, hO⟩ := exists_orients G
  have h1 := one_le_minC t
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have h2 := Real.log_nonneg hk1
  have h3 : (197 : ℝ) ≤ k := by nlinarith
  have h4 : 2 ≤ Real.log k := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  exact wecc_of_edgeEstimate_log hO h1 hk (edgeEstimate_of_not_minor hG (by nlinarith) hO)

/-- **A threshold of order `t log t` for ordinary minors.** -/
theorem wecc_of_not_minor_explicit [DecidableRel G.Adj]
    (hG : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G)
    (hk : 10 ^ 10 * ((t : ℝ) + 1) * (1 + Real.log (t + 1)) ≤ k) : WECC G k := by
  refine wecc_of_not_minor_log hG ?_
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  set s : ℝ := (t : ℝ) + 1 with hs
  have hs1 : 1 ≤ s := by linarith
  set L := 1 + Real.log s with hL
  have hL1 : 1 ≤ L := by linarith [Real.log_nonneg hs1]
  have hs0 : 0 < s := by linarith
  have hL0 : 0 < L := by linarith
  have hk0 : (0 : ℝ) < k := k_pos
  set K := 10 ^ 10 * s * L with hK
  have hK0 : 0 < K := by positivity
  set ρ := (k : ℝ) / K with hρ
  have hρ1 : 1 ≤ ρ := (one_le_div hK0).mpr hk
  have hkρ : (k : ℝ) = 10 ^ 10 * s * L * ρ := by rw [hρ, ← hK]; field_simp
  have h1 : Real.log k = Real.log (10 ^ 10) + Real.log s + Real.log L + Real.log ρ := by
    rw [hkρ, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hL0.ne',
      Real.log_mul (by positivity) hs0.ne']
  have h2 : Real.log (10 ^ 10) ≤ 24 := by
    have e1 : Real.log (10 ^ 10) ≤ Real.log (2 ^ 34) :=
      Real.log_le_log (by norm_num) (by norm_num)
    have e2 : Real.log (2 ^ 34) = 34 * Real.log 2 := by rw [Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  have h3 := Real.log_le_sub_one_of_pos hL0
  have h4 := Real.log_le_sub_one_of_pos (show 0 < ρ by linarith)
  have h5 : 1 + Real.log k ≤ 25 * (L * ρ) := by
    have : Real.log s = L - 1 := by rw [hL]; ring
    nlinarith [mul_nonneg (sub_nonneg.mpr hL1) (sub_nonneg.mpr hρ1)]
  have h6 : minC t ≤ 600000 * s := by unfold minC; linarith
  have h7 : 0 ≤ L * ρ := by positivity
  calc 197 * minC t * (1 + Real.log k) ≤ 197 * (600000 * s) * (25 * (L * ρ)) :=
        mul_le_mul (by linarith) h5 (by
          have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
          linarith [Real.log_nonneg this]) (by positivity)
    _ ≤ k := by rw [hkρ]; nlinarith [mul_nonneg hs0.le h7]

end Outerplanar.Wecc.Dichotomy

#print axioms Outerplanar.Wecc.Dichotomy.edgeEstimate_of_not_minor
#print axioms Outerplanar.Wecc.Dichotomy.wecc_of_not_minor_log
#print axioms Outerplanar.Wecc.Dichotomy.wecc_of_not_minor_explicit
