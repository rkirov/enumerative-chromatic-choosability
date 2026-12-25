/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Top.Atom
import Outerplanar.Wecc.Dichotomy.Top.Minor

/-!
# Postponing one vertex in the elimination order

For the influence of a change far away one has to control the density at a vertex `u` under two systems. We use
the order of `Layers.lean`, and the same order with one vertex `u` left out and averaged last. `Plan` collects
what is needed at every step of all these lists: `Nice G k z t q y m v` says that `v` may be eliminated after
the list `m`.

* `exists_plan`: for graphs without a `K₂,ₜ` minor the order of `Layers.lean` is a plan.

## Provenance

Part of the proof in `Outerplanar/Wecc/LinearThreshold.md`. By Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k] {G : SimpleGraph V} {t q q' : ℕ}
  {f F : (V → Fin k) → ℝ} {S T B : Finset V} {m l : List V} {u v w x y : V} {z z' : ℝ}

/-! ### Monotonicity in the step -/

theorem R_mono_step (hz : 0 ≤ z) (h : z ≤ z') (A : Finset V) (m : List V) (i j : V) :
    R G z A m i j ≤ R G z' A m i j := by
  induction m generalizing i j with
  | nil => exact le_rfl
  | cons u m ih =>
    have h0 := R_nonneg (G := G) hz A m
    have h1 := R_nonneg (G := G) (hz.trans h) A m
    rw [R, R]
    refine add_le_add (ih i j) ?_
    split_ifs
    · exact mul_le_mul (mul_le_mul h (ih _ _) (h0 _ _) (hz.trans h)) (ih _ _) (h0 _ _)
        (mul_nonneg (hz.trans h) (h1 _ _))
    · exact le_rfl

theorem adjR_le_R (hz : 0 ≤ z) (A : Finset V) (m : List V) (i j : V) : adjR G i j ≤ R G z A m i j := by
  induction m generalizing i j with
  | nil => exact le_rfl
  | cons u m ih =>
    have h1 := R_nonneg (G := G) hz A m
    rw [R]
    refine (ih i j).trans (le_add_of_nonneg_right ?_)
    split_ifs
    · exact mul_nonneg (mul_nonneg hz (h1 _ _)) (h1 _ _)
    · exact le_rfl

/-! ### The interaction with one further free vertex -/

/-- Conditional averages do not increase the weights. -/
theorem arr_condE (S : Finset V) (f : (V → Fin k) → ℝ) (B : Finset V) :
    arr ∅ (condE S f) B ≤ arr ∅ f B := by
  by_cases hB : B ⊆ S
  swap
  · rw [arr_eq_zero (dep_condE S f) hB]; exact arr_nonneg _ _ _
  rw [arr_empty_left, arr_empty_left]
  refine mul_le_mul_of_nonneg_left (nm_mono_of fun w => mx_le fun x y hx hy => ?_) (by positivity)
  have e : dif B (condE S f) x y = 𝔼 z, dif B f (S.piecewise x z) y := by
    unfold dif condE
    rw [expect_sum_comm]
    refine sum_congr rfl fun A hA => ?_
    rw [mul_expect]
    refine expect_congr rfl fun z _ => ?_
    congr 2
    funext v
    by_cases h1 : v ∈ A
    · simp [h1, hB (mem_powerset.mp hA h1)]
    · by_cases h2 : v ∈ S <;> simp [h1, h2]
  rw [e]
  refine (abs_expect_le _ _).trans ((expect_le_expect fun z _ => abs_dif_le_mx (R := ∅) (w := w)
    (fun v hv => ?_) hy).trans (le_of_eq (Fintype.expect_const _)))
  rw [piecewise_eq_of_mem _ _ _ (hB (by simpa using hv))]
  exact hx v hv

/-- Splitting off a vertex `o`: the interaction with the label at `o` held fixed, and the interaction of the
pair. -/
theorem inter_split {o : V} (hou : o ≠ u) (F : (V → Fin k) → ℝ) (x : V → Fin k) :
    inter u F x = inter u (fun y => F (pin {o} x y)) x + inter u (condE {u, o} F) x := by
  have e0 : pin {o} x x = x := piecewise_same _ _
  have hu : u ∉ ({o} : Finset V) := by simpa using hou.symm
  have e1 : eu u (fun y => F (pin {o} x y)) x = eu u F x := by
    refine expect_congr rfl fun c _ => ?_
    beta_reduce
    rw [pin_update hu, e0]
  have e2 : ∀ c, 𝔼 y, F (pin {o} x (Function.update y u c))
      = condE {u, o} F (Function.update x u c) := fun c => by
    refine expect_congr rfl fun y _ => congrArg F (funext fun v => ?_)
    by_cases h1 : v = u
    · subst h1; simp [pin, hou.symm]
    · by_cases h2 : v = o
      · subst h2; simp [pin, h1]
      · simp [pin, h1, h2]
  have e3 : 𝔼 y, F (pin {o} x y) = eu u (condE {u, o} F) x := by
    rw [expect_update u]
    unfold eu
    rw [expect_comm]
    exact expect_congr rfl fun c _ => e2 c
  have e4 : una (condE {u, o} F) u (x u) = una F u (x u) := by
    have h1 : ({u} : Finset V) ∩ {u, o} = {u} :=
      inter_eq_left.mpr (singleton_subset_iff.mpr (mem_insert_self _ _))
    rw [una_eq_condE, una_eq_condE, condE_condE, condE_condE, h1, empty_inter]
  have e5 : 𝔼 y, F (pin {o} x (Function.update y u (x u))) = condE {u, o} F x := by
    rw [e2, Function.update_eq_self]
  simp only [inter]
  rw [e1, e0, e4]
  have e6 : una (fun y => F (pin {o} x y)) u (x u) = condE {u, o} F x - eu u (condE {u, o} F) x := by
    rw [una, e5, e3]
  rw [e6]; ring

/-- The bound for the interaction with a set `T` changed at once and one further vertex. -/
theorem abs_inter_le_mark_add {o : V} (hou : o ≠ u) (hoT : o ∉ T) (huT : u ∉ T)
    (hF : Dep (insert u (insert o T)) F) {β β' : ℝ}
    (h : ∀ τ₀ τ₁, wt₁ (arr ∅ (dl T τ₀ τ₁ F)) u / 8 ≤ β) (h' : (k : ℝ) / 4 * pw F u o ≤ β')
    (x : V → Fin k) : |inter u F x| ≤ β + β' := by
  rw [inter_split hou F x]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine abs_inter_le_mark (S := insert u T) (fun y y' hy => hF _ _ fun v hv => ?_) u
      (fun τ₀ τ₁ => ?_) x
    · by_cases hvo : v = o
      · subst hvo; simp [pin]
      · rw [pin_of_notMem (by simpa using hvo), pin_of_notMem (by simpa using hvo)]
        refine hy v ?_
        simp only [mem_insert] at hv ⊢
        tauto
    · rw [erase_insert huT]
      have e : dl T τ₀ τ₁ (fun y => F (pin {o} x y)) = fun y => dl T τ₀ τ₁ F (pin {o} x y) := by
        have hc : ∀ (τ y : V → Fin k), pin {o} x (pin T τ y) = pin T τ (pin {o} x y) := fun τ y => by
          funext v
          by_cases h1 : v = o
          · subst h1; simp [pin, hoT]
          · by_cases h2 : v ∈ T <;> simp [pin, h1, h2]
        funext y
        simp only [dl, hc]
      rw [e]
      refine le_trans (div_le_div_of_nonneg_right (wt₁_mono (fun B => ?_) u) (by norm_num)) (h τ₀ τ₁)
      exact arr_pin (disjoint_empty_left _) (dl T τ₀ τ₁ F) B
  · refine (abs_inter_le (S := {u, o}) (dep_condE _ F) u x).trans (le_trans ?_ h')
    rw [erase_insert (by simpa using hou.symm), sum_singleton]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact div_le_div_of_nonneg_right (wt₂_mono (arr_condE _ F) u o) (by norm_num)

/-! ### Plans -/

/-- The vertex `v` may be eliminated after the list `m`. -/
structure Nice (G : SimpleGraph V) (k : ℕ) [NeZero k] (z : ℝ) (t q : ℕ) (y : V) (m : List V) (v : V) :
    Prop where
  nd : v ∉ m
  card : (nbIn G (rest m) v).card ≤ q
  row : ∑ w ∈ rest (v :: m), R G z univ m v w ≤ 2 * q
  sup : ∀ F : (V → Fin k) → ℝ, Dep (rest m) F → Marked G y m F →
    (∀ i ∈ rest m, ∀ j ∈ rest m, i ≠ j →
      pw F i j ≤ Quadratic.rate k * (R G (Quadratic.step k) univ m i j - adjR G i j)) →
    ∀ x, |inter v F x| ≤ 104 * Quadratic.step k * t

/-- An order in which every vertex may be postponed to the end. -/
structure Plan (G : SimpleGraph V) (k : ℕ) [NeZero k] (z : ℝ) (t q : ℕ) (y : V) (l : List V) : Prop where
  nodup : l.Nodup
  full : ∀ v, v ∈ l
  step : ∀ w m u, w :: m <:+ l → u ∈ m → Nice G k z t q y (m.erase u) w
  late : ∀ m u, m <:+ l → u ∈ m → Nice G k z t q y (m.erase u) u

theorem Plan.head {z : ℝ} {l : List V} (h : Plan G k z t q y l) (hm : w :: m <:+ l) :
    Nice G k z t q y m w := by
  simpa using h.late (w :: m) w hm List.mem_cons_self

theorem CellList.mono (h : q ≤ q') : ∀ {m : List V}, CellList G q m → CellList G q' m
  | [], _ => trivial
  | _ :: _, hc => ⟨hc.1.mono h, hc.2.imp fun _ hK => ⟨hK.1, hK.2.1, hK.2.2.trans h⟩⟩

/-- Leaving out one vertex. -/
theorem CellList.erase (u : V) : ∀ {m : List V}, CellList G q m → CellList G (q + 1) (m.erase u)
  | [], _ => trivial
  | w :: m, hc => by
    by_cases hw : w = u
    · subst hw; simpa using hc.1.mono (Nat.le_succ q)
    · rw [List.erase_cons_tail (by simpa using hw)]
      obtain ⟨h1, K, hwK, hK, hN⟩ := hc
      refine ⟨h1.erase u, K.erase u, mem_erase.mpr ⟨hw, hwK⟩, fun v hv => ?_, ?_⟩
      · obtain ⟨hvu, hv⟩ := mem_erase.mp hv
        exact (hK v hv).imp id fun h => (List.mem_erase_of_ne hvu).mpr h
      · refine (card_le_card (t := insert u (nbd G K)) fun a ha => ?_).trans
          ((card_insert_le _ _).trans (Nat.succ_le_succ hN))
        obtain ⟨h1, b, hb, hba⟩ := mem_nbd.mp ha
        by_cases hau : a = u
        · exact mem_insert.mpr (Or.inl hau)
        · exact mem_insert_of_mem (mem_nbd.mpr ⟨fun h => h1 (mem_erase.mpr ⟨hau, h⟩), b,
            (mem_erase.mp hb).2, hba⟩)

theorem rest_erase (hn : m.Nodup) (hu : u ∈ m) : rest (m.erase u) = insert u (rest m) := by
  ext v
  rw [mem_insert, mem_rest, mem_rest, hn.mem_erase_iff]
  by_cases h : v = u
  · subst h; simp
  · simp [h]

/-- The total outgoing weight. -/
theorem row_le (hG : ¬ HasTopK2t G t) (hz : Small z t q) (hn : (v :: m).Nodup)
    (hc : CellList G q (v :: m)) : ∑ w ∈ rest (v :: m), R G z univ m v w ≤ 2 * q := by
  obtain ⟨h1, h2⟩ := fwd_le hG hz hn hc
  rw [sum_sub_distrib] at h1
  have h3 := mul_le_mul_of_nonneg_right hz.z_le (Nat.cast_nonneg (α := ℝ) q)
  have h4 := mul_le_mul_of_nonneg_left hz.t_le
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hz.z_nonneg) (Nat.cast_nonneg (α := ℝ) q))
  linarith

/-- The last vertex of an order. -/
theorem nice_last (hm : rest m = {v}) : Nice G k z t q y m v where
  nd := mem_rest.mp (by rw [hm]; exact mem_singleton_self v)
  card := by
    have : nbIn G (rest m) v = ∅ := by
      refine eq_empty_of_forall_notMem fun w hw => ?_
      obtain ⟨⟨h1, h2⟩, -⟩ := mem_nbIn.mp hw
      rw [hm] at h2
      exact h1 (mem_singleton.mp h2)
    simp [this]
  row := by
    rw [rest_cons, hm, erase_singleton, sum_empty]; positivity
  sup F hF _ _ x := by
    rw [hm] at hF
    rw [inter_eq_zero' hF, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (Quadratic.step_nonneg k)) (Nat.cast_nonneg t)
where
  inter_eq_zero' {F : (V → Fin k) → ℝ} {v : V} {x : V → Fin k} (hF : Dep {v} F) : inter v F x = 0 := by
    have h1 := hF.eq_una x
    have h2 : eu v F x = 𝔼 y, F y := by
      rw [← expect_eu v F]
      have : ∀ y, eu v F y = eu v F x := fun y =>
        hF.eu _ _ fun w hw => absurd (mem_singleton.mp (mem_erase.mp hw).2) (mem_erase.mp hw).1
      simp only [this, Fintype.expect_const]
    rw [inter, h2]; linarith

/-- **The order of `Layers.lean` is a plan.** -/
theorem exists_plan (hG : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G)
    (hz : Small z t (3 * t + 3)) (hs : Small (Quadratic.step k) t (3 * t + 3)) (ht : 1 ≤ t)
    (hxy : G.Adj x y) :
    ∃ l : List V, rest l = {x, y} ∧ Plan G k z t (3 * t + 3) y (y :: x :: l) ∧
      R G z univ l x y ≤ adjR G x y + 8 * z * t := by
  classical
  have hne : x ≠ y := hxy.ne
  obtain ⟨l, hn, hl, hlay⟩ := exists_layer_order hG hxy
  have hGt : ¬ HasTopK2t G t := fun h => hG h.isMinor
  have hst0 : 0 ≤ Quadratic.step k * t := mul_nonneg hs.z_nonneg (Nat.cast_nonneg t)
  have hrest : rest l = {x, y} := by ext v; rw [mem_rest, hl, not_not]
  have hxl : x ∉ l := fun h => (hl x).mp h (by simp)
  have hyl : y ∉ l := fun h => (hl y).mp h (by simp)
  set L := x :: l with hLdef
  have hnL : L.Nodup := List.nodup_cons.mpr ⟨hxl, hn⟩
  have hyL : y ∉ L := fun h => (List.mem_cons.mp h).elim (fun e => hne e.symm) hyl
  have hrL : rest L = {y} := by
    rw [rest_cons, hrest, erase_insert (by simpa using hne)]
  have hLay : LayerList G t L := by
    refine ⟨hlay, fun w hw => ?_⟩
    rw [hrL] at hw ⊢
    refine ⟨⟨{y}, subset_rfl, by rw [coe_singleton]; exact isConn_singleton G y,
      fun s hs _ _ _ => hs⟩, (card_filter_le _ _).trans (by rw [card_singleton]; omega)⟩
  have hnl : (y :: L).Nodup := List.nodup_cons.mpr ⟨hyL, hnL⟩
  have hfull : ∀ v, v ∈ y :: L := fun v => by
    by_contra h
    have h1 : v ∈ rest L := mem_rest.mpr fun h' => h (List.mem_cons_of_mem _ h')
    rw [hrL, mem_singleton] at h1
    exact h (h1 ▸ List.mem_cons_self)
  -- suffixes
  have sLay : ∀ {m : List V}, m <:+ L → LayerList G t m := by
    have : ∀ (n : List V), LayerList G t n → ∀ {m : List V}, m <:+ n → LayerList G t m := by
      intro n
      induction n with
      | nil => intro h m hm; rwa [List.suffix_nil.mp hm]
      | cons a n ih =>
        intro h m hm
        rcases List.suffix_cons_iff.mp hm with rfl | hm
        · exact h
        · exact ih h.1 hm
    exact fun {m} hm => this L hLay hm
  have sNd : ∀ {m : List V}, m <:+ L → m.Nodup := fun hm => hnL.sublist hm.sublist
  have sy : ∀ {m : List V}, m <:+ L → y ∉ m := fun hm h => hyL (hm.subset h)
  have cell : ∀ {m : List V}, m <:+ L → CellList G (3 * t + 2) m := fun hm =>
    (sLay hm).cellList hG (sNd hm) (sy hm)
  have cellE : ∀ {m : List V} (u : V), m <:+ L → CellList G (3 * t + 3) (m.erase u) := fun u hm =>
    (cell hm).erase u
  have turn : ∀ {m : List V} {u : V}, m <:+ L → u ∈ m → Turn G t (rest m) u := by
    intro m u hm hu
    cases m with
    | nil => exact absurd hu List.not_mem_nil
    | cons a m => exact (sLay hm).2 u fun h => mem_rest.mp h hu
  -- a postponed vertex
  have late : ∀ {m : List V} {u : V}, m <:+ L → u ∈ m → Nice G k z t (3 * t + 3) y (m.erase u) u := by
    intro m u hm hu
    have hnm := sNd hm
    have hym := sy hm
    have huy : u ≠ y := fun e => hym (e ▸ hu)
    have hue : u ∉ m.erase u := hnm.not_mem_erase
    obtain ⟨⟨S, hS⟩, hcard⟩ := turn hm hu
    have hyr : y ∈ rest m := mem_rest.mpr hym
    have hur : u ∉ rest m := fun h => mem_rest.mp h hu
    have hre := rest_erase hnm hu
    have hre' : (rest (m.erase u)).erase u = rest m := by rw [hre, erase_insert hur]
    have hcl : CellList G (3 * t + 3) (u :: m.erase u) := by
      obtain ⟨K, h1, h2, h3⟩ := exists_cell_of_ctr hyr (fun h => hG (isMinor_of_ctr hyr hS h)) hur
      refine ⟨cellE u hm, K, h1, fun w hw => ?_, h3.trans (by omega)⟩
      by_cases hwu : w = u
      · exact Or.inl hwu
      · have := h2 w hw
        rw [mem_rest, not_not] at this
        exact Or.inr ((List.mem_erase_of_ne hwu).mpr this)
    have hnu : (u :: m.erase u).Nodup := List.nodup_cons.mpr ⟨hue, hnm.erase u⟩
    refine ⟨hue, ?_, row_le hGt hz hnu hcl, fun F hF hM _ x' => ?_⟩
    · have h2 := (fwd_le hGt hs hnu hcl).2
      rw [rest_cons, adj_sum] at h2
      exact_mod_cast h2
    · refine (hM.inter_le hG hs hF (hnm.erase u) (cellE u hm) (mem_rest.mpr hue) huy
        (fun h => hym (List.mem_of_mem_erase h)) ⟨S, by rw [hre']; exact hS⟩ x').trans ?_
      linarith
  -- an ordinary step with a vertex postponed
  have step : ∀ {m : List V} {w u : V}, w :: m <:+ L → u ∈ m →
      Nice G k z t (3 * t + 3) y (m.erase u) w := by
    intro m w u hm hu
    have hm' : m <:+ L := (List.suffix_cons w m).trans hm
    have hnw := sNd hm
    obtain ⟨hwm, hnm⟩ := List.nodup_cons.mp hnw
    have hym := sy hm'
    have hwy : w ≠ y := fun e => sy hm (e ▸ List.mem_cons_self)
    have huy : u ≠ y := fun e => hym (e ▸ hu)
    have huw : u ≠ w := fun e => hwm (e ▸ hu)
    have hwe : w ∉ m.erase u := fun h => hwm (List.mem_of_mem_erase h)
    have hcl : CellList G (3 * t + 3) (w :: m.erase u) := by
      have := cellE u hm
      rwa [List.erase_cons_tail (by simpa using huw.symm)] at this
    have hnu : (w :: m.erase u).Nodup := List.nodup_cons.mpr ⟨hwe, hnm.erase u⟩
    have hue : u ∉ m.erase u := hnm.not_mem_erase
    refine ⟨hwe, ?_, row_le hGt hz hnu hcl, fun F hF hM hp x' => ?_⟩
    · have h2 := (fwd_le hGt hs hnu hcl).2
      rw [rest_cons, adj_sum] at h2
      exact_mod_cast h2
    · set T := rest (w :: m) with hT
      have hwT : w ∉ T := fun h => mem_rest.mp h List.mem_cons_self
      have huT : u ∉ T := fun h => mem_rest.mp h (List.mem_cons_of_mem _ hu)
      have hyT : y ∈ T := mem_rest.mpr (sy hm)
      obtain ⟨⟨S, hS⟩, -⟩ := turn hm List.mem_cons_self
      have hrE : rest (m.erase u) = insert w (insert u T) := by
        rw [rest_erase hnm hu, hT, rest_cons, insert_comm, insert_erase (mem_rest.mpr hwm)]
      have hTm : ∀ a ∈ m.erase u, a ∉ T := fun a ha h =>
        mem_rest.mp h (List.mem_cons_of_mem _ (List.mem_of_mem_erase ha))
      have hTr : T ⊆ rest (m.erase u) := by
        rw [hrE]; exact (subset_insert _ _).trans (subset_insert _ _)
      have hwr : w ∈ rest (m.erase u) := mem_rest.mpr hwe
      have hur : u ∈ rest (m.erase u) := mem_rest.mpr hue
      have h1 : ∀ τ₀ τ₁, wt₁ (arr ∅ (dl T τ₀ τ₁ F)) w / 8 ≤ 8 * Quadratic.step k * t := fun τ₀ τ₁ => by
        refine (hM T hyT hTr τ₀ τ₁ w hwr hwT).trans ?_
        have := R_le (fun h => hG (isMinor_of_ctr hyT hS h)) hs (hnm.erase u)
          ((cellE u hm').ctr hyT hTm) hwy hwe (fun h => hym (List.mem_of_mem_erase h))
        linarith
      have h2 : (k : ℝ) / 4 * pw F w u ≤ 96 * Quadratic.step k * t := by
        have h3 := hp w hwr u hur huw.symm
        have h4 := R_le hGt hs (hnm.erase u) (cellE u hm') huw.symm hwe hue
        have h5 := h3.trans (mul_le_mul_of_nonneg_left (show R G (Quadratic.step k) univ (m.erase u) w u
          - adjR G w u ≤ 8 * Quadratic.step k * t by linarith) (Quadratic.rate_nonneg k))
        have h6 := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ k / 4 by positivity)
        have hk : (0 : ℝ) < k := k_pos
        refine h6.trans (le_of_eq ?_)
        rw [Quadratic.rate]; field_simp; ring
      refine (abs_inter_le_mark_add huw huT hwT (hrE ▸ hF) h1 h2 x').trans (le_of_eq (by ring))
  refine ⟨l, hrest, ⟨hnl, hfull, fun w m u hm hu => ?_, fun m u hm hu => ?_⟩,
    R_le hGt hz hn ((cell (List.suffix_cons x l)).mono (Nat.le_succ _)) hne hxl hyl⟩
  · rcases List.suffix_cons_iff.mp hm with h | h
    · -- the last step, with one vertex postponed
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      have hN := late (List.suffix_refl L) hu
      have huy : u ≠ w := fun e => hyL (e ▸ hu)
      have hrE : rest (L.erase u) = {u, w} := by rw [rest_erase hnL hu, hrL]
      have hwe : w ∉ L.erase u := fun h => hyL (List.mem_of_mem_erase h)
      have hrw : rest (w :: L.erase u) = {u} := by
        rw [rest_cons, hrE, pair_comm, erase_insert (by simpa using huy.symm)]
      refine ⟨hwe, ?_, ?_, fun F hF hM hp x' => ?_⟩
      · refine (card_le_card (t := {u}) fun a ha => ?_).trans (by simp)
        obtain ⟨⟨h1, h2⟩, -⟩ := mem_nbIn.mp ha
        rw [hrE, mem_insert] at h2
        exact mem_singleton.mpr (h2.resolve_right fun h => h1 (mem_singleton.mp h))
      · rw [hrw, sum_singleton]
        have h1 := R_le hGt hz (hnL.erase u) (cellE u (List.suffix_refl L)) huy.symm hwe
          hnL.not_mem_erase
        have h2 := adjR_le_one (G := G) w u
        have h3 := hz.zt
        have h4 := hz.q_ge
        linarith
      · rw [hrE, pair_comm] at hF
        rw [← inter_swap huy.symm hF]
        exact hN.sup F (by rw [hrE, pair_comm]; exact hF) hM hp x'
    · exact step h hu
  · rcases List.suffix_cons_iff.mp hm with rfl | h
    · by_cases huy : u = y
      · subst huy
        rw [List.erase_cons_head]
        exact nice_last hrL
      · refine nice_last ?_
        rw [rest_erase hnl hu]
        have : rest (y :: L) = ∅ := eq_empty_of_forall_notMem fun v hv => mem_rest.mp hv (hfull v)
        rw [this]; rfl
    · exact late h hu

end Outerplanar.Wecc.Dichotomy
