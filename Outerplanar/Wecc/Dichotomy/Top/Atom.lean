/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Top.Site

/-!
# Decompositions into functions of few coordinates

The arrays `arr` of `Diff.lean` take maxima over the spectators. This loses too much when a function is
summed over many small changes of a system. For a **difference** of two functions we use instead a
decomposition `D = c + ∑ B, D B`, where `D B` depends only on the coordinates in `B`, and the norm `an`:
the largest average of `|f|` with the label at most at one coordinate held fixed.

* `Atom D ω`: such a decomposition exists with `8 ^ |B| * an (D B) ≤ ω B`;
* `Atom.spread`: for `f` depending on `B ∋ u`, the average over the coordinate at `u` of a product `f * g`
  decomposes along the sets `(B \ {u}) ∪ A` with weights `8 ^ (|B| - 1) * an f * arr 8 {u} g A`.
  Only the factor `g` is measured by `arr`.

## Provenance

Part of an elementary proof, by Claude, of the linear threshold for ordinary minors proposed by Codex in
`Outerplanar/Wecc/LinearMinor.md`. See `Outerplanar/Wecc/LinearThreshold.md`. Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k]
  {A B S T : Finset V} {f g D D' : (V → Fin k) → ℝ} {u v i j : V}

/-! ### The norm -/

/-- The largest average of `|f|` with the label at most at one coordinate held fixed. -/
noncomputable def an (f : (V → Fin k) → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun p : Option V × (V → Fin k) =>
    condE p.1.toFinset (fun x => |f x|) p.2

theorem condE_opt_le (o : Option V) (x : V → Fin k) : condE o.toFinset (fun x => |f x|) x ≤ an f :=
  le_sup' (fun p : Option V × (V → Fin k) => condE p.1.toFinset (fun x => |f x|) p.2)
    (mem_univ (o, x))

theorem condE_le_an {o : Option V} {X : Finset V} (hX : X ⊆ o.toFinset) (x : V → Fin k) :
    condE X (fun x => |f x|) x ≤ an f := by
  rw [← inter_eq_left.mpr hX, ← condE_condE]
  exact (condE_mono (condE_opt_le o) x).trans (le_of_eq (condE_const _ _ x))

theorem an_le {c : ℝ} (h : ∀ (o : Option V) x, condE o.toFinset (fun x => |f x|) x ≤ c) : an f ≤ c :=
  sup'_le _ _ fun p _ => h p.1 p.2

theorem an_nonneg : 0 ≤ an f :=
  (expect_nonneg fun _ _ => abs_nonneg _).trans (condE_opt_le none fun _ => 0)

theorem an_le_of_abs {c : ℝ} (h : ∀ x, |f x| ≤ c) : an f ≤ c :=
  an_le fun _ x => (condE_mono h x).trans (le_of_eq (condE_const _ c x))

theorem an_mono (h : ∀ x, |f x| ≤ |g x|) : an f ≤ an g :=
  an_le fun o x => (condE_mono h x).trans (condE_opt_le o x)

theorem an_add (f g : (V → Fin k) → ℝ) : an (fun x => f x + g x) ≤ an f + an g :=
  an_le fun o x => (condE_mono (fun x => abs_add_le (f x) (g x)) x).trans (by
    rw [condE_add]; exact add_le_add (condE_opt_le o x) (condE_opt_le o x))

theorem an_neg (f : (V → Fin k) → ℝ) : an (fun x => -f x) = an f := by simp only [an, abs_neg]

theorem an_sub (f g : (V → Fin k) → ℝ) : an (fun x => f x - g x) ≤ an f + an g := by
  have := an_add f fun x => -g x
  rw [an_neg] at this
  simpa only [sub_eq_add_neg] using this

theorem an_mul_le {c : ℝ} (hc : ∀ x, |g x| ≤ c) : an (fun x => g x * f x) ≤ c * an f :=
  an_le fun o x => (condE_mono (g := fun x => c * |f x|) (fun x => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hc x) (abs_nonneg _)) x).trans (by
      rw [condE_const_mul]
      exact mul_le_mul_of_nonneg_left (condE_opt_le o x) ((abs_nonneg _).trans (hc x)))

theorem an_condE (S : Finset V) (f : (V → Fin k) → ℝ) : an (condE S f) ≤ an f :=
  an_le fun o x => (condE_mono (abs_condE_le S f) x).trans (by
    have := congrFun (condE_condE o.toFinset S fun x => |f x|) x
    exact (le_of_eq this).trans (condE_le_an inter_subset_left x))

theorem eu_eq_condE (u : V) (f : (V → Fin k) → ℝ) : eu u f = condE (univ.erase u) f :=
  funext fun x => (condE_erase u f x).symm

theorem an_eu (u : V) (f : (V → Fin k) → ℝ) : an (eu u f) ≤ an f := by
  rw [eu_eq_condE]; exact an_condE _ _

theorem una_eq_condE (f : (V → Fin k) → ℝ) (u : V) (x : V → Fin k) :
    una f u (x u) = condE {u} f x - condE ∅ f x := by
  rw [una, condE_empty]
  congr 1
  refine expect_congr rfl fun y _ => congrArg f (funext fun v => ?_)
  by_cases h : v = u
  · subst h; simp
  · simp [h]

theorem abs_una_le_an (f : (V → Fin k) → ℝ) (u : V) (i : Fin k) : |una f u i| ≤ 2 * an f := by
  have h := una_eq_condE f u fun _ => i
  rw [h]
  have h1 := (abs_condE_le {u} f fun _ => i).trans (condE_le_an (o := some u) (by simp) _)
  have h2 := (abs_condE_le ∅ f fun _ => i).trans (condE_le_an (o := none) (by simp) _)
  linarith [abs_sub (condE {u} f fun _ => i) (condE ∅ f fun _ => i)]

theorem an_inter (u : V) (f : (V → Fin k) → ℝ) : an (inter u f) ≤ 4 * an f := by
  have h1 : inter u f = fun x => (f x - eu u f x) - (condE {u} f x - condE ∅ f x) := funext fun x => by
    rw [inter, una_eq_condE]
  rw [h1]
  refine (an_sub _ _).trans ?_
  have h2 := an_sub f (eu u f)
  have h3 := an_sub (condE {u} f) (condE ∅ f)
  linarith [an_eu u f, an_condE {u} f, an_condE ∅ f]

/-- At a fixed pair of labels one loses a factor `k`. -/
theorem abs_le_an_pair {x y : V} (hxy : x ≠ y) (hf : Dep {x, y} f) (z : V → Fin k) :
    |f z| ≤ k * an f := by
  have h1 := condE_opt_le (f := f) (some x) z
  have h2 : condE (some x).toFinset (fun x => |f x|) z = 𝔼 i, |f (Function.update z y i)| := by
    rw [← condE_erase y (fun x => |f x|) z, ((hf.map fun r => |r|).condE_eq_inter (univ.erase y))]
    congr 1
    ext v; simp only [Option.mem_toFinset, Option.mem_def, Option.some.injEq, mem_inter, mem_erase,
      mem_univ, and_true, mem_insert, mem_singleton]
    constructor
    · rintro rfl; exact ⟨hxy, Or.inl rfl⟩
    · rintro ⟨h1, h2⟩; exact (h2.resolve_right h1).symm
  rw [h2, Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_le_iff₀ (k_pos (k := k))] at h1
  have h3 := single_le_sum (f := fun i => |f (Function.update z y i)|) (fun _ _ => abs_nonneg _)
    (mem_univ (z y))
  simp only [Function.update_eq_self] at h3
  linarith

/-! ### The components of a function outside a set -/

/-- The component of `g` along `A`, with the coordinates in `B` as spectators. -/
noncomputable def pj (B A : Finset V) (g : (V → Fin k) → ℝ) (x : V → Fin k) : ℝ :=
  𝔼 z, dif A g ((B ∪ A).piecewise x z) z

theorem pj_insert (hv : v ∉ A) (hB : v ∉ B) (x : V → Fin k) :
    pj B (insert v A) g x = pj (insert v B) A g x - pj B A g x := by
  unfold pj
  rw [← expect_sub_distrib]
  refine expect_congr rfl fun z _ => ?_
  rw [dif_insert hv]
  have e1 : B ∪ insert v A = insert v B ∪ A := by ext w; simp only [mem_union, mem_insert]; tauto
  have e2 : Function.update ((B ∪ insert v A).piecewise x z) v (z v) = (B ∪ A).piecewise x z := by
    funext w
    by_cases h : w = v
    · subst h; simp [hv, hB]
    · simp [h, Finset.piecewise]
  rw [e2, e1]

/-- The components add up. -/
theorem sum_pj (S : Finset V) : ∀ B : Finset V, Disjoint S B → ∀ x : V → Fin k,
    ∑ A ∈ S.powerset, pj B A g x = condE (B ∪ S) g x := by
  induction S using Finset.induction_on with
  | empty => intro B _ x; simp [pj, dif_empty, condE]
  | insert v S hv ih =>
    intro B hB x
    obtain ⟨h1, h2⟩ := disjoint_insert_left.mp hB
    rw [sum_powerset_insert hv, sum_congr rfl fun A hA =>
      pj_insert (g := g) (fun h => hv (mem_powerset.mp hA h)) h1 x, sum_sub_distrib,
      ih _ (disjoint_insert_right.mpr ⟨hv, h2⟩), add_sub_cancel]
    have : insert v B ∪ S = B ∪ insert v S := by
      ext w; simp only [mem_union, mem_insert]; tauto
    rw [this]

theorem dep_pj (B A : Finset V) (g : (V → Fin k) → ℝ) : Dep (B ∪ A) (pj B A g) := fun x y h => by
  refine expect_congr rfl fun z _ => ?_
  congr 1
  funext w
  by_cases hw : w ∈ B ∪ A
  · rw [piecewise_eq_of_mem _ _ _ hw, piecewise_eq_of_mem _ _ _ hw, h w hw]
  · rw [piecewise_eq_of_notMem _ _ _ hw, piecewise_eq_of_notMem _ _ _ hw]

/-- Two configurations as one on `V × Bool`. -/
def two (x z : V → Fin k) (e : V × Bool) : Fin k := if e.2 = true then z e.1 else x e.1

theorem expect_two (F : (V × Bool → Fin k) → ℝ) : 𝔼 y, 𝔼 z, F (two y z) = 𝔼 w, F w := by
  rw [← expect_product' univ univ fun y z => F (two y z), univ_product_univ]
  refine Fintype.expect_equiv ⟨fun p => two p.1 p.2,
    fun w => (fun v => w (v, false), fun v => w (v, true)), fun p => ?_, fun w => ?_⟩ _ _ fun _ => rfl
  · simp [two]
  · funext e; obtain ⟨v, b⟩ := e; cases b <;> simp [two]

/-- The average of `mx {u} A g` over the second labels. -/
noncomputable def ph (u : V) (A : Finset V) (g : (V → Fin k) → ℝ) (x : V → Fin k) : ℝ :=
  𝔼 z, mx {u} A g (two x z)

theorem ph_nonneg (x : V → Fin k) : 0 ≤ ph u A g x := expect_nonneg fun _ _ => mx_nonneg _

theorem dep_ph : Dep (insert u A) (ph u A g) := fun x y h => by
  refine expect_congr rfl fun z _ => dep_mx {u} A g _ _ fun e he => ?_
  obtain ⟨v, b⟩ := e
  cases b
  · refine h v ?_
    rcases mem_keep.mp he with h' | h'
    · exact mem_insert_of_mem h'
    · exact mem_insert.mpr (Or.inl (mem_singleton.mp h'.1))
  · rfl

theorem condE_ph_le {o : Option V} {X : Finset V} (hX : X ⊆ o.toFinset) (x : V → Fin k) :
    condE X (ph u A g) x ≤ nm {u} A g := by
  have h1 : condE X (ph u A g) x = condE (X ×ˢ {false}) (mx {u} A g) (two x x) := by
    unfold condE ph
    rw [← expect_two]
    refine expect_congr rfl fun y _ => expect_congr rfl fun z _ => congrArg _ (funext fun e => ?_)
    obtain ⟨v, b⟩ := e
    cases b
    · by_cases h : v ∈ X <;> simp [two, h, Finset.piecewise]
    · simp [two, Finset.piecewise]
  rw [h1]
  refine condE_le_nm (o := o) (fun e he => ?_) _
  rw [mem_blk]
  have := hX (mem_product.mp he).1
  simpa using this

theorem abs_pj_le (hu : u ∈ B) (x : V → Fin k) : |pj B A g x| ≤ ph u A g x := by
  refine (abs_expect_le _ _).trans (expect_le_expect fun z _ => abs_dif_le_mx (fun v hv => ?_)
    fun v _ => by simp [two])
  have : v ∈ B ∪ A := by
    rcases mem_union.mp hv with h | h
    · exact mem_union_right _ h
    · rw [mem_singleton.mp h]; exact mem_union_left _ hu
  rw [piecewise_eq_of_mem _ _ _ this]; simp [two]

private theorem condE_prod_le' {f g : (V → Fin k) → ℝ} {P S' T' : Finset V} {a b : ℝ}
    (hf : Dep S' f) (hg : Dep T' g) (hf0 : ∀ w, 0 ≤ f w) (hb : 0 ≤ b)
    (h1 : ∀ w, condE P f w ≤ a) (h2 : ∀ w, condE ((P ∪ S') ∩ T') g w ≤ b) (w : V → Fin k) :
    condE P (fun w => f w * g w) w ≤ a * b := by
  have e : P = P ∩ (P ∪ S') := (inter_eq_left.mpr subset_union_left).symm
  rw [e, ← condE_condE]
  have h3 : ∀ w, condE (P ∪ S') (fun w => f w * g w) w ≤ b * f w := fun w => by
    rw [(hf.mono subset_union_right).condE_mul, mul_comm, hg.condE_eq_inter]
    exact mul_le_mul_of_nonneg_right (h2 w) (hf0 w)
  refine (condE_mono h3 w).trans ?_
  rw [condE_const_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h1 w) hb

/-- **The product with a component.** -/
theorem an_mul_pj (hf : Dep B f) (hu : u ∈ B) (hA : Disjoint A B) :
    an (fun x => f x * pj B A g x) ≤ an f * nm {u} A g := by
  have huA : u ∉ A := fun h => disjoint_left.mp hA h hu
  refine an_le fun o x => ?_
  refine (condE_mono (g := fun x => |f x| * ph u A g x) (fun x => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_pj_le hu x) (abs_nonneg _)) x).trans ?_
  by_cases ho : ∀ p, o = some p → p ∉ A
  · refine condE_prod_le' (hf.map fun r => |r|) dep_ph (fun _ => abs_nonneg _) nm_nonneg
      (condE_opt_le o) (condE_ph_le (o := some u) fun v hv => ?_) x
    obtain ⟨h1, h2⟩ := mem_inter.mp hv
    rcases mem_insert.mp h2 with rfl | h2
    · simp
    · rcases mem_union.mp h1 with h | h
      · exact absurd h2 (ho v (by simpa [eq_comm] using h))
      · exact absurd h (disjoint_left.mp hA h2)
  · push Not at ho
    obtain ⟨p, rfl, hp⟩ := ho
    have := condE_prod_le' (P := (some p).toFinset) (dep_ph (u := u) (A := A) (g := g))
      (hf.map fun r => |r|) ph_nonneg an_nonneg
      (condE_ph_le (o := some p) subset_rfl) (condE_le_an (f := f) (o := some u) fun v hv => ?_) x
    · rw [mul_comm (an f)]; simpa only [mul_comm] using this
    · obtain ⟨h1, h2⟩ := mem_inter.mp hv
      rcases mem_union.mp h1 with h | h
      · have : p = v := by simpa [eq_comm] using h
        exact absurd h2 (disjoint_left.mp hA (this ▸ hp))
      · rcases mem_insert.mp h with rfl | h
        · simp
        · exact absurd h2 (disjoint_left.mp hA h)

/-! ### Decompositions -/

/-- A decomposition of `D` with weights `ω`. The constant is not weighted. -/
def Atom (D : (V → Fin k) → ℝ) (ω : Finset V → ℝ) : Prop :=
  ∃ (c : ℝ) (d : Finset V → (V → Fin k) → ℝ), (∀ B, Dep B (d B)) ∧ (∀ x, D x = c + ∑ B, d B x) ∧
    ∀ B, 8 ^ B.card * an (d B) ≤ ω B

namespace Atom

variable {ω ω' : Finset V → ℝ}

theorem nonneg (h : Atom D ω) (B : Finset V) : 0 ≤ ω B := by
  obtain ⟨_, d, -, -, h⟩ := h
  exact (mul_nonneg (by positivity) an_nonneg).trans (h B)

theorem const (c : ℝ) : Atom (fun _ : V → Fin k => c) fun _ => 0 :=
  ⟨c, fun _ _ => 0, fun B => dep_const B 0, fun x => by simp, fun B => by
    have : an (fun _ : V → Fin k => (0 : ℝ)) ≤ 0 := an_le_of_abs fun _ => by simp
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) this⟩

theorem congr (h : Atom D ω) (e : ∀ x, D' x = D x) : Atom D' ω := by
  rwa [show D' = D from funext e]

theorem add (h : Atom D ω) (h' : Atom D' ω') : Atom (fun x => D x + D' x) fun B => ω B + ω' B := by
  obtain ⟨c, d, h1, h2, h3⟩ := h
  obtain ⟨c', d', h1', h2', h3'⟩ := h'
  refine ⟨c + c', fun B x => d B x + d' B x, fun B => (h1 B).add (h1' B), fun x => ?_, fun B => ?_⟩
  · simp only [h2, h2', sum_add_distrib]; ring
  · have := mul_le_mul_of_nonneg_left (an_add (d B) (d' B)) (show (0 : ℝ) ≤ 8 ^ B.card by positivity)
    linarith [h3 B, h3' B]

theorem sum {ι : Type} (s : Finset ι) {F : ι → (V → Fin k) → ℝ} {w : ι → Finset V → ℝ}
    (h : ∀ i ∈ s, Atom (F i) (w i)) : Atom (fun x => ∑ i ∈ s, F i x) fun B => ∑ i ∈ s, w i B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (V := V) (k := k) 0
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- The weight of an indexed family of components. -/
theorem of_family {ι : Type} (s : Finset ι) (τ : ι → Finset V) (F : ι → (V → Fin k) → ℝ) (a : ι → ℝ)
    (c : ℝ) (h1 : ∀ i ∈ s, Dep (τ i) (F i)) (h2 : ∀ x, D x = c + ∑ i ∈ s, F i x)
    (h3 : ∀ i ∈ s, 8 ^ (τ i).card * an (F i) ≤ a i) :
    Atom D fun C => ∑ i ∈ s with τ i = C, a i := by
  refine ⟨c, fun C x => ∑ i ∈ s with τ i = C, F i x, fun C => Dep.sum fun i hi => ?_, fun x => ?_,
    fun C => ?_⟩
  · obtain ⟨hs, rfl⟩ := mem_filter.mp hi; exact h1 i hs
  · rw [h2, sum_fiberwise]
  · have key : ∀ t : Finset ι, (∀ i ∈ t, i ∈ s ∧ τ i = C) →
        8 ^ C.card * an (fun x => ∑ i ∈ t, F i x) ≤ ∑ i ∈ t, a i := by
      classical
      intro t
      induction t using Finset.induction_on with
      | empty =>
        intro _
        simp only [sum_empty]
        have : an (fun _ : V → Fin k => (0 : ℝ)) ≤ 0 := an_le_of_abs fun _ => by simp
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) this
      | insert i t hi ih =>
        intro h
        simp only [sum_insert hi]
        obtain ⟨hs, e⟩ := h i (mem_insert_self _ _)
        have e1 := h3 i hs
        rw [e] at e1
        have e2 := ih fun j hj => h j (mem_insert_of_mem hj)
        have := mul_le_mul_of_nonneg_left (an_add (F i) fun x => ∑ i ∈ t, F i x)
          (show (0 : ℝ) ≤ 8 ^ C.card by positivity)
        linarith
    exact key _ fun i hi => mem_filter.mp hi

theorem sum_family {ι : Type} (s : Finset ι) (τ : ι → Finset V) (a : ι → ℝ) (φ : Finset V → ℝ) :
    ∑ C, (∑ i ∈ s with τ i = C, a i) * φ C = ∑ i ∈ s, a i * φ (τ i) := by
  rw [← sum_fiberwise s τ]
  refine sum_congr rfl fun C _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

/-- The unary part of a decomposed function. -/
theorem una_le (h : Atom D ω) (v : V) (i : Fin k) : |una D v i| ≤ wt₁ ω v / 4 := by
  obtain ⟨c, d, h1, h2, h3⟩ := h
  have e : una D v i = ∑ B, una (d B) v i := by
    have : D = fun x => c + ∑ B, d B x := funext h2
    rw [this]
    simp only [una, expect_add_distrib, Fintype.expect_const, expect_sum_comm, sum_sub_distrib]
    ring
  rw [e, wt₁, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun B _ => ?_)
  by_cases hv : v ∈ B
  · have h4 : (8 : ℝ) ≤ 8 ^ B.card := by
      calc (8 : ℝ) = 8 ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (card_pos.mpr ⟨v, hv⟩)
    have h5 := mul_le_mul_of_nonneg_right h4 (an_nonneg (f := d B))
    have h6 := abs_una_le_an (d B) v i
    have h7 := h3 B
    simp only [memb, hv, ite_true, mul_one]
    linarith
  · have : una (d B) v i = 0 := by
      have e : ∀ x : V → Fin k, d B (Function.update x v i) = d B x := fun x =>
        h1 B _ _ fun w hw => Function.update_of_ne (by rintro rfl; exact hv hw) _ _
      simp only [una, e, sub_self]
    rw [this, abs_zero]
    exact div_nonneg (mul_nonneg (h3 B |> (mul_nonneg (by positivity) an_nonneg).trans)
      (memb_nonneg _ _)) (by norm_num)

/-! ### The average over one coordinate -/

/-- The weights of `eu u (f * g)`, for `f` with norm at most `a` depending on `B`. -/
noncomputable def spr (u : V) (B : Finset V) (a : ℝ) (g : (V → Fin k) → ℝ) (C : Finset V) : ℝ :=
  ∑ A ∈ Bᶜ.powerset with B.erase u ∪ A = C, 8 ^ (B.erase u).card * a * arr 8 {u} g A

theorem spread (hf : Dep B f) (hu : u ∈ B) {a : ℝ} (ha : an f ≤ a) (g : (V → Fin k) → ℝ) :
    Atom (eu u fun x => f x * g x) (spr u B a g) := by
  have hd : ∀ A ∈ Bᶜ.powerset, Disjoint A B := fun A hA =>
    disjoint_left.mpr fun v hv => mem_compl.mp (mem_powerset.mp hA hv)
  refine of_family Bᶜ.powerset (fun A => B.erase u ∪ A) (fun A => eu u fun x => f x * pj B A g x) _ 0
    (fun A hA => ?_) (fun x => ?_) fun A hA => ?_
  · have huA : u ∉ A := fun h => disjoint_left.mp (hd A hA) h hu
    have : B.erase u ∪ A = (B ∪ A).erase u := by
      ext w; simp only [mem_union, mem_erase]
      constructor
      · rintro (h | h)
        · exact ⟨h.1, Or.inl h.2⟩
        · exact ⟨fun e => huA (e ▸ h), Or.inr h⟩
      · rintro ⟨h1, h2 | h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr h2
    rw [this]
    exact ((hf.mono subset_union_left).mul (dep_pj B A g)).eu
  · rw [zero_add]
    unfold eu
    rw [← expect_sum_comm]
    refine expect_congr rfl fun c _ => ?_
    rw [← mul_sum, sum_pj _ _ disjoint_compl_left, union_compl, condE_univ]
  · have huA : u ∉ A := fun h => disjoint_left.mp (hd A hA) h hu
    have h1 := (an_eu u _).trans (an_mul_pj (g := g) hf hu (hd A hA))
    have h2 : (B.erase u ∪ A).card = (B.erase u).card + A.card :=
      card_union_of_disjoint ((hd A hA).symm.mono_left (erase_subset _ _))
    rw [h2, pow_add, arr_of_disjoint (disjoint_singleton_right.mpr huA)]
    have h3 := h1.trans (mul_le_mul_of_nonneg_right ha nm_nonneg)
    have := mul_le_mul_of_nonneg_left h3
      (show (0 : ℝ) ≤ 8 ^ (B.erase u).card * 8 ^ A.card by positivity)
    refine this.trans (le_of_eq (by ring))

theorem wt₂_spr {a g₀ : ℝ} (ha : 0 ≤ a) (h0 : wt₀ (arr 8 {u} g) ≤ g₀) {gi gj gij : ℝ}
    (hi : wt₁ (arr 8 {u} g) i ≤ gi) (hj : wt₁ (arr 8 {u} g) j ≤ gj) (hij : wt₂ (arr 8 {u} g) i j ≤ gij)
    (hiu : i ≠ u) (hju : j ≠ u) :
    wt₂ (spr u B a g) i j ≤ 8 ^ (B.erase u).card * a
      * (memb i B * memb j B * g₀ + memb i B * gj + memb j B * gi + gij) := by
  have n := arr_nonneg (Λ := 8) {u} g
  have hm : ∀ {w} A, w ≠ u → memb w (B.erase u ∪ A) ≤ memb w B + memb w A := fun {w} A hw => by
    refine (memb_union w _ _).trans (le_of_eq ?_)
    simp [memb, hw]
  rw [wt₂, spr_sum]
  have h1 : ∀ A ∈ Bᶜ.powerset, 8 ^ (B.erase u).card * a * arr 8 {u} g A
        * (memb i (B.erase u ∪ A) * memb j (B.erase u ∪ A))
      ≤ 8 ^ (B.erase u).card * a * (memb i B * memb j B * arr 8 {u} g A
        + memb i B * (arr 8 {u} g A * memb j A) + memb j B * (arr 8 {u} g A * memb i A)
        + arr 8 {u} g A * (memb i A * memb j A)) := fun A _ => by
    have := mul_le_mul (hm A hiu) (hm A hju) (memb_nonneg _ _)
      (add_nonneg (memb_nonneg i B) (memb_nonneg i A))
    have := mul_le_mul_of_nonneg_left this (mul_nonneg
      (mul_nonneg (show (0 : ℝ) ≤ 8 ^ (B.erase u).card by positivity) ha) (n A))
    linarith
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) ha)
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun A _ _ => ?_).trans ?_
  · have := n A
    have := memb_nonneg i B; have := memb_nonneg j B; have := memb_nonneg i A
    have := memb_nonneg j A
    positivity
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  have e1 := mul_le_mul_of_nonneg_left h0 (mul_nonneg (memb_nonneg i B) (memb_nonneg j B))
  have e2 := mul_le_mul_of_nonneg_left hj (memb_nonneg i B)
  have e3 := mul_le_mul_of_nonneg_left hi (memb_nonneg j B)
  unfold wt₀ at e1; unfold wt₁ at e2 e3; unfold wt₂ at hij
  linarith
where
  spr_sum {φ : Finset V → ℝ} {a : ℝ} : ∑ C, spr u B a g C * φ C
      = ∑ A ∈ Bᶜ.powerset, 8 ^ (B.erase u).card * a * arr 8 {u} g A * φ (B.erase u ∪ A) :=
    sum_family _ (fun A => B.erase u ∪ A) _ φ

theorem wt₁_spr {a g₀ : ℝ} (ha : 0 ≤ a) (h0 : wt₀ (arr 8 {u} g) ≤ g₀) {gi : ℝ}
    (hi : wt₁ (arr 8 {u} g) i ≤ gi) (hiu : i ≠ u) :
    wt₁ (spr u B a g) i ≤ 8 ^ (B.erase u).card * a * (memb i B * g₀ + gi) := by
  have n := arr_nonneg (Λ := 8) {u} g
  rw [wt₁, wt₂_spr.spr_sum]
  have h1 : ∀ A ∈ Bᶜ.powerset, 8 ^ (B.erase u).card * a * arr 8 {u} g A * memb i (B.erase u ∪ A)
      ≤ 8 ^ (B.erase u).card * a * (memb i B * arr 8 {u} g A + arr 8 {u} g A * memb i A) := fun A _ => by
    have h2 : memb i (B.erase u ∪ A) ≤ memb i B + memb i A := by
      refine (memb_union i _ _).trans (le_of_eq ?_)
      simp [memb, hiu]
    have := mul_le_mul_of_nonneg_left h2 (mul_nonneg
      (mul_nonneg (show (0 : ℝ) ≤ 8 ^ (B.erase u).card by positivity) ha) (n A))
    linarith
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) ha)
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun A _ _ => ?_).trans ?_
  · have := n A
    have := memb_nonneg i B; have := memb_nonneg i A
    positivity
  rw [sum_add_distrib, ← mul_sum]
  have e1 := mul_le_mul_of_nonneg_left h0 (memb_nonneg i B)
  unfold wt₀ at e1; unfold wt₁ at hi
  linarith

end Atom

end Outerplanar.Wecc.Dichotomy
