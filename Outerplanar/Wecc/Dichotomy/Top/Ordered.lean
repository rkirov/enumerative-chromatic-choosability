/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Top.TopMinor

/-!
# The threshold for topological minors is at least of order `t² / log t`

* `not_eccAt_core`: a core of `3ν` vertices, every ordered pair of them joined by `2μ` paths of length
  two, is not `4s`-ECC when `4s ≥ 20` and `3 · 4s · log (4s) ≤ μν`.
* `exists_not_eccAt_of_log`: if `k ≥ 20`, `4 ∣ k` and `200 k log k ≤ t²`, then some finite graph without
  `K₂,ₜ` as a topological minor is not `k`-ECC.
* `sq_lt_of_threshold_top`: a threshold `K ≥ 17` valid for all graphs without `K₂,ₜ` as a topological
  minor has `t² < 200 (K + 3) log (K + 3)`. So the threshold of `wecc_of_not_isTopMinor` is sharp up to
  a factor of order `log t`.

With equal lists the colourings whose core has a single colour are already many: every middle vertex gains
a choice. For the other lists the core has three groups and the colours three types, and group `i` misses
type `i`. At most `8/9` of the gain can then be reached (`sum_gain_le`).

## Provenance

`Outerplanar/Wecc/TopologicalLowerBound.md`, by Claude. Formalized by Claude, with ordered pairs in
place of unordered ones; the middle vertices of a pair `(a, a)` are pendant and do no harm.
-/

namespace Outerplanar.Wecc.Dichotomy

open SimpleGraph Finset

/-! ### Graphs with a core and vertices of degree at most two -/

section Core

variable {A W : Type} [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W]

/-- The graph on `A ⊕ W` in which `w` is joined to `e w` and `e' w`. -/
def coreG (e e' : W → A) : SimpleGraph (A ⊕ W) where
  Adj
    | .inl a, .inr w => a = e w ∨ a = e' w
    | .inr w, .inl a => a = e w ∨ a = e' w
    | _, _ => False
  symm := ⟨by rintro (a | w) (b | w') h <;> exact h⟩
  loopless := ⟨by rintro (a | w) h <;> exact h⟩

instance (e e' : W → A) : DecidableRel (coreG e e').Adj
  | .inl a, .inr w => inferInstanceAs (Decidable (a = e w ∨ a = e' w))
  | .inr w, .inl a => inferInstanceAs (Decidable (a = e w ∨ a = e' w))
  | .inl _, .inl _ => inferInstanceAs (Decidable False)
  | .inr _, .inr _ => inferInstanceAs (Decidable False)

/-- Count the colourings by the colours of the core. -/
theorem col_coreG (e e' : W → A) (L : ListAssignment (A ⊕ W)) :
    (coreG e e').col L = ∑ x ∈ Fintype.piFinset fun a => L (.inl a),
      ∏ w, (L (.inr w) \ {x (e w), x (e' w)}).card := by
  have h : ∀ x : A → ℕ, ∏ w, (L (.inr w) \ {x (e w), x (e' w)}).card
      = (Fintype.piFinset fun w => L (.inr w) \ {x (e w), x (e' w)}).card :=
    fun x => (Fintype.card_piFinset _).symm
  simp_rw [h]
  rw [← card_sigma, SimpleGraph.col]
  refine card_nbij' (fun f => ⟨fun a => f (.inl a), fun w => f (.inr w)⟩)
    (fun p => Sum.elim p.1 p.2) ?_ ?_ ?_ ?_
  · intro f hf
    obtain ⟨hL, hp⟩ := mem_colorings.mp hf
    refine mem_sigma.mpr ⟨Fintype.mem_piFinset.mpr fun a => hL _, Fintype.mem_piFinset.mpr fun w => ?_⟩
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or]
    exact ⟨hL _, hp (v := .inr w) (w := .inl (e w)) (Or.inl rfl),
      hp (v := .inr w) (w := .inl (e' w)) (Or.inr rfl)⟩
  · rintro ⟨x, y⟩ hxy
    obtain ⟨hx, hy⟩ := mem_sigma.mp hxy
    simp only [Fintype.mem_piFinset, mem_sdiff, mem_insert, mem_singleton, not_or] at hx hy
    refine mem_colorings.mpr ⟨?_, ?_⟩
    · rintro (a | w)
      · exact hx a
      · exact (hy w).1
    · rintro (a | w) (b | w') h
      · exact h.elim
      · rcases h with rfl | rfl
        · exact fun h => (hy w').2.1 h.symm
        · exact fun h => (hy w').2.2 h.symm
      · rcases h with rfl | rfl
        · exact (hy w).2.1
        · exact (hy w).2.2
      · exact h.elim
  · intro f _
    funext v; rcases v with a | w <;> rfl
  · rintro ⟨x, y⟩ _
    rfl

/-- With equal lists there are at least the colourings with a constant core. -/
theorem le_colConst_coreG [Nonempty A] (e e' : W → A) (k : ℕ) :
    k * (k - 1) ^ Fintype.card W ≤ (coreG e e').colConst k := by
  rw [SimpleGraph.colConst, col_coreG]
  have hinj : Function.Injective fun (c : ℕ) (_ : A) => c :=
    fun c d h => congrFun h (Classical.arbitrary A)
  calc k * (k - 1) ^ Fintype.card W
      = ∑ x ∈ (range k).image fun (c : ℕ) (_ : A) => c,
          ∏ w, (constList (A ⊕ W) k (.inr w) \ {x (e w), x (e' w)}).card := by
        rw [sum_image hinj.injOn, sum_congr rfl (g := fun _ => (k - 1) ^ Fintype.card W)]
        · simp
        · intro c hc
          have : range k \ {c, c} = (range k).erase c := by ext; simp [and_comm]
          simp only [constList_apply, this, card_erase_of_mem hc, card_range, prod_const, card_univ]
    _ ≤ _ := by
        refine sum_le_sum_of_subset fun x hx => ?_
        obtain ⟨c, hc, rfl⟩ := mem_image.mp hx
        exact Fintype.mem_piFinset.mpr fun _ => hc

/-- A topological `K₂,ₜ` with `t ≥ 3` has its two hubs in the core. Each of its `t` parts contains a
vertex joined to both hubs, or a further core vertex. -/
theorem le_of_hasTop_coreG {e e' : W → A} {t m : ℕ} (ht : 3 ≤ t)
    (hm : ∀ a b, a ≠ b → (univ.filter fun w => (coreG e e').Adj (.inl a) (.inr w) ∧
      (coreG e e').Adj (.inl b) (.inr w)).card ≤ m)
    (h : HasTopK2t (coreG e e') t) : t + 2 ≤ Fintype.card A + m := by
  obtain ⟨a, b, X, hab, hd, hX⟩ := h
  have hdis : ∀ i j x, x ∈ X i → x ∈ X j → i = j := fun i j x h1 h2 => by
    by_contra hne; exact Set.disjoint_left.mp (hd i j hne) h1 h2
  -- a vertex with neighbours in three disjoint sets is in the core
  have hub : ∀ v, (∀ i, Attached (coreG e e') v (X i)) → ∃ a, v = .inl a := by
    rintro (a | w) hv
    · exact ⟨a, rfl⟩
    · exfalso
      choose y hy hadj using hv
      have hy' : ∀ i, y i = .inl (e w) ∨ y i = .inl (e' w) := fun i => by
        have := hadj i
        rcases hi : y i with c | w'
        · rw [hi] at this
          exact this.imp (congrArg _) (congrArg _)
        · rw [hi] at this; exact this.elim
      have hinj : Function.Injective y := fun i j hij => hdis i j (y i) (hy i) (hij ▸ hy j)
      have hc : Fintype.card (Fin t) ≤ ({.inl (e w), .inl (e' w)} : Finset (A ⊕ W)).card := by
        rw [← card_univ, ← card_image_of_injective _ hinj]
        refine card_le_card fun z hz => ?_
        obtain ⟨i, -, rfl⟩ := mem_image.mp hz
        simpa using hy' i
      have := hc.trans (card_insert_le _ _)
      simp at this
      omega
  obtain ⟨a, rfl⟩ := hub a fun i => (hX i).2.2.2.1
  obtain ⟨b, rfl⟩ := hub b fun i => (hX i).2.2.2.2
  have hab' : a ≠ b := fun h => hab (congrArg _ h)
  let Y : Finset (A ⊕ W) := ((univ.erase a).erase b).image Sum.inl ∪
    (univ.filter fun w => (coreG e e').Adj (.inl a) (.inr w) ∧
      (coreG e e').Adj (.inl b) (.inr w)).image Sum.inr
  have hY : ∀ i, ∃ y ∈ X i, y ∈ Y := by
    intro i
    obtain ⟨ha, hb, hc, ⟨p, hp, hap⟩, ⟨q, hq, hbq⟩⟩ := hX i
    by_cases hcore : ∃ c, Sum.inl c ∈ X i
    · obtain ⟨c, hc⟩ := hcore
      refine ⟨_, hc, mem_union_left _ (mem_image_of_mem _ ?_)⟩
      simp only [mem_erase, mem_univ, and_true]
      exact ⟨fun h => hb (h ▸ hc), fun h => ha (h ▸ hc)⟩
    · have hpq : p = q := by
        rcases (hc p hp q hq).cases_head with h | ⟨r, hr, -⟩
        · exact h
        · exfalso
          rcases p with p | p
          · exact hcore ⟨p, hp⟩
          · rcases r with r | r
            · exact hcore ⟨r, hr.2⟩
            · exact hr.1
      subst hpq
      rcases p with p | p
      · exact absurd ⟨p, hp⟩ hcore
      · exact ⟨_, hp, mem_union_right _ (mem_image_of_mem _ (by simpa using ⟨hap, hbq⟩))⟩
  choose y hyX hyY using hY
  have hinj : Function.Injective y := fun i j hij => hdis i j (y i) (hyX i) (hij ▸ hyX j)
  have h1 : t ≤ Y.card := by
    have := card_le_card (s := univ.image y) (t := Y) fun z hz => by
      obtain ⟨i, -, rfl⟩ := mem_image.mp hz; exact hyY i
    rwa [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at this
  have h2 : Y.card ≤ ((univ.erase a).erase b).card + m :=
    (card_union_le _ _).trans (add_le_add card_image_le (card_image_le.trans (hm a b hab')))
  have h3 : 1 < Fintype.card A := Fintype.one_lt_card_iff.mpr ⟨a, b, hab'⟩
  rw [card_erase_of_mem (by simp [hab'.symm]), card_erase_of_mem (mem_univ _), card_univ] at h2
  omega

end Core

/-! ### The lists -/

/-- A list made of blocks of `s` colours: colour `c` has block `c / s`, one of six. -/
def blocks (s : ℕ) (P : ℕ → Prop) [DecidablePred P] : Finset ℕ :=
  (range (6 * s)).filter fun c => P (c / s)

theorem card_blocks {s : ℕ} (P : ℕ → Prop) [DecidablePred P] :
    (blocks s P).card = ((range 6).filter P).card * s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [blocks]
  have hdiv : ∀ q r, r < s → (q * s + r) / s = q := fun q r h => by
    rw [mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt h, add_zero]
  have hc : ((range 6).filter P).card * s = ((range 6).filter P ×ˢ range s).card := by simp
  rw [hc]
  refine card_nbij' (fun c => (c / s, c % s)) (fun p => p.1 * s + p.2) ?_ ?_ ?_ ?_
  · intro c hc
    have hc := mem_filter.mp hc
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_, hc.2⟩, mem_range.mpr (Nat.mod_lt _ hs)⟩
    exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact mem_range.mp hc.1)
  · rintro ⟨q, r⟩ h
    obtain ⟨h1, h2⟩ := mem_product.mp h
    obtain ⟨h1, h3⟩ := mem_filter.mp h1
    have h1 := mem_range.mp h1
    have h2 := mem_range.mp h2
    dsimp only at h1 h2 h3 ⊢
    refine mem_filter.mpr ⟨mem_range.mpr ?_, by rw [hdiv q r h2]; exact h3⟩
    calc q * s + r < q * s + s := by omega
      _ = (q + 1) * s := by ring
      _ ≤ 6 * s := Nat.mul_le_mul_right _ h1
  · intro c _
    exact Nat.div_add_mod' c s
  · rintro ⟨q, r⟩ h
    have h2 := mem_range.mp (mem_product.mp h).2
    dsimp only at h2 ⊢
    rw [hdiv q r h2, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]

/-- Block `q` has type `q / 2`. Group `i` misses type `i`. -/
abbrev inA (i : Fin 3) (q : ℕ) : Prop := q / 2 ≠ i

/-- The lists of the middle vertices between the groups `i` and `l`. -/
abbrev inW (i l : Fin 3) (b : Bool) (q : ℕ) : Prop :=
  if i = l then q / 2 ≠ i else (q / 2 ≠ i ∧ q / 2 ≠ l) ∨ q % 2 = b.toNat

theorem card_inA (s : ℕ) (i : Fin 3) : (blocks s (inA i)).card = 4 * s := by
  rw [card_blocks]; congr 1; revert i; decide

theorem card_inW (s : ℕ) (i l : Fin 3) (b : Bool) : (blocks s (inW i l b)).card = 4 * s := by
  rw [card_blocks]; congr 1; revert i l b; decide

/-- In group `i` the type is `i + 1` (flag `true`) or `i + 2`. -/
abbrev flag (i : Fin 3) (q : ℕ) : Bool := decide (q / 2 = ((i + 1 : Fin 3) : ℕ))

/-- The bound for the gain of a pair, by groups and flags, for the two halves together. -/
def gain (i l : Fin 3) (b c : Bool) : ℕ :=
  if i = l then (if b = c then 2 else 0) else if b = c then 1 else 2

/-- The number of blocks found among two colours. -/
theorem gain_blocks : ∀ i l : Fin 3, ∀ q ∈ range 6, ∀ r ∈ range 6, inA i q → inA l r →
    4 ≤ gain i l (flag i q) (flag l r) +
      ∑ b : Bool, ((if inW i l b q then 1 else 0) + if inW i l b r then 1 else 0) := by
  decide

/-- The same when the two colours agree. -/
theorem gain_blocks_eq : ∀ i l : Fin 3, ∀ q ∈ range 6, inA i q → inA l q →
    4 ≤ gain i l (flag i q) (flag l q) + ∑ b : Bool, (if inW i l b q then 1 else 0) := by
  decide

theorem mem_blocks {s c : ℕ} {P : ℕ → Prop} [DecidablePred P] :
    c ∈ blocks s P ↔ c < 6 * s ∧ P (c / s) := by simp [blocks]

/-- The choices left at the two kinds of middle vertices of a pair. -/
theorem pair_le {s : ℕ} {i l : Fin 3} {x y : ℕ} (hx : x ∈ blocks s (inA i))
    (hy : y ∈ blocks s (inA l)) :
    ∑ b : Bool, (blocks s (inW i l b) \ {x, y}).card + 4
      ≤ 2 * (4 * s) + gain i l (flag i (x / s)) (flag l (y / s)) := by
  obtain ⟨hx6, hx⟩ := mem_blocks.mp hx
  obtain ⟨hy6, hy⟩ := mem_blocks.mp hy
  have hq : x / s ∈ range 6 := mem_range.mpr (Nat.div_lt_of_lt_mul (by rwa [mul_comm]))
  have hr : y / s ∈ range 6 := mem_range.mpr (Nat.div_lt_of_lt_mul (by rwa [mul_comm]))
  have hc : ∀ b, (blocks s (inW i l b) \ {x, y}).card
      + ∑ z ∈ {x, y}, (if inW i l b (z / s) then 1 else 0) = 4 * s := by
    intro b
    rw [← card_inW s i l b, ← card_sdiff_add_card_inter (blocks s (inW i l b)) {x, y}]
    congr 1
    rw [inter_comm, ← filter_mem_eq_inter, card_filter]
    refine sum_congr rfl fun z hz => ?_
    have hz6 : z < 6 * s := by
      rcases mem_insert.mp hz with rfl | hz
      · exact hx6
      · exact mem_singleton.mp hz ▸ hy6
    simp only [mem_blocks, hz6, true_and]
  have h1 := hc true
  have h2 := hc false
  by_cases hxy : x = y
  · subst hxy
    have := gain_blocks_eq i l _ hq hx hy
    rw [Fintype.sum_bool] at this ⊢
    simp only [pair_eq_singleton, sum_singleton] at h1 h2 ⊢
    omega
  · have := gain_blocks i l _ hq _ hr hx hy
    rw [Fintype.sum_bool] at this ⊢
    rw [sum_pair hxy] at h1 h2
    omega

/-! ### The total gain -/

/-- Sum a function of a flag. -/
theorem sum_flag {ν : ℕ} (f : Fin ν → Bool) (F : Bool → ℝ) :
    ∑ r, F (f r) = (univ.filter fun r => f r = true).card * F true
      + (ν - (univ.filter fun r => f r = true).card) * F false := by
  have h : ∀ r, F (f r) = F false + if f r = true then F true - F false else 0 := by
    intro r; cases f r <;> simp
  simp_rw [h]
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, nsmul_eq_mul]
  ring

/-- **At most `8/9` of the full gain `18ν²` can be reached.** -/
theorem sum_gain_le {ν : ℕ} (f : Fin 3 × Fin ν → Bool) :
    ∑ a, ∑ b, (gain a.1 b.1 (f a) (f b) : ℝ) ≤ 16 * (ν : ℝ) ^ 2 := by
  let p : Fin 3 → ℝ := fun i => (univ.filter fun r => f (i, r) = true).card
  have h0 : ∀ i, 0 ≤ p i := fun i => Nat.cast_nonneg _
  have h1 : ∀ i, p i ≤ ν := fun i => by
    have := card_filter_le (univ : Finset (Fin ν)) fun r => f (i, r) = true
    rw [card_univ, Fintype.card_fin] at this
    exact Nat.cast_le.mpr this
  have key : ∑ a, ∑ b, (gain a.1 b.1 (f a) (f b) : ℝ) = ∑ i, ∑ l,
      (p i * (p l * gain i l true true + (ν - p l) * gain i l true false)
        + (ν - p i) * (p l * gain i l false true + (ν - p l) * gain i l false false)) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    simp_rw [Fintype.sum_prod_type]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_congr rfl fun r _ => sum_flag (fun r' => f (l, r')) fun c => (gain i l (f (i, r)) c : ℝ)]
    exact sum_flag (fun r => f (i, r))
      fun c => p l * (gain i l c true : ℝ) + (ν - p l) * (gain i l c false : ℝ)
  rw [key]
  simp only [Fin.sum_univ_three, gain]
  norm_num [Fin.ext_iff]
  have a0 := h0 0; have a1 := h0 1; have a2 := h0 2
  have b0 := h1 0; have b1 := h1 1; have b2 := h1 2
  generalize p 0 = x at *
  generalize p 1 = y at *
  generalize p 2 = z at *
  generalize (ν : ℝ) = n at *
  rcases (a0.trans b0).eq_or_lt with hn | hn
  · subst hn
    have hx := le_antisymm b0 a0; have hy := le_antisymm b1 a1; have hz := le_antisymm b2 a2
    subst hx hy hz; norm_num
  · have e1 : 0 ≤ x * y * z := by positivity
    have e2 : 0 ≤ (n - x) * (n - y) * (n - z) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr b0) (sub_nonneg.mpr b1)) (sub_nonneg.mpr b2)
    have e3 : 0 ≤ n * (x * (n - x) + y * (n - y) + z * (n - z)) := by
      have := mul_nonneg a0 (sub_nonneg.mpr b0); have := mul_nonneg a1 (sub_nonneg.mpr b1)
      have := mul_nonneg a2 (sub_nonneg.mpr b2); positivity
    refine le_of_mul_le_mul_left ?_ hn
    nlinarith

/-! ### The graph and the comparison -/

/-- The core: three groups of `ν` vertices. -/
abbrev CoreV (ν : ℕ) : Type := Fin 3 × Fin ν

/-- The middle vertices: `2μ` for every ordered pair, in two halves. -/
abbrev MidV (ν μ : ℕ) : Type := (CoreV ν × CoreV ν) × (Fin μ × Bool)

/-- The graph. -/
abbrev orderedG (ν μ : ℕ) : SimpleGraph (CoreV ν ⊕ MidV ν μ) :=
  coreG (fun w : MidV ν μ => w.1.1) fun w => w.1.2

/-- The lists. -/
def orderedL (s ν μ : ℕ) : ListAssignment (CoreV ν ⊕ MidV ν μ) :=
  Sum.elim (fun a => blocks s (inA a.1)) fun w => blocks s (inW w.1.1.1 w.1.2.1 w.2.2)

theorem card_orderedL (s ν μ : ℕ) : IsNListAssignment (orderedL s ν μ) (4 * s) := by
  rintro (a | w)
  · exact card_inA _ _
  · exact card_inW _ _ _ _

theorem card_MidV (ν μ : ℕ) : Fintype.card (MidV ν μ) = 18 * ν ^ 2 * μ := by
  simp; ring

/-- The colourings from the lists `orderedL`. -/
theorem col_orderedL_le {s : ℕ} (hs : 1 ≤ s) (ν μ : ℕ) :
    ((orderedG ν μ).col (orderedL s ν μ) : ℝ) ≤ ((4 * s : ℕ) : ℝ) ^ (3 * ν)
      * ((4 * s - 2 : ℝ) ^ (18 * ν ^ 2 * μ) * Real.exp (16 * ν ^ 2 * μ / (4 * s - 2))) := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  set K : ℝ := 4 * s - 2 with hK
  have hK0 : 0 < K := by linarith
  rw [col_coreG]
  push_cast
  have hcard : (Fintype.piFinset fun a : CoreV ν => orderedL s ν μ (.inl a)).card
      = (4 * s) ^ (3 * ν) := by
    rw [Fintype.card_piFinset, prod_congr rfl fun a _ => card_orderedL s ν μ (.inl a)]
    simp
  have key : ∀ x ∈ Fintype.piFinset fun a : CoreV ν => orderedL s ν μ (.inl a),
      ∏ w : MidV ν μ, ((orderedL s ν μ (.inr w) \ {x w.1.1, x w.1.2}).card : ℝ)
        ≤ K ^ (18 * ν ^ 2 * μ) * Real.exp (16 * ν ^ 2 * μ / K) := by
    intro x hx
    rw [Fintype.mem_piFinset] at hx
    let c : MidV ν μ → ℝ := fun w => ((orderedL s ν μ (.inr w) \ {x w.1.1, x w.1.2}).card : ℝ)
    have h1 : ∀ w, c w ≤ K * Real.exp ((c w - K) / K) := fun w => by
      have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((c w - K) / K)) hK0.le
      have e : K * ((c w - K) / K + 1) = c w := by field_simp; ring
      rwa [e] at this
    have h2 : ∑ w, (c w - K) ≤ 16 * ν ^ 2 * μ := by
      rw [Fintype.sum_prod_type]
      have h3 : ∀ q : CoreV ν × CoreV ν, ∑ u : Fin μ × Bool, (c (q, u) - K)
          ≤ μ * (gain q.1.1 q.2.1 (flag q.1.1 (x q.1 / s)) (flag q.2.1 (x q.2 / s)) : ℝ) := by
        intro q
        rw [Fintype.sum_prod_type]
        have h4 : ∀ u : Fin μ, ∑ b : Bool, (c (q, u, b) - K)
            ≤ (gain q.1.1 q.2.1 (flag q.1.1 (x q.1 / s)) (flag q.2.1 (x q.2 / s)) : ℝ) := by
          intro u
          have h5 := pair_le (hx q.1) (hx q.2)
          have h6 : (∑ b : Bool, c (q, u, b)) + 4 ≤ 2 * (4 * s)
              + (gain q.1.1 q.2.1 (flag q.1.1 (x q.1 / s)) (flag q.2.1 (x q.2 / s)) : ℝ) := by
            have h6 := (Nat.cast_le (α := ℝ)).mpr h5
            push_cast at h6
            exact h6
          rw [Fintype.sum_bool] at h6 ⊢
          linarith
        refine (sum_le_sum fun u _ => h4 u).trans ?_
        simp
      refine (sum_le_sum fun q _ => h3 q).trans ?_
      rw [← mul_sum, Fintype.sum_prod_type]
      have := sum_gain_le (ν := ν) fun a => flag a.1 (x a / s)
      have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) μ)
      linarith
    calc ∏ w, c w ≤ ∏ w, K * Real.exp ((c w - K) / K) :=
          prod_le_prod₀ (fun w _ => Nat.cast_nonneg _) fun w _ => h1 w
      _ = K ^ (18 * ν ^ 2 * μ) * Real.exp ((∑ w, (c w - K)) / K) := by
          rw [prod_mul_distrib, prod_const, card_univ, card_MidV, ← Real.exp_sum, sum_div]
      _ ≤ _ := by gcongr
  refine (sum_le_sum key).trans ?_
  rw [sum_const, hcard, nsmul_eq_mul]
  push_cast
  exact le_rfl

/-- **The graph is not `4s`-ECC.** -/
theorem not_eccAt_core {s ν μ : ℕ} (hs : 5 ≤ s) (hν : 1 ≤ ν)
    (h : 3 * ((4 * s : ℕ) : ℝ) * Real.log (4 * s : ℕ) ≤ μ * ν) :
    ¬ (orderedG ν μ).ECCAt (4 * s) := by
  intro hE
  have : Nonempty (CoreV ν) := ⟨(0, ⟨0, hν⟩)⟩
  have h1 := le_colConst_coreG (fun w : MidV ν μ => w.1.1) (fun w => w.1.2) (4 * s)
  have h2 := h1.trans (hE _ (card_orderedL s ν μ))
  rw [card_MidV] at h2
  have h3 : ((4 * s : ℕ) : ℝ) * ((4 * s : ℕ) - 1) ^ (18 * ν ^ 2 * μ)
      ≤ (orderedG ν μ).col (orderedL s ν μ) := by
    have : ((4 * s : ℕ) : ℝ) - 1 = ((4 * s - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [this]; exact_mod_cast h2
  have h4 := h3.trans (col_orderedL_le (by omega) ν μ)
  have hk : (20 : ℝ) ≤ (4 * s : ℕ) := by exact_mod_cast (by omega : 20 ≤ 4 * s)
  have e : (4 * s - 2 : ℝ) = (4 * s : ℕ) - 2 := by push_cast; ring
  rw [e] at h4
  generalize ((4 * s : ℕ) : ℝ) = k at *
  have hν' : (1 : ℝ) ≤ ν := by exact_mod_cast hν
  have hlog : 0 < Real.log k := Real.log_pos (by linarith)
  -- `k - 1 ≥ (k - 2) exp (1 / (k - 1))`
  have h5 : (k - 2) * Real.exp (1 / (k - 1)) ≤ k - 1 := by
    have h6 := Real.add_one_le_exp (-(1 / (k - 1)))
    have h7 : -(1 / (k - 1)) + 1 = (k - 2) / (k - 1) := by
      field_simp [show k - 1 ≠ 0 by linarith]; ring
    rw [h7, Real.exp_neg, div_le_iff₀ (by linarith), inv_mul_eq_div,
      le_div_iff₀ (Real.exp_pos _)] at h6
    exact h6
  have h6 : (k - 2) ^ (18 * ν ^ 2 * μ) * Real.exp (18 * ν ^ 2 * μ / (k - 1))
      ≤ (k - 1) ^ (18 * ν ^ 2 * μ) := by
    have := pow_le_pow_left₀ (mul_nonneg (by linarith) (Real.exp_pos _).le) h5 (18 * ν ^ 2 * μ)
    rw [mul_pow, ← Real.exp_nat_mul] at this
    convert this using 3
    push_cast; ring
  have hP : 0 < (k - 2) ^ (18 * ν ^ 2 * μ) := pow_pos (by linarith) _
  have h7 : k * Real.exp (18 * ν ^ 2 * μ / (k - 1))
      ≤ k ^ (3 * ν) * Real.exp (16 * ν ^ 2 * μ / (k - 2)) := by
    refine le_of_mul_le_mul_left ?_ hP
    have := (mul_le_mul_of_nonneg_left h6 (by linarith : (0 : ℝ) ≤ k)).trans h4
    linarith
  have h8 : Real.log k + 18 * ν ^ 2 * μ / (k - 1)
      ≤ 3 * ν * Real.log k + 16 * ν ^ 2 * μ / (k - 2) := by
    have := Real.log_le_log (mul_pos (by linarith) (Real.exp_pos _)) h7
    rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul (pow_pos (by linarith) _).ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_pow] at this
    push_cast at this
    exact this
  have h9 : 3 * ν * Real.log k ≤ ν ^ 2 * μ / k := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ ν)]
  have h10 : 1 / k + 16 / (k - 2) ≤ 18 / (k - 1) := by
    rw [div_add_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by nlinarith) (by linarith)]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ k - 20) (by linarith : (0 : ℝ) ≤ k),
      mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ k - 20) (by linarith : (0 : ℝ) ≤ k))
        (by linarith : (0 : ℝ) ≤ k)]
  have h11 := mul_le_mul_of_nonneg_left h10 (by positivity : (0 : ℝ) ≤ ν ^ 2 * μ)
  have e1 : (ν : ℝ) ^ 2 * μ * (1 / k + 16 / (k - 2)) = ν ^ 2 * μ / k + 16 * ν ^ 2 * μ / (k - 2) := by
    ring
  have e2 : (ν : ℝ) ^ 2 * μ * (18 / (k - 1)) = 18 * ν ^ 2 * μ / (k - 1) := by ring
  rw [e1, e2] at h11
  linarith

/-- The graph has no `K₂,ₜ` as a topological minor when `t ≥ 3ν + 4μ - 1`. -/
theorem not_isTopMinor_orderedG {ν μ t : ℕ} (ht3 : 3 ≤ t) (ht : 3 * ν + 4 * μ ≤ t + 1) :
    ¬ IsTopMinor (completeBipartiteGraph (Fin 2) (Fin t)) (orderedG ν μ) := by
  intro h
  have h1 := le_of_hasTop_coreG (m := 4 * μ) ht3 ?_ (HasTopK2t.of_isTopMinor h)
  · simp at h1; omega
  · intro a b hab
    have hsub : (univ.filter fun w => (orderedG ν μ).Adj (.inl a) (.inr w) ∧
        (orderedG ν μ).Adj (.inl b) (.inr w))
        ⊆ (univ : Finset (Bool × Fin μ × Bool)).image
          fun u => ((if u.1 then (a, b) else (b, a)), u.2) := by
      rintro ⟨⟨c, d⟩, u⟩ hw
      obtain ⟨h1, h2⟩ := (mem_filter.mp hw).2
      change a = c ∨ a = d at h1
      change b = c ∨ b = d at h2
      rw [mem_image]
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hab
      · exact ⟨(true, u), mem_univ _, rfl⟩
      · exact ⟨(false, u), mem_univ _, rfl⟩
      · exact absurd rfl hab
    refine ((card_le_card hsub).trans card_image_le).trans ?_
    simp; omega

/-- **For `k ≥ 20` divisible by four with `200 k log k ≤ t²`, excluding `K₂,ₜ` as a topological minor
does not give `k`-ECC.** -/
theorem exists_not_eccAt_of_log {k t : ℕ} (hk : 20 ≤ k) (h4 : 4 ∣ k)
    (h : 200 * (k : ℝ) * Real.log k ≤ (t : ℝ) ^ 2) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      ¬ IsTopMinor (completeBipartiteGraph (Fin 2) (Fin t)) G ∧ ¬ G.ECCAt k := by
  obtain ⟨s, rfl⟩ := h4
  have hkR : (20 : ℝ) ≤ (4 * s : ℕ) := by exact_mod_cast hk
  have hlog : 1 ≤ Real.log (4 * s : ℕ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have ht : 63 ≤ t := by
    by_contra! hlt
    have h1 : (t : ℝ) ≤ 62 := by exact_mod_cast (by omega : t ≤ 62)
    have h2 : (t : ℝ) ^ 2 ≤ 62 ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
    nlinarith
  refine ⟨_, inferInstance, inferInstance, orderedG (t / 6) (t / 8), inferInstance,
    not_isTopMinor_orderedG (by omega) (by omega), not_eccAt_core (by omega) (by omega) ?_⟩
  have h1 : (t : ℝ) ≤ 7 * (t / 6 : ℕ) := by exact_mod_cast (by omega : t ≤ 7 * (t / 6))
  have h2 : (t : ℝ) ≤ 9 * (t / 8 : ℕ) := by exact_mod_cast (by omega : t ≤ 9 * (t / 8))
  have h3 : (t : ℝ) * t ≤ 9 * (t / 8 : ℕ) * (7 * (t / 6 : ℕ)) :=
    mul_le_mul h2 h1 (Nat.cast_nonneg _) (by positivity)
  nlinarith

/-- **The threshold for topological minors is at least of order `t² / log t`.** -/
theorem sq_lt_of_threshold_top {K t : ℕ} (hK : 17 ≤ K)
    (h : ∀ k ≥ K, ClassECCAt
      (fun G => ¬ IsTopMinor (completeBipartiteGraph (Fin 2) (Fin t)) G) k) :
    (t : ℝ) ^ 2 < 200 * ((K : ℝ) + 3) * Real.log (K + 3) := by
  by_contra! ht
  let k := 4 * ((K + 3) / 4)
  have hk1 : K ≤ k := by omega
  have hk2 : k ≤ K + 3 := by omega
  have hkR : (k : ℝ) ≤ K + 3 := by exact_mod_cast hk2
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  obtain ⟨V, _, _, G, _, hm, hn⟩ := exists_not_eccAt_of_log (k := k) (t := t) (by omega)
    (Dvd.intro _ rfl) (le_trans (by
      have := Real.log_le_log (by linarith) hkR
      have := Real.log_nonneg hk0
      gcongr) ht)
  exact hn (h k hk1 G hm)

end Outerplanar.Wecc.Dichotomy

#print axioms Outerplanar.Wecc.Dichotomy.not_eccAt_core
#print axioms Outerplanar.Wecc.Dichotomy.exists_not_eccAt_of_log
#print axioms Outerplanar.Wecc.Dichotomy.sq_lt_of_threshold_top
