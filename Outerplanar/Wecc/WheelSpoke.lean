/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.WheelRatio

/-!
# Wheels with a replaced spoke: the constant masses

The wheel with hub `none`, rim `some 0, …, some (p + 1)` (`q = p + 2` rim vertices), every rim edge
replaced by a path and also the spoke to the last rim vertex `r = some (Fin.last (p + 1))`.
The kept graph `starS p` has the other spokes only.

* `starS p`, `spU p`, `spV p`, `wheelSpoke p m` — the graph: edge `none` is the spoke, edge `some j`
  the rim edge from `j` to `j + 1`;
* `sum_piFinset_snoc'` — splitting off the last coordinate of a tuple;
* `path_sum` — the sum over the colourings of a path of the product of `a J + d I` entries is
  `n (n a + d)`;
* `sum_cCols_starS` — the constant colourings of the kept graph: a hub colour `b`, rim colours
  `≠ b`, and any colour at `r`;
* `spoke_mass` — the constant mass with strip factors `f j` and the spoke weights `D, A`:
  `k (A n (a_P + d_P) + D a_{p} a_{p+1} n (n a_Q + d_Q))`, `P = ∏ f`, `Q` the product of the factors
  of the strips away from `r`.

## Provenance

`ai_research_notes/k24free/FABLE_WHEELS.md`, §5.1 (Lemma R′), used in
`ai_research_notes/k24free/FABLE_CHAINS.md`, §5 (Theorem W★ with a replaced spoke); refereed in
`ai_research_notes/k24free/REFEREE_WHEELS.md` and `ai_research_notes/k24free/REFEREE_CHAINS.md`
(2026-12 AI research collaboration on this repository).

Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc

open Finset

/-- The kept edges with the spoke to the last rim vertex removed. -/
def starS (p : ℕ) : SimpleGraph (Option (Fin (p + 2))) where
  Adj a b := a.isNone ≠ b.isNone ∧ a ≠ some (Fin.last (p + 1)) ∧ b ≠ some (Fin.last (p + 1))
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (p : ℕ) : DecidableRel (starS p).Adj := fun a b =>
  inferInstanceAs (Decidable (a.isNone ≠ b.isNone ∧ a ≠ some (Fin.last (p + 1)) ∧
    b ≠ some (Fin.last (p + 1))))

/-- First ends: the hub for the spoke, `j` for rim edge `j`. -/
def spU (p : ℕ) (i : Option (Fin (p + 2))) : Option (Fin (p + 2)) := i.elim none some

/-- Second ends: the last rim vertex for the spoke, `j + 1` for rim edge `j`. -/
def spV (p : ℕ) (i : Option (Fin (p + 2))) : Option (Fin (p + 2)) :=
  i.elim (some (Fin.last (p + 1))) (fun j => some (finRotate (p + 2) j))

/-- **The wheel with every rim edge and the spoke to the last rim vertex replaced by paths.** -/
abbrev wheelSpoke (p : ℕ) (m : Option (Fin (p + 2)) → ℕ) :
    SimpleGraph (SubV (Option (Fin (p + 2))) (Option (Fin (p + 2))) m) :=
  subdivG (starS p) (spU p) (spV p) m

/-! ### Sums over tuples -/

theorem sum_piFinset_snoc' {q : ℕ} (S : Fin (q + 1) → Finset ℕ) (G : (Fin (q + 1) → ℕ) → ℝ) :
    ∑ c ∈ Fintype.piFinset S, G c
      = ∑ c' ∈ Fintype.piFinset (fun i : Fin q => S i.castSucc), ∑ y ∈ S (Fin.last q),
          G (Fin.snoc c' y : Fin (q + 1) → ℕ) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p => (Fin.snoc p.1 p.2 : Fin (q + 1) → ℕ))
    (fun c => (Fin.init c, c (Fin.last q))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨c', y⟩ hp
    simp only [mem_product, Fintype.mem_piFinset] at hp
    rw [Fintype.mem_piFinset]
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hp.2
    · simpa using hp.1 j
  · intro c hc
    rw [Fintype.mem_piFinset] at hc
    simp only [mem_product, Fintype.mem_piFinset]
    exact ⟨fun j => hc _, hc _⟩
  · rintro ⟨c', y⟩ _
    simp
  · intro c _
    simp
  · intro _ _
    rfl

/-- **The open path sum** (with a weight on the last vertex). -/
theorem path_sum_g {n : ℕ} {X : Finset ℕ} (hX : X.card = n) :
    ∀ (p : ℕ) (f : Fin p → JIp (n : ℝ)) (g : ℕ → ℝ),
      ∑ c ∈ Fintype.piFinset (fun _ : Fin (p + 1) => X),
          (∏ i, (f i).val (c i.castSucc) (c i.succ)) * g (c (Fin.last p))
        = ∑ x ∈ X, ∑ y ∈ X, (∏ i, f i).val x y * g y
  | 0, f, g => by
    rw [sum_piFinset_snoc', Fintype.piFinset_of_isEmpty, Fintype.sum_unique]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.sum_eq_single y]
    · simp only [JIp.val, JIp.one_a, JIp.one_d, Finset.univ_eq_empty, Finset.prod_empty,
        ite_true, zero_add, one_mul]
      exact congrArg g (Fin.snoc_last (α := fun _ => ℕ) _ _)
    · intro x _ hxy
      simp [JIp.val, JIp.one_a, Ne.symm hxy]
    · intro h; exact absurd hy h
  | p + 1, f, g => by
    rw [sum_piFinset_snoc']
    have h1 : ∀ c' : Fin (p + 1) → ℕ, ∑ y ∈ X,
        (∏ i : Fin (p + 1), (f i).val ((Fin.snoc c' y : Fin (p + 2) → ℕ) i.castSucc)
          ((Fin.snoc c' y : Fin (p + 2) → ℕ) i.succ)) * g ((Fin.snoc c' y : Fin (p + 2) → ℕ)
            (Fin.last (p + 1)))
        = (∏ i : Fin p, (f i.castSucc).val (c' i.castSucc) (c' i.succ)) *
          (fun z => ∑ y ∈ X, (f (Fin.last p)).val z y * g y) (c' (Fin.last p)) := by
      intro c'
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.succ_castSucc, Fin.succ_last]
      ring
    have ih := path_sum_g hX p (fun i => f i.castSucc)
      (fun z => ∑ y ∈ X, (f (Fin.last p)).val z y * g y)
    beta_reduce at ih ⊢
    rw [Finset.sum_congr rfl fun c' _ => h1 c', ih]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Fin.prod_univ_castSucc (f := f), ← sum_val_mul hX _ _ hx hy, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring

/-- The sum of all entries of `a J + d I`. -/
theorem sum_sum_val {n : ℕ} {X : Finset ℕ} (hX : X.card = n) (x : JIp (n : ℝ)) :
    ∑ c ∈ X, ∑ e ∈ X, x.val c e = (n : ℝ) * ((n : ℝ) * x.a + x.d) := by
  have h : ∀ c ∈ X, ∑ e ∈ X, x.val c e = (n : ℝ) * x.a + x.d := by
    intro c hc
    unfold JIp.val
    rw [Finset.sum_add_distrib, Finset.sum_const, hX, nsmul_eq_mul, Finset.sum_ite_eq X c,
      ite_eq_left hc]
  rw [Finset.sum_congr rfl h, Finset.sum_const, hX, nsmul_eq_mul]

theorem path_sum {n : ℕ} {X : Finset ℕ} (hX : X.card = n) (p : ℕ) (f : Fin p → JIp (n : ℝ)) :
    ∑ c ∈ Fintype.piFinset (fun _ : Fin (p + 1) => X), ∏ i, (f i).val (c i.castSucc) (c i.succ)
      = (n : ℝ) * ((n : ℝ) * (∏ i, f i).a + (∏ i, f i).d) := by
  have := path_sum_g hX p f (fun _ => 1)
  simp only [mul_one] at this
  rw [this, sum_sum_val hX]

/-! ### The constant colourings of the kept graph -/

/-- The colour sets: rim colours `≠ b`, any colour at the last rim vertex. -/
def rimSets (p k b : ℕ) (i : Fin (p + 2)) : Finset ℕ :=
  if i = Fin.last (p + 1) then range k else (range k).erase b

theorem sum_cCols_starS {p k : ℕ} (F : (Option (Fin (p + 2)) → ℕ) → ℝ) :
    ∑ φ ∈ cCols (starS p) k, F φ = ∑ b ∈ range k,
      ∑ c ∈ Fintype.piFinset (rimSets p k b), F (fun o => o.elim b c) := by
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_nbij' (fun x => fun o => o.elim x.1 x.2)
    (fun φ => ⟨φ none, fun j => φ (some j)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨b, c⟩ hx
    rw [mem_sigma, Fintype.mem_piFinset] at hx
    rw [SimpleGraph.mem_colorings_iff]
    have hr : ∀ j, c j ∈ range k := fun j => by
      have := hx.2 j
      unfold rimSets at this
      split_ifs at this
      · exact this
      · exact mem_of_mem_erase this
    have hne : ∀ j, j ≠ Fin.last (p + 1) → c j ≠ b := fun j hj => by
      have := hx.2 j
      unfold rimSets at this
      rw [ite_eq_right hj] at this
      exact ne_of_mem_erase this
    refine ⟨fun o => ?_, fun x y hxy => ?_⟩
    · rcases o with _ | j
      · exact hx.1
      · exact hr j
    · obtain ⟨h1, h2, h3⟩ := hxy
      rcases x with _ | i <;> rcases y with _ | j
      · exact absurd rfl h1
      · exact fun h => hne j (fun e => h3 (by rw [e])) h.symm
      · exact hne i (fun e => h2 (by rw [e]))
      · exact absurd rfl h1
  · intro φ hφ
    rw [SimpleGraph.mem_colorings_iff] at hφ
    rw [mem_sigma, Fintype.mem_piFinset]
    refine ⟨hφ.1 none, fun j => ?_⟩
    unfold rimSets
    split_ifs with hj
    · exact hφ.1 _
    · refine mem_erase.mpr ⟨fun h => ?_, hφ.1 _⟩
      exact hφ.2 (some j) none ⟨by simp, fun e => hj (Option.some_injective _ e), by simp⟩ h
  · rintro ⟨b, c⟩ _
    rfl
  · intro φ _
    funext o
    rcases o with _ | j <;> rfl
  · intro _ _
    rfl

theorem val_ne_right {n : ℝ} (x : JIp n) {c e : ℕ} (h : c ≠ e) : x.val c e = x.a := by
  unfold JIp.val; rw [ite_eq_right h, add_zero]

theorem val_ne_left {n : ℝ} (x : JIp n) {c e : ℕ} (h : c ≠ e) : x.val c e = x.a :=
  val_ne_right x h

/-- The product over the rim edges for a colouring with colour `b` at the last rim vertex. -/
theorem prod_rim_snoc {n : ℝ} {p : ℕ} (f : Fin (p + 2) → JIp n) (c' : Fin (p + 1) → ℕ) {b : ℕ}
    (h0 : c' 0 ≠ b) (hl : c' (Fin.last p) ≠ b) :
    ∏ i, (f i).val ((Fin.snoc c' b : Fin (p + 2) → ℕ) i)
        ((Fin.snoc c' b : Fin (p + 2) → ℕ) (finRotate (p + 2) i))
      = (f (Fin.last p).castSucc).a * (f (Fin.last (p + 1))).a *
        ∏ i : Fin p, (f i.castSucc.castSucc).val (c' i.castSucc) (c' i.succ) := by
  have hr0 : finRotate (p + 2) (Fin.last (p + 1)) = (0 : Fin (p + 1)).castSucc := by
    rw [finRotate_last]; rfl
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  simp only [rot_cs_cs, rot_cs_last, hr0, Fin.snoc_castSucc, Fin.snoc_last]
  rw [val_ne_right _ hl, val_ne_left _ (Ne.symm h0)]
  ring

/-- **The constant mass of the wheel with a replaced spoke.** -/
theorem spoke_mass {p k : ℕ} (f : Fin (p + 2) → JIp (((k - 1 : ℕ)) : ℝ)) (D A : ℝ) :
    ∑ φ ∈ cCols (starS p) k, (if φ none = φ (some (Fin.last (p + 1))) then D else A) *
        ∏ i, (f i).val (φ (some i)) (φ (some (finRotate (p + 2) i)))
      = (k : ℝ) * (A * (((k - 1 : ℕ)) : ℝ) * ((∏ i, f i).a + (∏ i, f i).d) +
          D * ((f (Fin.last p).castSucc).a * (f (Fin.last (p + 1))).a *
            ((((k - 1 : ℕ)) : ℝ) * ((((k - 1 : ℕ)) : ℝ) * (∏ i : Fin p, f i.castSucc.castSucc).a
              + (∏ i : Fin p, f i.castSucc.castSucc).d)))) := by
  rw [sum_cCols_starS]
  have key : ∀ b ∈ range k, ∑ c ∈ Fintype.piFinset (rimSets p k b),
      (if (fun o : Option (Fin (p + 2)) => o.elim b c) none
          = (fun o : Option (Fin (p + 2)) => o.elim b c) (some (Fin.last (p + 1))) then D else A) *
        ∏ i, (f i).val ((fun o : Option (Fin (p + 2)) => o.elim b c) (some i))
          ((fun o : Option (Fin (p + 2)) => o.elim b c) (some (finRotate (p + 2) i)))
      = A * (((k - 1 : ℕ)) : ℝ) * ((∏ i, f i).a + (∏ i, f i).d) +
          D * ((f (Fin.last p).castSucc).a * (f (Fin.last (p + 1))).a *
            ((((k - 1 : ℕ)) : ℝ) * ((((k - 1 : ℕ)) : ℝ) * (∏ i : Fin p, f i.castSucc.castSucc).a
              + (∏ i : Fin p, f i.castSucc.castSucc).d))) := by
    intro b hb
    set X := (range k).erase b with hXdef
    have hX : X.card = k - 1 := by rw [hXdef, card_erase_of_mem hb, card_range]
    have hF : ∀ c : Fin (p + 2) → ℕ,
        (if (fun o : Option (Fin (p + 2)) => o.elim b c) none
          = (fun o : Option (Fin (p + 2)) => o.elim b c) (some (Fin.last (p + 1))) then D else A) *
        ∏ i, (f i).val ((fun o : Option (Fin (p + 2)) => o.elim b c) (some i))
          ((fun o : Option (Fin (p + 2)) => o.elim b c) (some (finRotate (p + 2) i)))
        = (if b = c (Fin.last (p + 1)) then D else A) *
          ∏ i, (f i).val (c i) (c (finRotate (p + 2) i)) := fun c => rfl
    rw [Finset.sum_congr rfl fun c _ => hF c, sum_piFinset_snoc']
    have hS : (fun i : Fin (p + 1) => rimSets p k b i.castSucc) = fun _ => X := by
      funext i
      unfold rimSets
      rw [ite_eq_right (Fin.castSucc_lt_last i).ne]
    have hSl : rimSets p k b (Fin.last (p + 1)) = range k := by
      unfold rimSets; rw [ite_eq_left rfl]
    rw [hS, hSl]
    have hsplit : ∀ c' ∈ Fintype.piFinset (fun _ : Fin (p + 1) => X),
        ∑ y ∈ range k, (if b = (Fin.snoc c' y : Fin (p + 2) → ℕ) (Fin.last (p + 1)) then D else A) *
          ∏ i, (f i).val ((Fin.snoc c' y : Fin (p + 2) → ℕ) i)
            ((Fin.snoc c' y : Fin (p + 2) → ℕ) (finRotate (p + 2) i))
        = D * ((f (Fin.last p).castSucc).a * (f (Fin.last (p + 1))).a *
            ∏ i : Fin p, (f i.castSucc.castSucc).val (c' i.castSucc) (c' i.succ)) +
          A * ∑ y ∈ X, ∏ i, (f i).val ((Fin.snoc c' y : Fin (p + 2) → ℕ) i)
            ((Fin.snoc c' y : Fin (p + 2) → ℕ) (finRotate (p + 2) i)) := by
      intro c' hc'
      rw [Fintype.mem_piFinset] at hc'
      rw [← Finset.add_sum_erase _ _ hb, ← hXdef, Finset.mul_sum]
      congr 1
      · rw [Fin.snoc_last, ite_eq_left rfl,
          prod_rim_snoc f c' (ne_of_mem_erase (hc' 0)) (ne_of_mem_erase (hc' _))]
      · refine Finset.sum_congr rfl fun y hy => ?_
        rw [Fin.snoc_last, ite_eq_right (Ne.symm (ne_of_mem_erase hy))]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, path_sum hX]
    have hc := sum_piFinset_snoc (X := X) (q := p + 1)
      (fun c => ∏ i, (f i).val (c i) (c (finRotate (p + 2) i)))
    beta_reduce at hc
    rw [← hc, cyc_sum hX (p + 1) f]
    ring
  rw [Finset.sum_congr rfl key, Finset.sum_const, card_range, nsmul_eq_mul]

end Outerplanar.Wecc
