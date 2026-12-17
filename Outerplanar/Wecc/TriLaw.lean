/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.K33Label
import Outerplanar.Wecc.K2n

/-!
# A law on the colourings of a triangle

For three `k`-lists `L 0`, `L 1`, `L 2` there is a set `T` of `k (k - 1) (k - 2)` injective triples
`t i ∈ L i` that looks, from every coordinate, like the colourings of a triangle from a constant
list: if the coordinate `h` is fixed to `b ∈ L h`, the pairs of the two other coordinates are
`S₁ × S₂` minus the graph of a bijection `σ : S₁ → S₂` that fixes `S₁ ∩ S₂`, with
`S₁ ⊆ L p`, `S₂ ⊆ L q` of size `k - 1`.

* `exists_triLabel` — **Lemma T**: the three lists have labellings `x i : Λ → L i` with one label
  set that agree on the common colours of `L 0, L 1` and of `L 1, L 2`, and differ by an involution
  `π` on those of `L 0, L 2`. It is read off from the labelling by unit structures used for `K₃,₃`
  (`exists_labelling`); `π` exchanges the two rows of every block;
* `TriLaw` — the property of `T` just described;
* `exists_triLaw` — **Lemma T′**: such a `T` exists, namely the triples of labels `(a, b, c)` with
  `a ≠ b`, `b ≠ c`, `c ≠ π a` and not (`b = π a` and `c = a`);
* `TriLaw.sum_hub`, `TriLaw.sum_coord`, `TriLaw.card` — the sums over `T` that are needed later.

## Provenance

`ai_research_notes/k24free/FABLE_CASE3.md`, §3 (Lemma T, Lemma T′), refereed in
`ai_research_notes/k24free/REFEREE_CASE3.md`, §1 (2026-11 AI research collaboration on this
repository).

Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc

open Finset

/-! ### Lemma T -/

namespace ThreeRoot

/-- The positions of a colour in a unit: equal rows in positions `0, 1` and in positions `1, 2`,
reversed rows in positions `0, 2`. -/
theorem U.mask_rows (u : U) :
    (∀ (a b : Fin u.rows) (c : Fin u.cols), (u.mask 0 a).testBit c = true →
      (u.mask 1 b).testBit c = true → a = b) ∧
    (∀ (a b : Fin u.rows) (c : Fin u.cols), (u.mask 1 a).testBit c = true →
      (u.mask 2 b).testBit c = true → a = b) ∧
    ∀ (a b : Fin u.rows) (c : Fin u.cols), (u.mask 0 a).testBit c = true →
      (u.mask 2 b).testBit c = true → b = a.rev := by
  cases u <;> decide

/-- The involution of the rows of a list of units. -/
theorem exists_rows_inv : ∀ l : List U, ∃ π : Rows l → Rows l, (∀ a, π (π a) = a) ∧
    (∀ a b c, hit l 0 a c → hit l 1 b c → a = b) ∧
    (∀ a b c, hit l 1 a c → hit l 2 b c → a = b) ∧
    ∀ a b c, hit l 0 a c → hit l 2 b c → b = π a
  | [] => ⟨id, fun _ => rfl, fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
  | u :: l => by
    obtain ⟨π, h0, h1, h2, h3⟩ := exists_rows_inv l
    obtain ⟨u1, u2, u3⟩ := u.mask_rows
    refine ⟨Sum.map Fin.rev π, ?_, ?_, ?_, ?_⟩
    · rintro (a | a)
      · exact congrArg Sum.inl (Fin.rev_rev a)
      · exact congrArg Sum.inr (h0 a)
    · rintro (a | a) (b | b) (c | c) ha hb
      · exact congrArg Sum.inl (u1 a b c ha hb)
      all_goals first | exact absurd ha id | exact absurd hb id |
        exact congrArg Sum.inr (h1 a b c ha hb)
    · rintro (a | a) (b | b) (c | c) ha hb
      · exact congrArg Sum.inl (u2 a b c ha hb)
      all_goals first | exact absurd ha id | exact absurd hb id |
        exact congrArg Sum.inr (h2 a b c ha hb)
    · rintro (a | a) (b | b) (c | c) ha hb
      · exact congrArg Sum.inl (u3 a b c ha hb)
      all_goals first | exact absurd ha id | exact absurd hb id |
        exact congrArg Sum.inr (h3 a b c ha hb)

end ThreeRoot

open ThreeRoot in
/-- **Lemma T.** Three `k`-sets have labellings that are consistent on two pairs and differ by an
involution on the third. -/
theorem exists_triLabel {k : ℕ} (L : Fin 3 → Finset ℕ) (hL : ∀ i, (L i).card = k) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (x : Fin 3 → Λ → ℕ) (π : Λ → Λ),
      (∀ i, Function.Injective (x i)) ∧ (∀ i, univ.image (x i) = L i) ∧ (∀ a, π (π a) = a) ∧
      (∀ a b, x 0 a = x 1 b → a = b) ∧ (∀ b c, x 1 b = x 2 c → b = c) ∧
      ∀ a c, x 0 a = x 2 c → c = π a := by
  obtain ⟨Λ, _, _, x, hx, hxL, hfam⟩ := exists_labelling k L hL
  replace hxL : ∀ i, univ.image (x i) = L i := hxL
  obtain ⟨l, eR, χ, hχ, -, hh⟩ := hfam (univ.biUnion L)
  obtain ⟨π, h0, h1, h2, h3⟩ := exists_rows_inv l
  have hm : ∀ i a, x i a ∈ univ.biUnion L := fun i a =>
    mem_biUnion.mpr ⟨i, mem_univ _, by rw [← hxL]; exact mem_image_of_mem _ (mem_univ _)⟩
  have key : ∀ i j a b, x i a = x j b → ∃ c, hit l i (eR a) c ∧ hit l j (eR b) c := by
    intro i j a b hab
    obtain ⟨c, hc, hhc⟩ := hh i a (hm i a)
    obtain ⟨d, hd, hhd⟩ := hh j b (hm j b)
    have : c = d := hχ (hc.trans (hab.trans hd.symm))
    subst this
    exact ⟨c, hhc, hhd⟩
  refine ⟨Λ, inferInstance, inferInstance, x, fun a => eR.symm (π (eR a)), hx, hxL,
    fun a => by simp [h0], fun a b hab => ?_, fun a b hab => ?_, fun a b hab => ?_⟩
  · obtain ⟨c, ha, hb⟩ := key _ _ _ _ hab
    exact eR.injective (h1 _ _ c ha hb)
  · obtain ⟨c, ha, hb⟩ := key _ _ _ _ hab
    exact eR.injective (h2 _ _ c ha hb)
  · obtain ⟨c, ha, hb⟩ := key _ _ _ _ hab
    rw [Equiv.eq_symm_apply]
    exact h3 _ _ c ha hb

/-! ### The law -/

/-- The triples with coordinate `h` equal to `b`, in terms of the two other coordinates: a product
of two `(k - 1)`-sets minus a bijection that fixes the common colours. -/
def HubSlice (k : ℕ) (L : Fin 3 → Finset ℕ) (T : Finset (Fin 3 → ℕ)) (h p q : Fin 3) (b : ℕ) :
    Prop :=
  ∃ (S₁ S₂ : Finset ℕ) (σ : ℕ → ℕ), S₁ ⊆ L p ∧ S₂ ⊆ L q ∧ S₁.card = k - 1 ∧ S₂.card = k - 1 ∧
    Set.BijOn σ S₁ S₂ ∧ (∀ c ∈ S₁, c ∈ S₂ → σ c = c) ∧
    ∀ a c, (∃ t ∈ T, t h = b ∧ t p = a ∧ t q = c) ↔ a ∈ S₁ ∧ c ∈ S₂ ∧ c ≠ σ a

/-- A set of colour triples that looks from every coordinate like the `k`-colourings of a
triangle. -/
structure TriLaw (k : ℕ) (L : Fin 3 → Finset ℕ) (T : Finset (Fin 3 → ℕ)) : Prop where
  mem : ∀ t ∈ T, ∀ i, t i ∈ L i
  inj : ∀ t ∈ T, Function.Injective t
  slice : ∀ h p q : Fin 3, h ≠ p → h ≠ q → p ≠ q → ∀ b ∈ L h, HubSlice k L T h p q b

theorem HubSlice.swap {k : ℕ} {L : Fin 3 → Finset ℕ} {T : Finset (Fin 3 → ℕ)} {h p q : Fin 3}
    {b : ℕ} (H : HubSlice k L T h p q b) : HubSlice k L T h q p b := by
  obtain ⟨S₁, S₂, σ, h1, h2, c1, c2, hσ, hfix, hT⟩ := H
  refine ⟨S₂, S₁, Function.invFunOn σ S₁, h2, h1, c2, c1, ?_, ?_, ?_⟩
  · exact hσ.invOn_invFunOn.symm.bijOn hσ.surjOn.mapsTo_invFunOn hσ.mapsTo
  · intro c hc2 hc1
    have := hσ.injOn.leftInvOn_invFunOn (mem_coe.mpr hc1)
    rwa [hfix c hc1 hc2] at this
  · intro a c
    constructor
    · rintro ⟨t, ht, hb, ha, hc⟩
      obtain ⟨m1, m2, hne⟩ := (hT c a).mp ⟨t, ht, hb, hc, ha⟩
      refine ⟨m2, m1, fun e => hne ?_⟩
      rw [e]
      exact (hσ.surjOn.rightInvOn_invFunOn (mem_coe.mpr m2)).symm
    · rintro ⟨m2, m1, hne⟩
      obtain ⟨t, ht, hb, hc, ha⟩ := (hT c a).mpr ⟨m1, m2, fun e => hne (by
        rw [e]; exact (hσ.injOn.leftInvOn_invFunOn (mem_coe.mpr m1)).symm)⟩
      exact ⟨t, ht, hb, ha, hc⟩

/-- A slice described by labels. -/
theorem hubSlice_of_labels {k : ℕ} {L : Fin 3 → Finset ℕ} {T : Finset (Fin 3 → ℕ)}
    {h p q : Fin 3} {b : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] (hΛ : Fintype.card Λ = k)
    {y z : Λ → ℕ} (hy : Function.Injective y) (hz : Function.Injective z)
    (hyL : ∀ a, y a ∈ L p) (hzL : ∀ a, z a ∈ L q) (u v : Λ) (f : Λ → Λ)
    (hf : ∀ a, a ≠ u → f a ≠ v) (hfinj : ∀ a b, a ≠ u → b ≠ u → f a = f b → a = b)
    (hfix : ∀ a c, a ≠ u → c ≠ v → y a = z c → f a = c)
    (hT : ∀ a c, (∃ t ∈ T, t h = b ∧ t p = a ∧ t q = c) ↔
      ∃ i j, i ≠ u ∧ j ≠ v ∧ j ≠ f i ∧ y i = a ∧ z j = c) :
    HubSlice k L T h p q b := by
  have hne : Nonempty Λ := ⟨u⟩
  have hinv : ∀ a, Function.invFun y (y a) = a := Function.leftInverse_invFun hy
  have hcard : ∀ (w : Λ) (g : Λ → ℕ), Function.Injective g →
      ((univ.erase w).image g).card = k - 1 := fun w g hg => by
    rw [card_image_of_injective _ hg, card_erase_of_mem (mem_univ w), card_univ, hΛ]
  have hmaps : Set.MapsTo (fun c => z (f (Function.invFun y c)))
      (((univ.erase u).image y : Finset ℕ) : Set ℕ) (((univ.erase v).image z : Finset ℕ)) := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (mem_coe.mp hc)
    simp only [hinv]
    exact mem_coe.mpr (mem_image_of_mem _
      (mem_erase.mpr ⟨hf a (mem_erase.mp ha).1, mem_univ _⟩))
  have hinjOn : Set.InjOn (fun c => z (f (Function.invFun y c)))
      (((univ.erase u).image y : Finset ℕ) : Set ℕ) := by
    intro c hc d hd hcd
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (mem_coe.mp hc)
    obtain ⟨a', ha', rfl⟩ := mem_image.mp (mem_coe.mp hd)
    simp only [hinv] at hcd
    rw [hfinj a a' (mem_erase.mp ha).1 (mem_erase.mp ha').1 (hz hcd)]
  refine ⟨(univ.erase u).image y, (univ.erase v).image z, fun c => z (f (Function.invFun y c)),
    ?_, ?_, hcard _ _ hy, hcard _ _ hz, ⟨hmaps, hinjOn, ?_⟩, ?_, ?_⟩
  · intro c hc; obtain ⟨a, -, rfl⟩ := mem_image.mp hc; exact hyL a
  · intro c hc; obtain ⟨a, -, rfl⟩ := mem_image.mp hc; exact hzL a
  · exact Finset.surjOn_of_injOn_of_card_le _ hmaps hinjOn (by rw [hcard _ _ hy, hcard _ _ hz])
  · intro c hc hc'
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hc
    obtain ⟨a', ha', h'⟩ := mem_image.mp hc'
    simp only [hinv]
    rw [hfix a a' (mem_erase.mp ha).1 (mem_erase.mp ha').1 h'.symm, h']
  · intro a c
    rw [hT]
    constructor
    · rintro ⟨i, j, hi, hj, hij, rfl, rfl⟩
      refine ⟨mem_image_of_mem _ (mem_erase.mpr ⟨hi, mem_univ _⟩),
        mem_image_of_mem _ (mem_erase.mpr ⟨hj, mem_univ _⟩), ?_⟩
      simp only [hinv]
      exact fun e => hij (hz e)
    · rintro ⟨ha, hc, hac⟩
      obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hc
      simp only [hinv] at hac
      exact ⟨i, j, (mem_erase.mp hi).1, (mem_erase.mp hj).1, fun e => hac (by rw [e]), rfl, rfl⟩

/-- **Lemma T′.** Three `k`-lists carry a triangle law. -/
theorem exists_triLaw {k : ℕ} (L : Fin 3 → Finset ℕ) (hL : ∀ i, (L i).card = k) :
    ∃ T, TriLaw k L T := by
  classical
  obtain ⟨Λ, _, _, x, π, hx, hxL, hπ, h01, h12, h02⟩ := exists_triLabel L hL
  have hΛ : Fintype.card Λ = k := by
    rw [← hL 0, ← hxL 0, card_image_of_injective _ (hx 0), card_univ]
  have hxm : ∀ i a, x i a ∈ L i := fun i a => by
    rw [← hxL]; exact mem_image_of_mem _ (mem_univ _)
  let P : Λ × Λ × Λ → Prop := fun s =>
    s.1 ≠ s.2.1 ∧ s.2.1 ≠ s.2.2 ∧ s.2.2 ≠ π s.1 ∧ ¬ (s.2.1 = π s.1 ∧ s.2.2 = s.1)
  let col : Λ × Λ × Λ → Fin 3 → ℕ := fun s => ![x 0 s.1, x 1 s.2.1, x 2 s.2.2]
  let T : Finset (Fin 3 → ℕ) := (univ.filter P).image col
  have hTm : ∀ t, t ∈ T ↔ ∃ a b c, P (a, b, c) ∧ col (a, b, c) = t := fun t => by
    simp [T, Prod.exists]
  have hπi : ∀ a b, π a = π b → a = b := fun a b h => by rw [← hπ a, h, hπ]
  -- the three slices
  have s1 : ∀ b ∈ L 1, HubSlice k L T 1 0 2 b := by
    intro b hb
    obtain ⟨b, -, rfl⟩ := mem_image.mp (by rw [hxL]; exact hb : b ∈ univ.image (x 1))
    refine hubSlice_of_labels hΛ (hx 0) (hx 2) (hxm 0) (hxm 2) b b
      (fun a => if π a = b then a else π a) ?_ ?_ ?_ ?_
    · intro a ha; split_ifs with h
      exacts [ha, h]
    · intro a a' ha ha' h
      split_ifs at h with h1 h2 h2
      · exact h
      · exact absurd (by rw [h, hπ] : π a = a') (fun e => ha' (by rw [← e, h1]))
      · exact absurd (by rw [← h, hπ] : π a' = a) (fun e => ha (by rw [← e, h2]))
      · exact hπi _ _ h
    · intro a c _ hc h
      have := h02 a c h
      rw [ite_eq_right (fun e => hc (this.trans e)), this]
    · intro a c
      constructor
      · rintro ⟨t, ht, h1, h0, h2⟩
        obtain ⟨i, j, l, ⟨p1, p2, p3, p4⟩, rfl⟩ := (hTm t).mp ht
        have hj : j = b := hx 1 (by simpa [col] using h1)
        subst hj
        refine ⟨i, l, p1, Ne.symm p2, ?_, by simpa [col] using h0, by simpa [col] using h2⟩
        split_ifs with h
        · exact fun e => p4 ⟨h.symm, e⟩
        · exact p3
      · rintro ⟨i, l, hi, hl, hil, rfl, rfl⟩
        refine ⟨col (i, b, l), (hTm _).mpr ⟨i, b, l, ⟨hi, Ne.symm hl, ?_, ?_⟩, rfl⟩, rfl, rfl, rfl⟩
        · intro e
          by_cases h : π i = b
          · exact hl (e.trans h)
          · exact hil (by rw [ite_eq_right h]; exact e)
        · rintro ⟨h, e⟩
          exact hil (by rw [ite_eq_left h.symm]; exact e)
  have s0 : ∀ b ∈ L 0, HubSlice k L T 0 1 2 b := by
    intro b hb
    obtain ⟨b, -, rfl⟩ := mem_image.mp (by rw [hxL]; exact hb : b ∈ univ.image (x 0))
    refine hubSlice_of_labels hΛ (hx 1) (hx 2) (hxm 1) (hxm 2) b (π b)
      (fun a => if a = π b then b else a) ?_ ?_ ?_ ?_
    · intro a ha; split_ifs with h
      · exact fun e => ha (h.trans e.symm)
      · exact h
    · intro a a' ha ha' h
      split_ifs at h with h1 h2 h2
      · rw [h1, h2]
      · exact absurd h.symm ha'
      · exact absurd h ha
      · exact h
    · intro a c _ hc h
      have := h12 a c h
      rw [ite_eq_right (fun e => hc (this.symm.trans e)), this]
    · intro a c
      constructor
      · rintro ⟨t, ht, h1, h0, h2⟩
        obtain ⟨i, j, l, ⟨p1, p2, p3, p4⟩, rfl⟩ := (hTm t).mp ht
        have hj : i = b := hx 0 (by simpa [col] using h1)
        subst hj
        refine ⟨j, l, Ne.symm p1, p3, ?_, by simpa [col] using h0, by simpa [col] using h2⟩
        split_ifs with h
        · exact fun e => p4 ⟨h, e⟩
        · exact Ne.symm p2
      · rintro ⟨i, l, hi, hl, hil, rfl, rfl⟩
        refine ⟨col (b, i, l), (hTm _).mpr ⟨b, i, l, ⟨Ne.symm hi, ?_, hl, ?_⟩, rfl⟩, rfl, rfl, rfl⟩
        · intro e
          replace e : i = l := e
          by_cases h : i = π b
          · exact hl (e.symm.trans h)
          · exact hil (by rw [ite_eq_right h]; exact e.symm)
        · rintro ⟨h, e⟩
          exact hil (by rw [ite_eq_left h]; exact e)
  have s2 : ∀ b ∈ L 2, HubSlice k L T 2 0 1 b := by
    intro b hb
    obtain ⟨b, -, rfl⟩ := mem_image.mp (by rw [hxL]; exact hb : b ∈ univ.image (x 2))
    refine hubSlice_of_labels hΛ (hx 0) (hx 1) (hxm 0) (hxm 1) (π b) b
      (fun a => if a = b then π b else a) ?_ ?_ ?_ ?_
    · intro a ha; split_ifs with h
      · exact fun e => ha (h.trans e.symm)
      · exact h
    · intro a a' ha ha' h
      split_ifs at h with h1 h2 h2
      · rw [h1, h2]
      · exact absurd h.symm ha'
      · exact absurd h ha
      · exact h
    · intro a c _ hc h
      have := h01 a c h
      rw [ite_eq_right (fun e => hc (this.symm.trans e)), this]
    · intro a c
      constructor
      · rintro ⟨t, ht, h1, h0, h2⟩
        obtain ⟨i, j, l, ⟨p1, p2, p3, p4⟩, rfl⟩ := (hTm t).mp ht
        have hj : l = b := hx 2 (by simpa [col] using h1)
        subst hj
        refine ⟨i, j, fun e => p3 ?_, p2, ?_, by simpa [col] using h0, by simpa [col] using h2⟩
        · rw [e]; exact (hπ _).symm
        split_ifs with h
        · exact fun e => p4 ⟨by rw [h]; exact e, h.symm⟩
        · exact Ne.symm p1
      · rintro ⟨i, l, hi, hl, hil, rfl, rfl⟩
        refine ⟨col (i, l, b), (hTm _).mpr ⟨i, l, b, ⟨?_, hl, ?_, ?_⟩, rfl⟩, rfl, rfl, rfl⟩
        · intro e
          replace e : i = l := e
          by_cases h : i = b
          · exact hl (e.symm.trans h)
          · exact hil (by rw [ite_eq_right h]; exact e.symm)
        · intro e
          replace e : b = π i := e
          exact hi (by rw [e, hπ])
        · rintro ⟨h, e⟩
          replace e : b = i := e
          replace h : l = π i := h
          exact hil (by rw [ite_eq_left e.symm, h, e])
  refine ⟨T, ?_, ?_, ?_⟩
  · intro t ht i
    obtain ⟨a, b, c, -, rfl⟩ := (hTm t).mp ht
    fin_cases i
    exacts [hxm 0 a, hxm 1 b, hxm 2 c]
  · intro t ht
    obtain ⟨a, b, c, ⟨p1, p2, p3, -⟩, rfl⟩ := (hTm t).mp ht
    have e1 : x 0 a ≠ x 1 b := fun e => p1 (h01 _ _ e)
    have e2 : x 1 b ≠ x 2 c := fun e => p2 (h12 _ _ e)
    have e3 : x 0 a ≠ x 2 c := fun e => p3 (h02 _ _ e)
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact absurd hij e1
      | exact absurd hij e2
      | exact absurd hij e3
      | exact absurd hij (Ne.symm e1)
      | exact absurd hij (Ne.symm e2)
      | exact absurd hij (Ne.symm e3)
  · intro h p q h1 h2 h3
    fin_cases h <;> fin_cases p <;> fin_cases q <;>
      first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | exact absurd rfl h3
      | exact s0
      | exact s1
      | exact s2
      | exact fun b hb => (s0 b hb).swap
      | exact fun b hb => (s1 b hb).swap
      | exact fun b hb => (s2 b hb).swap

/-! ### Sums over the law -/

section Sums

variable {k : ℕ} {L : Fin 3 → Finset ℕ} {T : Finset (Fin 3 → ℕ)}

theorem fin_three_cases {h p q : Fin 3} (h1 : h ≠ p) (h2 : h ≠ q) (h3 : p ≠ q) (i : Fin 3) :
    i = h ∨ i = p ∨ i = q := by
  revert h p q i; decide

/-- The sum over one slice. -/
theorem TriLaw.sum_slice (hT : TriLaw k L T) {h p q : Fin 3} (h1 : h ≠ p) (h2 : h ≠ q)
    (h3 : p ≠ q) {b : ℕ} (hb : b ∈ L h) (F : ℕ → ℕ → ℕ → ℝ) :
    ∃ (S₁ S₂ : Finset ℕ) (σ : ℕ → ℕ), S₁ ⊆ L p ∧ S₂ ⊆ L q ∧ S₁.card = k - 1 ∧
      S₂.card = k - 1 ∧ Set.BijOn σ S₁ S₂ ∧ (∀ c ∈ S₁, c ∈ S₂ → σ c = c) ∧
      ∑ t ∈ T with t h = b, F (t h) (t p) (t q)
        = ∑ a ∈ S₁, ∑ c ∈ S₂ with c ≠ σ a, F b a c := by
  obtain ⟨S₁, S₂, σ, g1, g2, c1, c2, hσ, hfix, hS⟩ := hT.slice h p q h1 h2 h3 b hb
  refine ⟨S₁, S₂, σ, g1, g2, c1, c2, hσ, hfix, ?_⟩
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun t _ => ⟨t p, t q⟩) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨ht, hb⟩ := mem_filter.mp ht
    obtain ⟨m1, m2, m3⟩ := (hS (t p) (t q)).mp ⟨t, ht, hb, rfl, rfl⟩
    exact mem_sigma.mpr ⟨m1, mem_filter.mpr ⟨m2, m3⟩⟩
  · intro t ht t' ht' e
    simp only [Sigma.mk.injEq, heq_eq_eq] at e
    funext i
    rcases fin_three_cases h1 h2 h3 i with rfl | rfl | rfl
    · rw [(mem_filter.mp ht).2, (mem_filter.mp ht').2]
    · exact e.1
    · exact e.2
  · rintro ⟨a, c⟩ hac
    simp only [mem_sigma, mem_filter] at hac
    obtain ⟨t, ht, hb, rfl, rfl⟩ := (hS a c).mpr hac
    exact ⟨t, mem_filter.mpr ⟨ht, hb⟩, rfl⟩
  · intro t ht
    rw [(mem_filter.mp ht).2]

/-- The sum over `T` is the sum of the slices. -/
theorem TriLaw.sum_hub (hT : TriLaw k L T) (h : Fin 3) (F : (Fin 3 → ℕ) → ℝ) :
    ∑ t ∈ T, F t = ∑ b ∈ L h, ∑ t ∈ T with t h = b, F t :=
  (Finset.sum_fiberwise_of_maps_to (fun t ht => hT.mem t ht h) F).symm

theorem sum_offdiag_const {S₁ S₂ : Finset ℕ} {σ : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (h1 : S₁.card = n) (h2 : S₂.card = n) (hσ : Set.BijOn σ S₁ S₂) (x : ℝ) :
    ∑ a ∈ S₁, ∑ _c ∈ S₂ with _c ≠ σ a, x = (n : ℝ) * (((n : ℝ) - 1) * x) := by
  have : ∀ a ∈ S₁, ∑ _c ∈ S₂ with _c ≠ σ a, x = ((n : ℝ) - 1) * x := fun a ha => by
    rw [sum_const, nsmul_eq_mul, Finset.filter_ne', card_erase_of_mem (hσ.mapsTo ha), h2,
      Nat.cast_sub hn, Nat.cast_one]
  rw [Finset.sum_congr rfl this, sum_const, nsmul_eq_mul, h1]

/-- Every coordinate of the law is uniform. -/
theorem TriLaw.sum_coord (hT : TriLaw k L T) (hk : 2 ≤ k) (h : Fin 3) (g : ℕ → ℝ) :
    ∑ t ∈ T, g (t h) = ((k : ℝ) - 1) * ((k : ℝ) - 2) * ∑ b ∈ L h, g b := by
  obtain ⟨p, q, h1, h2, h3⟩ : ∃ p q, h ≠ p ∧ h ≠ q ∧ p ≠ q := by revert h; decide
  rw [hT.sum_hub h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  obtain ⟨S₁, S₂, σ, -, -, c1, c2, hσ, -, e⟩ := hT.sum_slice h1 h2 h3 hb fun b _ _ => g b
  rw [e, sum_offdiag_const (by omega) c1 c2 hσ, Nat.cast_sub (by omega), Nat.cast_one]
  ring

/-- The law has `k (k - 1) (k - 2)` triples. -/
theorem TriLaw.card (hT : TriLaw k L T) (hk : 2 ≤ k) (hL : ∀ i, (L i).card = k) :
    (T.card : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
  have := hT.sum_coord hk 0 fun _ => 1
  rw [sum_const, sum_const, hL, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one] at this
  rw [this]; ring

end Sums

end Outerplanar.Wecc
