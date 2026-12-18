/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.ChainP1Dual

/-!
# Theorem CH₁ for small `k`: the inner cells and the roles of the list colours

For hub lists `S, T`, a bijection `σ : S → T` of chain type and the list `L` of the middle
vertex, the *inner cells* are the cells `(c, σ c)` with `c ≠ σ c` both in `L` (`Inn`). They form
vertex-disjoint directed paths (`inn_acyclic`: no cycles, by the chain type). Every colour
`e ∈ L` gets a *role* (`role`): `(0, true, true, 0)` for a fixed colour `σ e = e`, and otherwise
`(n, a, b, i)` — the number `n` of colours of its path, `a = [first colour ∈ T]`,
`b = [last colour ∈ S]`, and its position `i` (`0 ≤ i < n`). An isolated colour has `n = 1`.

## Provenance

`ai_research_notes/k24free/FABLE_CHAINS.md`, §2.2 (Lemma RS: the restricted structures, with the
isolated colours `I(a, b)` as paths of length one), refereed CORRECT in
`ai_research_notes/k24free/REFEREE_CHAINS.md`.

Formalized by Claude.
-/

namespace Outerplanar.Wecc

open Finset Relation

open Classical in
/-- The inner cells: `σ c = d`, `c ≠ d`, both in `L`, `c ∈ S`. -/
def Inn (S L : Finset ℕ) (σ : ℕ → ℕ) (c d : ℕ) : Prop :=
  c ∈ S ∧ c ∈ L ∧ d ∈ L ∧ σ c = d ∧ c ≠ d

section
variable {S T L : Finset ℕ} {σ : ℕ → ℕ}

theorem Inn.eq_right {c d d' : ℕ} (h : Inn S L σ c d) (h' : Inn S L σ c d') : d = d' :=
  h.2.2.2.1.symm.trans h'.2.2.2.1

theorem Inn.eq_left (hinj : Set.InjOn σ (S : Set ℕ)) {c c' d : ℕ} (h : Inn S L σ c d)
    (h' : Inn S L σ c' d) : c = c' :=
  hinj h.1 h'.1 (h.2.2.2.1.trans h'.2.2.2.1.symm)

theorem inn_iter {a b : ℕ} (h : TransGen (Inn S L σ) a b) :
    ∃ n, σ^[n + 1] a = b ∧ ∀ j ≤ n, σ^[j] a ∈ S := by
  induction h with
  | single h =>
    refine ⟨0, by simpa using h.2.2.2.1, fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    simpa using h.1
  | tail _ h ih =>
    obtain ⟨n, hn, hS⟩ := ih
    refine ⟨n + 1, ?_, fun j hj => ?_⟩
    · rw [Function.iterate_succ_apply', hn, h.2.2.2.1]
    · rcases Nat.lt_or_ge j (n + 1) with hj' | hj'
      · exact hS j (by omega)
      · obtain rfl : j = n + 1 := by omega
        rw [hn]; exact h.1

/-- **No cycles of inner cells** (chain type). -/
theorem inn_acyclic (hmaps : Set.MapsTo σ (S : Set ℕ) (T : Set ℕ)) (hch : ChainType S T σ)
    {c : ℕ} : ¬ TransGen (Inn S L σ) c c := by
  intro h
  obtain ⟨n, hn, hS⟩ := inn_iter h
  have hT : ∀ j ≤ n, σ^[j] c ∈ T := by
    intro j hj
    rcases j with _ | j
    · rw [Function.iterate_zero_apply]
      have := hmaps (hS n le_rfl)
      rwa [← Function.iterate_succ_apply' σ n c, hn] at this
    · rw [Function.iterate_succ_apply']; exact hmaps (hS j (by omega))
  have hfix := hch c (by simpa using hS 0 (Nat.zero_le _)) n (fun j hj => ⟨hS j hj, hT j hj⟩) hn
  obtain ⟨d, hd, -⟩ := TransGen.head'_iff.1 h
  exact hd.2.2.2.2 (hfix.symm.trans hd.2.2.2.1)

end

/-! ### Roles as data -/

/-- Roles: `(n, a, b, i)`; `(0, true, true, 0)` for a fixed colour. -/
abbrev Role := ℕ × Bool × Bool × ℕ

/-- A role of a colour of `S`. -/
def rInS (r : Role) : Bool := r.1 = 0 || r.2.2.2 + 1 < r.1 || r.2.2.1
/-- A role of a colour of `T`. -/
def rInT (r : Role) : Bool := r.1 = 0 || 0 < r.2.2.2 || r.2.1
/-- A role with a successor. -/
def rHasNext (r : Role) : Bool := r.1 != 0 && r.2.2.2 + 1 < r.1
/-- A role with a predecessor. -/
def rHasPrev (r : Role) : Bool := r.1 != 0 && 0 < r.2.2.2
/-- The role of the successor. -/
def rNext (r : Role) : Role := (r.1, r.2.1, r.2.2.1, r.2.2.2 + 1)
/-- The role of the predecessor. -/
def rPrev (r : Role) : Role := (r.1, r.2.1, r.2.2.1, r.2.2.2 - 1)
/-- The last colour of a path, in `S` (its image is not in `L`). -/
def rLastOut (r : Role) : Bool := r.1 != 0 && r.2.2.2 + 1 == r.1 && r.2.2.1
/-- The first colour of a path, in `T` (its preimage is not in `L`). -/
def rFirstIn (r : Role) : Bool := r.1 != 0 && r.2.2.2 == 0 && r.2.1

open Classical

/-- The ancestors of `e` along the inner cells. -/
noncomputable def anc (S L : Finset ℕ) (σ : ℕ → ℕ) (e : ℕ) : Finset ℕ :=
  L.filter (fun c => TransGen (Inn S L σ) c e)

/-- The descendants of `e` along the inner cells. -/
noncomputable def desc (S L : Finset ℕ) (σ : ℕ → ℕ) (e : ℕ) : Finset ℕ :=
  L.filter (fun d => TransGen (Inn S L σ) e d)

/-- The first colour of the path of `e` is in `T`. -/
def AFlag (S T L : Finset ℕ) (σ : ℕ → ℕ) (e : ℕ) : Prop :=
  ∃ s ∈ L, (s = e ∨ TransGen (Inn S L σ) s e) ∧ (∀ x, ¬ Inn S L σ x s) ∧ s ∈ T

/-- The last colour of the path of `e` is in `S`. -/
def BFlag (S L : Finset ℕ) (σ : ℕ → ℕ) (e : ℕ) : Prop :=
  ∃ s ∈ L, (s = e ∨ TransGen (Inn S L σ) e s) ∧ (∀ x, ¬ Inn S L σ s x) ∧ s ∈ S

/-- The role of a colour of `L`. -/
noncomputable def role (S T L : Finset ℕ) (σ : ℕ → ℕ) (e : ℕ) : Role :=
  if e ∈ S ∧ σ e = e then (0, true, true, 0)
  else ((anc S L σ e).card + (desc S L σ e).card + 1, decide (AFlag S T L σ e),
    decide (BFlag S L σ e), (anc S L σ e).card)

section
variable {S T L : Finset ℕ} {σ : ℕ → ℕ}

theorem transGen_inn_right (hinj : Set.InjOn σ (S : Set ℕ)) {c d x : ℕ} (h : Inn S L σ c d) :
    TransGen (Inn S L σ) x d ↔ x = c ∨ TransGen (Inn S L σ) x c := by
  constructor
  · intro hx
    obtain ⟨y, hy, hyd⟩ := TransGen.tail'_iff.1 hx
    obtain rfl := hyd.eq_left hinj h
    rcases reflTransGen_iff_eq_or_transGen.1 hy with h1 | h1
    · exact Or.inl h1.symm
    · exact Or.inr h1
  · rintro (rfl | hx)
    · exact TransGen.single h
    · exact TransGen.tail hx h

theorem transGen_inn_left {c d x : ℕ} (h : Inn S L σ c d) :
    TransGen (Inn S L σ) c x ↔ x = d ∨ TransGen (Inn S L σ) d x := by
  constructor
  · intro hx
    obtain ⟨y, hy, hyx⟩ := TransGen.head'_iff.1 hx
    obtain rfl := h.eq_right hy
    rcases reflTransGen_iff_eq_or_transGen.1 hyx with h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
  · rintro (rfl | hx)
    · exact TransGen.single h
    · exact TransGen.head h hx

theorem anc_of_inn (hinj : Set.InjOn σ (S : Set ℕ)) {c d : ℕ} (h : Inn S L σ c d) :
    anc S L σ d = insert c (anc S L σ c) := by
  ext x
  simp only [anc, mem_filter, mem_insert, transGen_inn_right hinj h]
  constructor
  · rintro ⟨hx, rfl | h1⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hx, h1⟩
  · rintro (rfl | ⟨hx, h1⟩)
    · exact ⟨h.2.1, Or.inl rfl⟩
    · exact ⟨hx, Or.inr h1⟩

theorem desc_of_inn {c d : ℕ} (h : Inn S L σ c d) :
    desc S L σ c = insert d (desc S L σ d) := by
  ext x
  simp only [desc, mem_filter, mem_insert, transGen_inn_left h]
  constructor
  · rintro ⟨hx, rfl | h1⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hx, h1⟩
  · rintro (rfl | ⟨hx, h1⟩)
    · exact ⟨h.2.2.1, Or.inl rfl⟩
    · exact ⟨hx, Or.inr h1⟩

theorem not_mem_anc (hmaps : Set.MapsTo σ (S : Set ℕ) (T : Set ℕ)) (hch : ChainType S T σ)
    (e : ℕ) : e ∉ anc S L σ e := by
  simp only [anc, mem_filter]; exact fun h => inn_acyclic hmaps hch h.2

theorem not_mem_desc (hmaps : Set.MapsTo σ (S : Set ℕ) (T : Set ℕ)) (hch : ChainType S T σ)
    (e : ℕ) : e ∉ desc S L σ e := by
  simp only [desc, mem_filter]; exact fun h => inn_acyclic hmaps hch h.2

theorem aFlag_of_inn (hinj : Set.InjOn σ (S : Set ℕ)) {c d : ℕ} (h : Inn S L σ c d) :
    AFlag S T L σ d ↔ AFlag S T L σ c := by
  unfold AFlag
  constructor
  · rintro ⟨s, hs, h1 | h1, h2, h3⟩
    · subst h1; exact absurd h (h2 c)
    · rcases (transGen_inn_right hinj h).1 h1 with rfl | h1
      · exact ⟨s, hs, Or.inl rfl, h2, h3⟩
      · exact ⟨s, hs, Or.inr h1, h2, h3⟩
  · rintro ⟨s, hs, h1, h2, h3⟩
    refine ⟨s, hs, Or.inr ((transGen_inn_right hinj h).2 ?_), h2, h3⟩
    rcases h1 with rfl | h1
    · exact Or.inl rfl
    · exact Or.inr h1

theorem bFlag_of_inn {c d : ℕ} (h : Inn S L σ c d) :
    BFlag S L σ c ↔ BFlag S L σ d := by
  unfold BFlag
  constructor
  · rintro ⟨s, hs, h1 | h1, h2, h3⟩
    · subst h1; exact absurd h (h2 d)
    · rcases (transGen_inn_left h).1 h1 with rfl | h1
      · exact ⟨s, hs, Or.inl rfl, h2, h3⟩
      · exact ⟨s, hs, Or.inr h1, h2, h3⟩
  · rintro ⟨s, hs, h1, h2, h3⟩
    refine ⟨s, hs, Or.inr ((transGen_inn_left h).2 ?_), h2, h3⟩
    rcases h1 with rfl | h1
    · exact Or.inl rfl
    · exact Or.inr h1

theorem not_loop_left {c d : ℕ} (h : Inn S L σ c d) : ¬ (c ∈ S ∧ σ c = c) :=
  fun h1 => h.2.2.2.2 (h1.2.symm.trans h.2.2.2.1)

theorem not_loop_right (hinj : Set.InjOn σ (S : Set ℕ)) {c d : ℕ} (h : Inn S L σ c d) :
    ¬ (d ∈ S ∧ σ d = d) :=
  fun h1 => h.2.2.2.2 (hinj h.1 h1.1 (h.2.2.2.1.trans h1.2.symm))

/-- **The role of the successor.** -/
theorem role_of_inn (hinj : Set.InjOn σ (S : Set ℕ))
    (hmaps : Set.MapsTo σ (S : Set ℕ) (T : Set ℕ)) (hch : ChainType S T σ) {c d : ℕ}
    (h : Inn S L σ c d) :
    role S T L σ d = ((role S T L σ c).1, (role S T L σ c).2.1, (role S T L σ c).2.2.1,
      (role S T L σ c).2.2.2 + 1) := by
  rw [role, role, ite_eq_right (not_loop_right hinj h), ite_eq_right (not_loop_left h)]
  rw [anc_of_inn hinj h, desc_of_inn h, card_insert_of_notMem (not_mem_anc hmaps hch c),
    card_insert_of_notMem (not_mem_desc hmaps hch d), aFlag_of_inn hinj h, bFlag_of_inn h]
  simp only [Prod.mk.injEq, and_true]
  omega

end

end Outerplanar.Wecc

namespace Outerplanar.Wecc

open Finset Relation Classical

section
variable {S T L : Finset ℕ} {σ : ℕ → ℕ}

theorem desc_nonempty_iff {e : ℕ} : (desc S L σ e).Nonempty ↔ ∃ d, Inn S L σ e d := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy, -⟩ := TransGen.head'_iff.1 (mem_filter.1 hx).2
    exact ⟨y, hy⟩
  · rintro ⟨d, hd⟩
    exact ⟨d, mem_filter.2 ⟨hd.2.2.1, TransGen.single hd⟩⟩

theorem anc_nonempty_iff {e : ℕ} : (anc S L σ e).Nonempty ↔ ∃ c, Inn S L σ c e := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, -, hy⟩ := TransGen.tail'_iff.1 (mem_filter.1 hx).2
    exact ⟨y, hy⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, mem_filter.2 ⟨hc.2.1, TransGen.single hc⟩⟩

theorem role_loop {e : ℕ} (h : e ∈ S ∧ σ e = e) : role S T L σ e = (0, true, true, 0) := by
  rw [role, ite_eq_left h]

theorem role_nonloop {e : ℕ} (h : ¬ (e ∈ S ∧ σ e = e)) :
    role S T L σ e = ((anc S L σ e).card + (desc S L σ e).card + 1, decide (AFlag S T L σ e),
      decide (BFlag S L σ e), (anc S L σ e).card) := by
  rw [role, ite_eq_right h]

theorem role_fst_eq_zero {e : ℕ} : (role S T L σ e).1 = 0 ↔ (e ∈ S ∧ σ e = e) := by
  by_cases h : e ∈ S ∧ σ e = e
  · simp [role_loop h, h]
  · simp [role_nonloop h, h]

theorem mem_S_iff_role {e : ℕ} (he : e ∈ L) :
    e ∈ S ↔ rInS (role S T L σ e) = true := by
  by_cases h : e ∈ S ∧ σ e = e
  · simp [role_loop h, rInS, h.1]
  rw [role_nonloop h]
  simp only [rInS, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro hS
    by_cases hd : (desc S L σ e).Nonempty
    · exact Or.inl (Or.inr (by have := hd.card_pos; linarith))
    · right
      refine ⟨e, he, Or.inl rfl, fun x hx => hd (desc_nonempty_iff.2 ⟨x, hx⟩), hS⟩
  · rintro ((h0 | h1) | ⟨s, -, hs, -, hsS⟩)
    · omega
    · obtain ⟨d, hd⟩ := desc_nonempty_iff.1 ((card_pos (s := desc S L σ e)).1 (by omega))
      exact hd.1
    · rcases hs with rfl | hs
      · exact hsS
      · obtain ⟨y, hy, -⟩ := TransGen.head'_iff.1 hs
        exact hy.1

theorem mem_T_iff_role (hmaps : Set.MapsTo σ (S : Set ℕ) (T : Set ℕ)) {e : ℕ} (he : e ∈ L) :
    e ∈ T ↔ rInT (role S T L σ e) = true := by
  by_cases h : e ∈ S ∧ σ e = e
  · simp only [role_loop h, rInT]
    have := hmaps h.1; rw [h.2] at this; simpa using this
  rw [role_nonloop h]
  simp only [rInT, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro hT
    by_cases ha : (anc S L σ e).Nonempty
    · exact Or.inl (Or.inr ha.card_pos)
    · right
      refine ⟨e, he, Or.inl rfl, fun x hx => ha (anc_nonempty_iff.2 ⟨x, hx⟩), hT⟩
  · rintro ((h0 | h1) | ⟨s, -, hs, -, hsT⟩)
    · omega
    · obtain ⟨c, hc⟩ := anc_nonempty_iff.1 (card_pos.1 h1)
      rw [← hc.2.2.2.1]; exact hmaps hc.1
    · rcases hs with rfl | hs
      · exact hsT
      · obtain ⟨y, -, hy⟩ := TransGen.tail'_iff.1 hs
        rw [← hy.2.2.2.1]; exact hmaps hy.1

theorem hasNext_iff_role {e : ℕ} : rHasNext (role S T L σ e) = true ↔ ∃ d, Inn S L σ e d := by
  by_cases h : e ∈ S ∧ σ e = e
  · simp only [role_loop h, rHasNext]
    simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, false_iff, not_exists]
    exact fun d hd => not_loop_left hd h
  rw [role_nonloop h, ← desc_nonempty_iff, ← card_pos]
  simp [rHasNext]

theorem hasPrev_iff_role (hinj : Set.InjOn σ (S : Set ℕ)) {e : ℕ} :
    rHasPrev (role S T L σ e) = true ↔ ∃ c, Inn S L σ c e := by
  by_cases h : e ∈ S ∧ σ e = e
  · simp only [role_loop h, rHasPrev]
    simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, false_iff, not_exists]
    exact fun c hc => not_loop_right hinj hc h
  rw [role_nonloop h, ← anc_nonempty_iff, ← card_pos]
  simp [rHasPrev]

theorem role_inn (hinj : Set.InjOn σ (S : Set ℕ)) (hmaps : Set.MapsTo σ (S : Set ℕ) (T : Set ℕ))
    (hch : ChainType S T σ) {c d : ℕ} (h : Inn S L σ c d) :
    role S T L σ d = rNext (role S T L σ c) :=
  role_of_inn hinj hmaps hch h

theorem inn_iff_of_mem {e : ℕ} (hS : e ∈ S) (he : e ∈ L) (hne : σ e ≠ e) :
    (∃ d, Inn S L σ e d) ↔ σ e ∈ L :=
  ⟨fun ⟨_, hd⟩ => hd.2.2.2.1 ▸ hd.2.2.1, fun h => ⟨σ e, hS, he, h, rfl, Ne.symm hne⟩⟩

/-- The image of a colour of `S ∩ L` leaves `L` exactly at the end of a path. -/
theorem lastOut_iff {e : ℕ} (he : e ∈ L) (hS : e ∈ S) :
    σ e ∉ L ↔ rLastOut (role S T L σ e) = true := by
  by_cases h : e ∈ S ∧ σ e = e
  · simp only [role_loop h, rLastOut, h.2, he]; simp
  have hne : σ e ≠ e := fun h' => h ⟨hS, h'⟩
  rw [← inn_iff_of_mem hS he hne, ← desc_nonempty_iff, role_nonloop h]
  simp only [rLastOut, Finset.not_nonempty_iff_eq_empty, Bool.and_eq_true, bne_iff_ne, ne_eq,
    beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro hd
    rw [hd, card_empty]
    exact ⟨⟨by omega, by omega⟩, e, he, Or.inl rfl,
      fun x hx => by have := desc_nonempty_iff.2 ⟨x, hx⟩; rw [hd] at this; simp at this, hS⟩
  · rintro ⟨⟨-, h2⟩, -⟩
    exact card_eq_zero.1 (by omega)

/-- The preimage of a colour of `T ∩ L` lies outside `L` exactly at the start of a path. -/
theorem firstIn_iff (hσ : Set.BijOn σ (S : Set ℕ) (T : Set ℕ)) {e : ℕ} (he : e ∈ L)
    (hT : e ∈ T) : (∃ c ∈ S, c ∉ L ∧ σ c = e) ↔ rFirstIn (role S T L σ e) = true := by
  obtain ⟨c0, hc0S, hc0⟩ := hσ.surjOn hT
  have huniq : ∀ c ∈ S, σ c = e → c = c0 := fun c hc h => hσ.injOn hc hc0S (h.trans hc0.symm)
  have hL : (∃ c ∈ S, c ∉ L ∧ σ c = e) ↔ c0 ∉ L :=
    ⟨fun ⟨c, hc, hcL, h⟩ => huniq c hc h ▸ hcL, fun h => ⟨c0, hc0S, h, hc0⟩⟩
  rw [hL]
  by_cases h : e ∈ S ∧ σ e = e
  · have : c0 = e := (huniq e h.1 h.2).symm
    simp only [role_loop h, rFirstIn, this, he]; simp
  have hpre : c0 ∈ L ↔ ∃ c, Inn S L σ c e := by
    constructor
    · intro h0
      refine ⟨c0, hc0S, h0, he, hc0, fun h1 => h ?_⟩
      subst h1; exact ⟨hc0S, hc0⟩
    · rintro ⟨c, hc⟩
      exact huniq c hc.1 hc.2.2.2.1 ▸ hc.2.1
  rw [hpre, ← anc_nonempty_iff, role_nonloop h]
  simp only [rFirstIn, Finset.not_nonempty_iff_eq_empty, Bool.and_eq_true, bne_iff_ne, ne_eq,
    beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro ha
    rw [ha, card_empty]
    exact ⟨⟨by omega, rfl⟩, e, he, Or.inl rfl,
      fun x hx => by have := anc_nonempty_iff.2 ⟨x, hx⟩; rw [ha] at this; simp at this, hT⟩
  · rintro ⟨⟨-, h2⟩, -⟩
    exact card_eq_zero.1 h2

/-- The number of colours of `L` with role `r`. -/
noncomputable def nRole (S T L : Finset ℕ) (σ : ℕ → ℕ) (r : Role) : ℕ :=
  (L.filter (fun e => role S T L σ e = r)).card

theorem rNext_injective : Function.Injective rNext := by
  rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
  simp only [rNext, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, h⟩ := h
  rw [show d = d' by omega]

/-- **The positions of a path type are equinumerous.** -/
theorem nRole_next (hσ : Set.BijOn σ (S : Set ℕ) (T : Set ℕ)) (hch : ChainType S T σ)
    {r : Role} (hr : rHasNext r = true) : nRole S T L σ (rNext r) = nRole S T L σ r := by
  unfold nRole
  symm
  refine card_nbij σ ?_ ?_ ?_
  · intro e he
    rw [mem_coe, mem_filter] at he
    rw [mem_coe, mem_filter]
    obtain ⟨d, hd⟩ := hasNext_iff_role.1 (he.2 ▸ hr)
    rw [hd.2.2.2.1]
    exact ⟨hd.2.2.1, by rw [role_inn hσ.injOn hσ.mapsTo hch hd, he.2]⟩
  · intro a ha b hb hab
    have ha' := mem_filter.1 (mem_coe.1 ha); have hb' := mem_filter.1 (mem_coe.1 hb)
    obtain ⟨_, hd⟩ := hasNext_iff_role.1 (ha'.2 ▸ hr)
    obtain ⟨_, hd'⟩ := hasNext_iff_role.1 (hb'.2 ▸ hr)
    exact hσ.injOn hd.1 hd'.1 hab
  · intro d hd
    rw [mem_coe, mem_filter] at hd
    have hp : rHasPrev (role S T L σ d) = true := by
      rw [hd.2]; simp only [rHasPrev, rNext]
      simp only [rHasNext, Bool.and_eq_true, bne_iff_ne] at hr
      simp [hr.1]
    obtain ⟨c, hc⟩ := (hasPrev_iff_role hσ.injOn).1 hp
    refine ⟨c, ?_, hc.2.2.2.1⟩
    rw [mem_coe, mem_filter]
    refine ⟨hc.2.1, rNext_injective ?_⟩
    rw [← role_inn hσ.injOn hσ.mapsTo hch hc, hd.2]

end

end Outerplanar.Wecc
