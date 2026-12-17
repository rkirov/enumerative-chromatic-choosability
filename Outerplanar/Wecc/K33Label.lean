/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.K33Crit

/-!
# Labellings of three `k`-sets and unit structures

`K33_of_OV` needs bijections `x i : Λ → L pᵢ` of the three root lists with one label set. Here they
are built row by row (`exists_labelling`): a row of the `3 × k` array is `(c, c, c)`, or a colour of
two lists next to a private colour of the third, or three private colours, and a *block* is the
pair of rows `(e, e, f), (f, g, g)` with `e`, `f`, `g` common to two lists each.

For every fourth `k`-set `M` the structure `x i a = y`, `y ∈ M`, is then contained in a
*unit structure* (`Fam`, `Dom`): a list of units `U` with

| unit | rows | colours (position, row) |
|---|---|---|
| `E` | 1 | none |
| `S` | 1 | one colour in all three positions |
| `P0`, `P1`, `P2` | 1 | a colour in position `i`, another in the other two |
| `T` | 1 | three colours, one in each position |
| `Bf`, `Bef`, `Bfg`, `Befg` | 2 | `e = {(0,0),(1,0)}`, `f = {(0,1),(2,0)}`, `g = {(1,1),(2,1)}` |

(`e` or `g` alone, or both, fit into copies of `S` and `E`.)

* `OVL k l` — the one-vertex inequality for the unit structure of the list `l`, with free colours;
* `Dom.ov` — it implies the inequality for every `x`, `M` that `l` dominates;
* `wecc_K33_of_OVL` — if `OVL k l` holds for all unit structures with `k` rows then `K₃,₃` is
  weighted `k`-ECC.

## Provenance

`ai_research_notes/k24free/FABLE_R19B_K33.md`, §3.1 (Lemma U; the labelling is Lemma T of
`ai_research_notes/k24free/FABLE_CASE3.md`), refereed in
`ai_research_notes/k24free/REFEREE_R19B.md`, §2 (2026-12 AI research collaboration on this
repository).

Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.ThreeRoot

open Finset

/-! ### Units -/

/-- The units of a structure. -/
inductive U : Type
  | E | S | P0 | P1 | P2 | T | Bf | Bef | Bfg | Befg
  deriving DecidableEq, Repr

namespace U

/-- The number of labels of a unit. -/
def rows : U → ℕ
  | E | S | P0 | P1 | P2 | T => 1
  | Bf | Bef | Bfg | Befg => 2

/-- The number of colours of a unit. -/
def cols : U → ℕ
  | E => 0
  | S | Bf => 1
  | P0 | P1 | P2 | Bef | Bfg => 2
  | T | Befg => 3

/-- Select by position. -/
def sel (a b c : ℕ) : Fin 3 → ℕ
  | 0 => a
  | 1 => b
  | 2 => c

/-- The bit mask of the colours forbidden by row `r` in position `i`. -/
def mask : U → Fin 3 → ℕ → ℕ
  | E, _, _ => 0
  | S, _, _ => 1
  | P0, i, _ => sel 1 2 2 i
  | P1, i, _ => sel 2 1 2 i
  | P2, i, _ => sel 2 2 1 i
  | T, i, _ => sel 1 2 4 i
  | Bf, i, 0 => sel 0 0 1 i
  | Bf, i, _ => sel 1 0 0 i
  | Bef, i, 0 => sel 1 1 2 i
  | Bef, i, _ => sel 2 0 0 i
  | Bfg, i, 0 => sel 0 0 1 i
  | Bfg, i, _ => sel 1 2 2 i
  | Befg, i, 0 => sel 1 1 2 i
  | Befg, i, _ => sel 2 4 4 i

end U

/-! ### Unit structures -/

/-- The labels of a list of units. -/
def Rows : List U → Type
  | [] => Fin 0
  | u :: l => Fin u.rows ⊕ Rows l

/-- The colours of a list of units. -/
def Cols : List U → Type
  | [] => Fin 0
  | u :: l => Fin u.cols ⊕ Cols l

instance instFintypeRows : ∀ l, Fintype (Rows l)
  | [] => inferInstanceAs (Fintype (Fin 0))
  | u :: l => by
    have := instFintypeRows l
    exact inferInstanceAs (Fintype (Fin u.rows ⊕ Rows l))

instance instDecidableEqRows : ∀ l, DecidableEq (Rows l)
  | [] => inferInstanceAs (DecidableEq (Fin 0))
  | u :: l => by
    have := instDecidableEqRows l
    exact inferInstanceAs (DecidableEq (Fin u.rows ⊕ Rows l))

instance instFintypeCols : ∀ l, Fintype (Cols l)
  | [] => inferInstanceAs (Fintype (Fin 0))
  | u :: l => by
    have := instFintypeCols l
    exact inferInstanceAs (Fintype (Fin u.cols ⊕ Cols l))

/-- The total number of rows. -/
def nrows (l : List U) : ℕ := (l.map U.rows).sum

/-- The total number of colours. -/
def ncols (l : List U) : ℕ := (l.map U.cols).sum

theorem card_Rows : ∀ l, Fintype.card (Rows l) = nrows l
  | [] => rfl
  | u :: l => by
    have h := card_Rows l
    have h2 : Fintype.card (Rows (u :: l)) = Fintype.card (Fin u.rows ⊕ Rows l) := by
      apply Fintype.card_congr; exact Equiv.refl _
    rw [h2, Fintype.card_sum, Fintype.card_fin, h]; simp [nrows]

theorem card_Cols : ∀ l, Fintype.card (Cols l) = ncols l
  | [] => rfl
  | u :: l => by
    have h := card_Cols l
    have h2 : Fintype.card (Cols (u :: l)) = Fintype.card (Fin u.cols ⊕ Cols l) := by
      apply Fintype.card_congr; exact Equiv.refl _
    rw [h2, Fintype.card_sum, Fintype.card_fin, h]; simp [ncols]

/-- The label `a` in position `i` forbids the colour `c`. -/
def hit : ∀ l : List U, Fin 3 → Rows l → Cols l → Prop
  | [], _, _, _ => False
  | u :: _, i, .inl r, .inl c => (u.mask i r).testBit c = true
  | _ :: l, i, .inr r, .inr c => hit l i r c
  | _ :: _, _, .inl _, .inr _ => False
  | _ :: _, _, .inr _, .inl _ => False

/-- The structure of `l` with free colours `F`. -/
def hitF (l : List U) (F : Type) (i : Fin 3) (a : Rows l) : Cols l ⊕ F → Prop
  | .inl c => hit l i a c
  | .inr _ => False

/-- The one-vertex inequality for the unit structure of `l`, with free colours up to `k`. -/
def OVL (k : ℕ) (l : List U) : Prop :=
  ∀ (F : Type) [Fintype F], ncols l + Fintype.card F = k → OV k (hitF l F)

/-! ### Concatenation -/

/-- Rows of a concatenation. -/
def rowsApp : ∀ l l' : List U, Rows l ⊕ Rows l' ≃ Rows (l ++ l')
  | [], l' => Equiv.emptySum (Fin 0) (Rows l')
  | u :: l, l' => (Equiv.sumAssoc (Fin u.rows) (Rows l) (Rows l')).trans
      ((Equiv.refl (Fin u.rows)).sumCongr (rowsApp l l'))

/-- Colours of a concatenation. -/
def colsApp : ∀ l l' : List U, Cols l ⊕ Cols l' ≃ Cols (l ++ l')
  | [], l' => Equiv.emptySum (Fin 0) (Cols l')
  | u :: l, l' => (Equiv.sumAssoc (Fin u.cols) (Cols l) (Cols l')).trans
      ((Equiv.refl (Fin u.cols)).sumCongr (colsApp l l'))

theorem hit_app_inl (l' : List U) (i : Fin 3) : ∀ (l : List U) (a : Rows l) (c : Cols l),
    hit (l ++ l') i (rowsApp l l' (.inl a)) (colsApp l l' (.inl c)) ↔ hit l i a c
  | [], a, _ => Fin.elim0 a
  | _ :: _, .inl _, .inl _ => Iff.rfl
  | _ :: _, .inl _, .inr _ => Iff.rfl
  | _ :: _, .inr _, .inl _ => Iff.rfl
  | _ :: l, .inr a, .inr c => hit_app_inl l' i l a c

theorem hit_app_inr (l' : List U) (i : Fin 3) : ∀ (l : List U) (a : Rows l') (c : Cols l'),
    hit (l ++ l') i (rowsApp l l' (.inr a)) (colsApp l l' (.inr c)) ↔ hit l' i a c
  | [], _, _ => Iff.rfl
  | _ :: l, a, c => hit_app_inr l' i l a c

/-! ### Domination -/

section Domination

variable {Λ Λ' : Type} [DecidableEq Λ] [DecidableEq Λ'] [Fintype Λ] [Fintype Λ']

/-- The structure `x i a = y`, `y ∈ M`, is contained in the unit structure of `l`. -/
def Dom (x : Fin 3 → Λ → ℕ) (M : Finset ℕ) (l : List U) : Prop :=
  ∃ (eR : Λ ≃ Rows l) (χ : Cols l → ℕ), Function.Injective χ ∧
    (∀ c, χ c ∈ M ∧ ∃ i a, x i a = χ c) ∧
    ∀ i a, x i a ∈ M → ∃ c, χ c = x i a ∧ hit l i (eR a) c

/-- Every colour set sees a unit structure. -/
def Fam (x : Fin 3 → Λ → ℕ) : Prop := ∀ M, ∃ l, Dom x M l

theorem Dom.ov {k : ℕ} {x : Fin 3 → Λ → ℕ} {M : Finset ℕ} {l : List U} (h : Dom x M l)
    (hM : M.card = k) (hl : OVL k l) : OV k (fun i a (y : ↥M) => x i a = y) := by
  classical
  obtain ⟨eR, χ, hχ, hχM, hhit⟩ := h
  let F : Type := ↥(M \ univ.image χ)
  let f : Cols l ⊕ F → ↥M := Sum.elim (fun c => ⟨χ c, (hχM c).1⟩)
    (fun y => ⟨y, (mem_sdiff.mp y.2).1⟩)
  have hf : Function.Bijective f := by
    constructor
    · rintro (c | y) (c' | y') h
      · simp only [f, Sum.elim_inl, Subtype.mk.injEq] at h
        rw [hχ h]
      · simp only [f, Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at h
        exact absurd (mem_image.mpr ⟨c, mem_univ _, h⟩) (mem_sdiff.mp y'.2).2
      · simp only [f, Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at h
        exact absurd (mem_image.mpr ⟨c', mem_univ _, h.symm⟩) (mem_sdiff.mp y.2).2
      · simp only [f, Sum.elim_inr, Subtype.mk.injEq] at h
        rw [Subtype.ext h]
    · intro y
      by_cases hy : (y : ℕ) ∈ univ.image χ
      · obtain ⟨c, -, hc⟩ := mem_image.mp hy
        exact ⟨.inl c, Subtype.ext hc⟩
      · exact ⟨.inr ⟨y, mem_sdiff.mpr ⟨y.2, hy⟩⟩, rfl⟩
  let e := Equiv.ofBijective f hf
  have hcard : ncols l + Fintype.card F = k := by
    have := Fintype.card_congr e
    rw [Fintype.card_sum, card_Cols, Fintype.card_coe M, hM] at this
    exact this
  refine (hl F hcard).mono eR e.symm fun i a y hxy => ?_
  obtain ⟨c, hc, hh⟩ := hhit i a (by rw [hxy]; exact y.2)
  have : e.symm y = .inl c := by
    rw [Equiv.symm_apply_eq]
    exact Subtype.ext (hxy.symm.trans hc.symm)
  rw [this]
  exact hh

theorem Fam.sum {x : Fin 3 → Λ → ℕ} {y : Fin 3 → Λ' → ℕ} (hx : Fam x) (hy : Fam y)
    (hxy : ∀ i a j b, x i a ≠ y j b) : Fam (fun i => Sum.elim (x i) (y i)) := by
  intro M
  obtain ⟨l, eR, χ, hχ, hχM, hh⟩ := hx M
  obtain ⟨l', eR', χ', hχ', hχM', hh'⟩ := hy M
  refine ⟨l ++ l', (eR.sumCongr eR').trans (rowsApp l l'),
    fun c => Sum.elim χ χ' ((colsApp l l').symm c), ?_, ?_, ?_⟩
  · intro c c' h
    have : Function.Injective (Sum.elim χ χ') := by
      rintro (c | c) (c' | c') h
      · rw [hχ h]
      · obtain ⟨i, a, ha⟩ := (hχM c).2
        obtain ⟨j, b, hb⟩ := (hχM' c').2
        exact absurd (ha.trans (h.trans hb.symm)) (hxy _ _ _ _)
      · obtain ⟨i, a, ha⟩ := (hχM c').2
        obtain ⟨j, b, hb⟩ := (hχM' c).2
        exact absurd (ha.trans (h.symm.trans hb.symm)) (hxy _ _ _ _)
      · rw [hχ' h]
    exact (colsApp l l').symm.injective (this h)
  · intro c
    obtain ⟨c, rfl⟩ := (colsApp l l').surjective c
    simp only [Equiv.symm_apply_apply]
    rcases c with c | c
    · obtain ⟨h1, i, a, h2⟩ := hχM c
      exact ⟨h1, i, .inl a, h2⟩
    · obtain ⟨h1, i, a, h2⟩ := hχM' c
      exact ⟨h1, i, .inr a, h2⟩
  · rintro i (a | a) hM
    · obtain ⟨c, hc, hhc⟩ := hh i a hM
      exact ⟨colsApp l l' (.inl c), by simpa using hc, (hit_app_inl l' i l _ _).mpr hhc⟩
    · obtain ⟨c, hc, hhc⟩ := hh' i a hM
      exact ⟨colsApp l l' (.inr c), by simpa using hc, (hit_app_inr l' i l _ _).mpr hhc⟩

/-- A single unit. -/
theorem Dom.single (u : U) (x : Fin 3 → Fin u.rows → ℕ) (M : Finset ℕ) (χ : Fin u.cols → ℕ)
    (h1 : Function.Injective χ) (h2 : ∀ c, χ c ∈ M ∧ ∃ i a, x i a = χ c)
    (h3 : ∀ i a, x i a ∈ M → ∃ c, χ c = x i a ∧ (u.mask i a).testBit c = true) :
    Dom x M [u] := by
  refine ⟨(Equiv.sumEmpty (Fin u.rows) (Fin 0)).symm, Sum.elim χ (fun c => Fin.elim0 c), ?_, ?_, ?_⟩
  · rintro (c | c) (c' | c') h
    · rw [h1 h]
    · exact Fin.elim0 c'
    · exact Fin.elim0 c
    · exact Fin.elim0 c
  · rintro (c | c)
    · exact h2 c
    · exact Fin.elim0 c
  · intro i a h
    obtain ⟨c, hc, hh⟩ := h3 i a h
    exact ⟨.inl c, hc, hh⟩

/-- Two one-row units. -/
theorem Dom.pair (u v : U) (hu : u.rows = 1) (hv : v.rows = 1) (x : Fin 3 → Fin 2 → ℕ)
    (M : Finset ℕ) (χ : Fin u.cols ⊕ Fin v.cols → ℕ)
    (h1 : Function.Injective χ) (h2 : ∀ c, χ c ∈ M ∧ ∃ i a, x i a = χ c)
    (h3 : ∀ i, x i 0 ∈ M → ∃ c, χ (.inl c) = x i 0 ∧ (u.mask i 0).testBit c = true)
    (h4 : ∀ i, x i 1 ∈ M → ∃ c, χ (.inr c) = x i 1 ∧ (v.mask i 0).testBit c = true) :
    Dom x M [u, v] := by
  let eR : Fin 2 ≃ Fin u.rows ⊕ Fin v.rows :=
    (finCongr (by rw [hu, hv])).trans finSumFinEquiv.symm
  have e0 : eR 0 = .inl ⟨0, by omega⟩ := by
    simp only [eR, Equiv.trans_apply, Equiv.symm_apply_eq]; ext; simp
  have e1 : eR 1 = .inr ⟨0, by omega⟩ := by
    simp only [eR, Equiv.trans_apply, Equiv.symm_apply_eq]; ext; simp [hu]
  let g : Fin 2 ≃ Fin u.rows ⊕ (Fin v.rows ⊕ Fin 0) :=
    eR.trans ((Equiv.refl _).sumCongr (Equiv.sumEmpty (Fin v.rows) (Fin 0)).symm)
  have g0 : g 0 = .inl ⟨0, by omega⟩ := by
    simp only [g, Equiv.trans_apply, e0]; rfl
  have g1 : g 1 = .inr (.inl ⟨0, by omega⟩) := by
    simp only [g, Equiv.trans_apply, e1]; rfl
  refine ⟨g, fun c => χ (((Equiv.refl (Fin u.cols)).sumCongr
    (Equiv.sumEmpty (Fin v.cols) (Fin 0))) c), ?_, ?_, ?_⟩
  · exact h1.comp (Equiv.injective _)
  · intro c
    exact h2 _
  · intro i a h
    fin_cases a
    · obtain ⟨c, hc, hh⟩ := h3 i h
      refine ⟨.inl c, hc, ?_⟩
      change hit [u, v] i (g 0) _
      rw [g0]
      exact hh
    · obtain ⟨c, hc, hh⟩ := h4 i h
      refine ⟨.inr (.inl c), hc, ?_⟩
      change hit [u, v] i (g 1) _
      rw [g1]
      exact hh

/-! ### The rows of a labelling -/

/-- Injectivity of an explicit list of colours. -/
local macro "uinj" : tactic => `(tactic| (intro a b h; fin_cases a <;> fin_cases b <;>
  first
  | rfl
  | exact absurd h (by assumption)
  | exact absurd h (Ne.symm (by assumption))))

/-- Each listed colour lies in `M` and occurs. -/
local macro "uocc" : tactic => `(tactic| (intro c; fin_cases c <;>
  first
  | exact ⟨by assumption, 0, ⟨0, by decide⟩, rfl⟩
  | exact ⟨by assumption, 1, ⟨0, by decide⟩, rfl⟩
  | exact ⟨by assumption, 2, ⟨0, by decide⟩, rfl⟩
  | exact ⟨by assumption, 0, ⟨1, by decide⟩, rfl⟩
  | exact ⟨by assumption, 1, ⟨1, by decide⟩, rfl⟩
  | exact ⟨by assumption, 2, ⟨1, by decide⟩, rfl⟩))

/-- Each entry that lies in `M` is listed, with the right mask bit. -/
local macro "uhit" : tactic => `(tactic| (intro i a; fin_cases i <;> fin_cases a <;> intro h <;>
  first
  | exact absurd h (by assumption)
  | exact ⟨⟨0, by decide⟩, rfl, rfl⟩
  | exact ⟨⟨1, by decide⟩, rfl, rfl⟩
  | exact ⟨⟨2, by decide⟩, rfl, rfl⟩))

/-- Three entries of a one-row array. -/
def row3 (a b c : ℕ) : Fin 3 → Fin 1 → ℕ := fun i _ => U.sel a b c i

/-- The array of a block. -/
def row33 (e f g : ℕ) : Fin 3 → Fin 2 → ℕ
  | i, 0 => U.sel e e f i
  | i, 1 => U.sel f g g i

theorem fam_ccc (c : ℕ) : Fam (row3 c c c) := by
  intro M
  by_cases hc : c ∈ M
  · exact ⟨[.S], Dom.single .S _ _ ![c] (by uinj) (by uocc) (by uhit)⟩
  · exact ⟨[.E], Dom.single .E _ _ ![] (by uinj) (by uocc) (by uhit)⟩

theorem fam_p2 {c d : ℕ} (hcd : c ≠ d) : Fam (row3 c c d) := by
  intro M
  by_cases hc : c ∈ M <;> by_cases hd : d ∈ M
  · exact ⟨[.P2], Dom.single .P2 _ _ ![d, c] (by uinj) (by uocc) (by uhit)⟩
  · exact ⟨[.S], Dom.single .S _ _ ![c] (by uinj) (by uocc) (by uhit)⟩
  · exact ⟨[.S], Dom.single .S _ _ ![d] (by uinj) (by uocc) (by uhit)⟩
  · exact ⟨[.E], Dom.single .E _ _ ![] (by uinj) (by uocc) (by uhit)⟩

theorem fam_p1 {c d : ℕ} (hcd : c ≠ d) : Fam (row3 c d c) := by
  intro M
  by_cases hc : c ∈ M <;> by_cases hd : d ∈ M
  · exact ⟨[.P1], Dom.single .P1 _ _ ![d, c] (by uinj) (by uocc) (by uhit)⟩
  · exact ⟨[.S], Dom.single .S _ _ ![c] (by uinj) (by uocc) (by uhit)⟩
  · exact ⟨[.S], Dom.single .S _ _ ![d] (by uinj) (by uocc) (by uhit)⟩
  · exact ⟨[.E], Dom.single .E _ _ ![] (by uinj) (by uocc) (by uhit)⟩

theorem fam_p0 {c d : ℕ} (hcd : c ≠ d) : Fam (row3 d c c) := by
  intro M
  by_cases hc : c ∈ M <;> by_cases hd : d ∈ M
  · exact ⟨[.P0], Dom.single .P0 _ _ ![d, c] (by uinj) (by uocc) (by uhit)⟩
  · exact ⟨[.S], Dom.single .S _ _ ![c] (by uinj) (by uocc) (by uhit)⟩
  · exact ⟨[.S], Dom.single .S _ _ ![d] (by uinj) (by uocc) (by uhit)⟩
  · exact ⟨[.E], Dom.single .E _ _ ![] (by uinj) (by uocc) (by uhit)⟩

theorem fam_abc {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Fam (row3 a b c) := by
  intro M
  by_cases ha : a ∈ M <;> by_cases hb : b ∈ M <;> by_cases hc : c ∈ M
  · exact ⟨[.T], Dom.single .T _ _ ![a, b, c] (by uinj) (by uocc) (by uhit)⟩
  · exact ⟨[.P0], Dom.single .P0 _ _ ![a, b] (by uinj) (by uocc) (by uhit)⟩
  · exact ⟨[.P0], Dom.single .P0 _ _ ![a, c] (by uinj) (by uocc) (by uhit)⟩
  · exact ⟨[.S], Dom.single .S _ _ ![a] (by uinj) (by uocc) (by uhit)⟩
  · exact ⟨[.P1], Dom.single .P1 _ _ ![b, c] (by uinj) (by uocc) (by uhit)⟩
  · exact ⟨[.S], Dom.single .S _ _ ![b] (by uinj) (by uocc) (by uhit)⟩
  · exact ⟨[.S], Dom.single .S _ _ ![c] (by uinj) (by uocc) (by uhit)⟩
  · exact ⟨[.E], Dom.single .E _ _ ![] (by uinj) (by uocc) (by uhit)⟩

/-- As `uinj`, for the colours of two units. -/
local macro "uinj2" : tactic => `(tactic| (
  rintro (a | a) (b | b) h <;> fin_cases a <;> fin_cases b <;>
  first
  | rfl
  | exact absurd h (by assumption)
  | exact absurd h (Ne.symm (by assumption))))

/-- As `uocc`, for the colours of two units. -/
local macro "uocc2" : tactic => `(tactic| (rintro (c | c) <;> revert c <;> uocc))

/-- As `uhit`, for one row. -/
local macro "uhit2" : tactic => `(tactic| (intro i; fin_cases i <;> intro h <;>
  first
  | exact absurd h (by assumption)
  | exact ⟨⟨0, by decide⟩, rfl, rfl⟩))

theorem fam_block {e f g : ℕ} (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g) : Fam (row33 e f g) := by
  intro M
  by_cases he : e ∈ M <;> by_cases hf : f ∈ M <;> by_cases hg : g ∈ M
  · exact ⟨[.Befg], Dom.single .Befg _ _ ![e, f, g] (by uinj) (by uocc) (by uhit)⟩
  · exact ⟨[.Bef], Dom.single .Bef _ _ ![e, f] (by uinj) (by uocc) (by uhit)⟩
  · exact ⟨[.S, .S], Dom.pair .S .S rfl rfl _ _ (Sum.elim ![e] ![g]) (by uinj2) (by uocc2)
      (by uhit2) (by uhit2)⟩
  · exact ⟨[.S, .E], Dom.pair .S .E rfl rfl _ _ (Sum.elim ![e] ![]) (by uinj2) (by uocc2)
      (by uhit2) (by uhit2)⟩
  · exact ⟨[.Bfg], Dom.single .Bfg _ _ ![f, g] (by uinj) (by uocc) (by uhit)⟩
  · exact ⟨[.Bf], Dom.single .Bf _ _ ![f] (by uinj) (by uocc) (by uhit)⟩
  · exact ⟨[.E, .S], Dom.pair .E .S rfl rfl _ _ (Sum.elim ![] ![g]) (by uinj2) (by uocc2)
      (by uhit2) (by uhit2)⟩
  · exact ⟨[.E, .E], Dom.pair .E .E rfl rfl _ _ (Sum.elim ![] ![]) (by uinj2) (by uocc2)
      (by uhit2) (by uhit2)⟩

end Domination

/-! ### The labelling -/

/-- The three sets have a common labelling all of whose colour sets see unit structures. -/
def Good (L : Fin 3 → Finset ℕ) : Prop :=
  ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (x : Fin 3 → Λ → ℕ),
    (∀ i, Function.Injective (x i)) ∧ (∀ i, univ.image (x i) = L i) ∧ Fam x

/-- Adding rows. -/
theorem Good.step {L : Fin 3 → Finset ℕ} {r : ℕ} (ξ : Fin 3 → Fin r → ℕ) (hξ : Fam ξ)
    (hinj : ∀ i, Function.Injective (ξ i)) (hL : ∀ i a, ξ i a ∈ L i)
    (hpriv : ∀ i a j, ξ i a ∈ L j → ∃ b, ξ j b = ξ i a)
    (hg : Good (fun i => L i \ univ.image (ξ i))) : Good L := by
  obtain ⟨Λ, _, _, x, hx, hxL, hfam⟩ := hg
  replace hxL : ∀ i, univ.image (x i) = L i \ univ.image (ξ i) := hxL
  have hm : ∀ j b, x j b ∈ L j \ univ.image (ξ j) := fun j b => by
    rw [← hxL]; exact mem_image_of_mem _ (mem_univ _)
  have hne : ∀ i a j b, ξ i a ≠ x j b := by
    intro i a j b h
    have := mem_sdiff.mp (hm j b)
    rw [← h] at this
    obtain ⟨b', hb'⟩ := hpriv i a j this.1
    exact this.2 (mem_image.mpr ⟨b', mem_univ _, hb'⟩)
  refine ⟨Fin r ⊕ Λ, inferInstance, inferInstance, fun i => Sum.elim (ξ i) (x i), ?_, ?_,
    hξ.sum hfam hne⟩
  · rintro i (a | a) (b | b) h
    · rw [hinj i h]
    · exact absurd h (hne _ _ _ _)
    · exact absurd h.symm (hne _ _ _ _)
    · rw [hx i h]
  · intro i
    ext y
    simp only [mem_image, mem_univ, true_and, Sum.exists, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro (⟨a, rfl⟩ | ⟨a, rfl⟩)
      · exact hL i a
      · exact (mem_sdiff.mp (hm i a)).1
    · intro hy
      by_cases h : y ∈ univ.image (ξ i)
      · obtain ⟨a, -, ha⟩ := mem_image.mp h
        exact Or.inl ⟨a, ha⟩
      · have : y ∈ univ.image (x i) := by rw [hxL]; exact mem_sdiff.mpr ⟨hy, h⟩
        obtain ⟨a, -, ha⟩ := mem_image.mp this
        exact Or.inr ⟨a, ha⟩

theorem card_split (A B C : Finset ℕ) (h : ∀ c ∈ A, c ∈ B → c ∉ C) :
    A.card = (A ∩ B).card + (A ∩ C).card + ((A \ B) \ C).card := by
  have h1 := Finset.card_inter_add_card_sdiff A B
  have h2 := Finset.card_inter_add_card_sdiff (A \ B) C
  have h3 : (A \ B) ∩ C = A ∩ C := by
    ext c
    simp only [mem_inter, mem_sdiff]
    exact ⟨fun hc => ⟨hc.1.1, hc.2⟩, fun hc => ⟨⟨hc.1, fun hb => h c hc.1 hb hc.2⟩, hc.2⟩⟩
  rw [h3] at h2
  omega

/-- **The labelling** (Lemma T, with Lemma U). -/
theorem exists_labelling : ∀ (n : ℕ) (L : Fin 3 → Finset ℕ), (∀ i, (L i).card = n) → Good L := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro L hL
  -- one step
  have step : ∀ {r : ℕ} (ξ : Fin 3 → Fin r → ℕ), 0 < r → Fam ξ →
      (∀ i, Function.Injective (ξ i)) → (∀ i a, ξ i a ∈ L i) →
      (∀ i a j, ξ i a ∈ L j → ∃ b, ξ j b = ξ i a) → Good L := by
    intro r ξ hr hf hi hm hp
    have hc : ∀ i, (L i \ univ.image (ξ i)).card = n - r := by
      intro i
      rw [card_sdiff_of_subset, hL, card_image_of_injective _ (hi i), card_univ, Fintype.card_fin]
      intro y hy
      obtain ⟨a, -, rfl⟩ := mem_image.mp hy
      exact hm i a
    have hrn : r ≤ n := by
      rw [← hL 0, ← Fintype.card_fin r, ← card_univ, ← card_image_of_injective _ (hi 0)]
      refine card_le_card fun y hy => ?_
      obtain ⟨a, -, rfl⟩ := mem_image.mp hy
      exact hm 0 a
    exact Good.step ξ hf hi hm hp (ih (n - r) (by omega) _ hc)
  have inj1 : ∀ a b c i, Function.Injective (row3 a b c i) := fun _ _ _ _ _ _ _ =>
    Subsingleton.elim _ _
  by_cases hA : ∃ c, c ∈ L 0 ∧ c ∈ L 1 ∧ c ∈ L 2
  · obtain ⟨c, h0, h1, h2⟩ := hA
    refine step (row3 c c c) one_pos (fam_ccc c) (inj1 _ _ _) ?_ ?_
    · intro i a; fin_cases i <;> assumption
    · intro i a j _; exact ⟨0, by fin_cases i <;> fin_cases j <;> rfl⟩
  have hno : ∀ c, c ∈ L 0 → c ∈ L 1 → c ∉ L 2 := fun c h0 h1 h2 => hA ⟨c, h0, h1, h2⟩
  by_cases h2 : (∃ c, c ∈ L 0 ∩ L 1) ∧ ∃ d, d ∈ (L 2 \ L 0) \ L 1
  · obtain ⟨⟨c, hc⟩, d, hd⟩ := h2
    simp only [mem_inter, mem_sdiff] at hc hd
    obtain ⟨⟨-, hd1⟩, hd2⟩ := id hd
    have hc2 := hno c hc.1 hc.2
    refine step (row3 c c d) one_pos (fam_p2 ?_) (inj1 _ _ _) ?_ ?_
    · rintro rfl; exact hd.2 hc.2
    · intro i a; fin_cases i
      exacts [hc.1, hc.2, hd.1.1]
    · intro i a j h
      refine ⟨0, ?_⟩
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by assumption)
  by_cases h1 : (∃ c, c ∈ L 0 ∩ L 2) ∧ ∃ d, d ∈ (L 1 \ L 0) \ L 2
  · obtain ⟨⟨c, hc⟩, d, hd⟩ := h1
    simp only [mem_inter, mem_sdiff] at hc hd
    obtain ⟨⟨-, hd1⟩, hd2⟩ := id hd
    have hc2 : c ∉ L 1 := fun h => hno c hc.1 h hc.2
    refine step (row3 c d c) one_pos (fam_p1 ?_) (inj1 _ _ _) ?_ ?_
    · rintro rfl; exact hd.2 hc.2
    · intro i a; fin_cases i
      exacts [hc.1, hd.1.1, hc.2]
    · intro i a j h
      refine ⟨0, ?_⟩
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by assumption)
  by_cases h0 : (∃ c, c ∈ L 1 ∩ L 2) ∧ ∃ d, d ∈ (L 0 \ L 1) \ L 2
  · obtain ⟨⟨c, hc⟩, d, hd⟩ := h0
    simp only [mem_inter, mem_sdiff] at hc hd
    obtain ⟨⟨-, hd1⟩, hd2⟩ := id hd
    have hc2 : c ∉ L 0 := fun h => hno c h hc.1 hc.2
    refine step (row3 d c c) one_pos (fam_p0 ?_) (inj1 _ _ _) ?_ ?_
    · rintro rfl; exact hd.2 hc.2
    · intro i a; fin_cases i
      exacts [hd.1.1, hc.1, hc.2]
    · intro i a j h
      refine ⟨0, ?_⟩
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by assumption)
  by_cases hT : (∃ a, a ∈ (L 0 \ L 1) \ L 2) ∧ (∃ b, b ∈ (L 1 \ L 0) \ L 2) ∧
      ∃ c, c ∈ (L 2 \ L 0) \ L 1
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, c, hc⟩ := hT
    simp only [mem_sdiff] at ha hb hc
    obtain ⟨⟨-, ha1⟩, ha2⟩ := id ha
    obtain ⟨⟨-, hb1⟩, hb2⟩ := id hb
    obtain ⟨⟨-, hc1⟩, hc2⟩ := id hc
    refine step (row3 a b c) one_pos (fam_abc ?_ ?_ ?_) (inj1 _ _ _) ?_ ?_
    · rintro rfl; exact ha.1.2 hb.1.1
    · rintro rfl; exact ha.2 hc.1.1
    · rintro rfl; exact hb.2 hc.1.1
    · intro i a; fin_cases i
      exacts [ha.1.1, hb.1.1, hc.1.1]
    · intro i a j h
      refine ⟨0, ?_⟩
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by assumption)
  by_cases hB : (∃ e, e ∈ L 0 ∩ L 1) ∧ (∃ f, f ∈ L 0 ∩ L 2) ∧ ∃ g, g ∈ L 1 ∩ L 2
  · obtain ⟨⟨e, he⟩, ⟨f, hf⟩, g, hg⟩ := hB
    simp only [mem_inter] at he hf hg
    have he2 := hno e he.1 he.2
    have hf1 : f ∉ L 1 := fun h => hno f hf.1 h hf.2
    have hg0 : g ∉ L 0 := fun h => hno g h hg.1 hg.2
    have hef : e ≠ f := by rintro rfl; exact he2 hf.2
    have heg : e ≠ g := by rintro rfl; exact he2 hg.2
    have hfg : f ≠ g := by rintro rfl; exact hf1 hg.1
    refine step (row33 e f g) two_pos (fam_block hef heg hfg) ?_ ?_ ?_
    · intro i a b h
      fin_cases i <;> fin_cases a <;> fin_cases b <;>
        first
        | rfl
        | exact absurd h (by assumption)
        | exact absurd h (Ne.symm (by assumption))
    · intro i a; fin_cases i <;> fin_cases a
      exacts [he.1, hf.1, he.2, hg.1, hf.2, hg.2]
    · intro i a j h
      fin_cases i <;> fin_cases a <;> fin_cases j <;>
        first
        | exact ⟨0, rfl⟩
        | exact ⟨1, rfl⟩
        | exact absurd h (by assumption)
  -- nothing is left
  have hzero : n = 0 := by
    have e0 := card_split (L 0) (L 1) (L 2) hno
    have e1 := card_split (L 1) (L 0) (L 2) (fun c h1 h0 => hno c h0 h1)
    have e2 := card_split (L 2) (L 0) (L 1) (fun c h2 h0 h1 => hno c h0 h1 h2)
    rw [hL] at e0 e1 e2
    rw [Finset.inter_comm (L 1) (L 0)] at e1
    rw [Finset.inter_comm (L 2) (L 0), Finset.inter_comm (L 2) (L 1)] at e2
    simp only [← Finset.nonempty_def, ← Finset.card_pos] at h0 h1 h2 hT hB
    clear * - e0 e1 e2 h0 h1 h2 hT hB
    omega
  subst hzero
  refine ⟨Fin 0, inferInstance, inferInstance, fun _ a => Fin.elim0 a, fun _ a => Fin.elim0 a,
    fun i => ?_, fun M => ⟨[], Equiv.refl _, fun c => Fin.elim0 c, fun c => Fin.elim0 c,
      fun c => Fin.elim0 c, fun _ a => Fin.elim0 a⟩⟩
  rw [Finset.card_eq_zero.mp (hL i)]
  simp

/-! ### Reduction of `K₃,₃` to unit structures -/

/-- If the one-vertex inequality holds for all unit structures with `k` rows and at most `k`
colours, then `K₃,₃` is weighted `k`-ECC. -/
theorem wecc_K33_of_OVL {k : ℕ} (hk : 4 ≤ k) (h : ∀ l, nrows l = k → OVL k l) : WECC K33 k := by
  intro L hL ω hω
  obtain ⟨Λ, _, _, x, hx, hxL, hfam⟩ := exists_labelling k (fun i => L (.inl i)) fun i => hL _
  replace hxL : ∀ i, univ.image (x i) = L (.inl i) := hxL
  have hΛ : Fintype.card Λ = k := by
    rw [← hL (.inl 0), ← hxL 0, card_image_of_injective _ (hx 0), card_univ]
  refine K33_of_OV hk L hL hΛ x hx hxL (fun j => ?_) ω hω
  obtain ⟨l, hl⟩ := hfam (L (.inr j))
  refine hl.ov (hL _) (h l ?_)
  obtain ⟨eR, -⟩ := hl
  rw [← card_Rows, ← Fintype.card_congr eR, hΛ]

end Outerplanar.Wecc.ThreeRoot
