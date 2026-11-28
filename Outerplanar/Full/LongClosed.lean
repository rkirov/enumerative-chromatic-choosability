/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.LongW
import Outerplanar.Full.SqXClosed
import Outerplanar.Full.Graph

/-!
# The face closure of the automaton on long faces (milestone M8)

A face with `m ≥ 3` interior vertices (length `m + 2 ≥ 5`, `m + 1` sides), every side in the union
class `AutoCls WSq = D1 ∪ DX ∪ W ∪ S(3)`, split by its *unloaded* sides (D1 or DX) and its *loaded*
sides (the others, in W or S(3)) and by the parity of `m` (the parity of the face). The split and the
hypotheses follow the long-face blueprint
(`ai_research_notes/OUTERPLANAR_LONG_FACES_LEAN_BLUEPRINT_2026-11-28.md`, §2; unrefereed), so that
milestones M9/M10 can discharge them verbatim:

| loaded sides | parity of `m` | component | status |
|---|---|---|---|
| none | odd | C8.1 | **proved** (`oddFace_dom`) |
| none | even | C8.2 | hypothesis `LongEven0Hyp` (M9, blueprint L9.10) |
| one, in W | any | C9 | **proved** (`c9_closed`) |
| one, in S(3) only | odd | C8.3 | hypothesis `LongOddOneSHyp` (M10a, blueprint L10.5) |
| one, in S(3) only | even | C8.3 | hypothesis `LongEvenOneSHyp` (M10b, blueprint L10.13) |
| two or more | any | C8.3 | hypothesis `LongLoaded2Hyp` (M10a, blueprint L10.4) |

(A loaded side that is in W and in S(3) is sent to C9.) `LongM10aHyp` bundles the two M10a
statements.

* **`longClosed`** — the closure for `m ≥ 3` from the four hypotheses, C8.1 and C9;
* **`autoClosed_wsq`** — with `autoClosed_le_two` (triangles and squares): `AutoClosed wSq_spec`;
* **`ecc_three_of_blocks_long`** — every graph with a block decomposition (in particular every
  outerplanar graph) is 3-ECC, given the four hypotheses.

The automaton proof is agy's (2026-11-28 interactive session); the six-families are
Bradshaw–Masařík–Stacho (J. Graph Theory 2022, Theorem 3.2). Formal statements new to this
project; formalized by Claude.
-/

namespace Outerplanar.Full

open Finset

/-- **Hypothesis C8.2** (M9; blueprint §2): even faces with every side D1 or DX land in D1, DX
or S(3). -/
def LongEven0Hyp : Prop :=
  ∀ (m : ℕ), Even m → 4 ≤ m → ∀ (Lu Lv : Finset ℕ) (Li : Fin m → Finset ℕ),
    Lu.card = 3 → Lv.card = 3 → (∀ j, (Li j).card = 3) → ∀ (E : Fin (m + 1) → ℕ → ℕ → ℝ),
    (∀ j c d, 0 ≤ E j c d) → ∀ (A : Fin (m + 1) → ℝ), (∀ j, 0 < A j) →
    (∀ j, Dominant (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j) ∨
      DomX (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j)) →
    Dominant Lu Lv (faceSum Li (fun _ _ => 1) E) (faceConst3 m * ∏ j, A j) ∨
    DomX Lu Lv (faceSum Li (fun _ _ => 1) E) (faceConst3 m * ∏ j, A j) ∨
    HexB Lu Lv (faceSum Li (fun _ _ => 1) E) (faceConst3 m * ∏ j, A j) 3

/-- **Hypothesis C8.3, two loaded sides** (M10a; blueprint L10.4 `longLoaded2`, with `Wk = WSq`). -/
def LongLoaded2Hyp : Prop :=
  ∀ (m : ℕ), 3 ≤ m → ∀ (Lu Lv : Finset ℕ) (Li : Fin m → Finset ℕ), Lu.card = 3 →
    Lv.card = 3 → (∀ j, (Li j).card = 3) → ∀ (E : Fin (m + 1) → ℕ → ℕ → ℝ),
    (∀ j c d, 0 ≤ E j c d) → ∀ (A : Fin (m + 1) → ℝ), (∀ j, 0 < A j) →
    (∀ j, AutoCls WSq (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j)) →
    ∀ j₁ j₂ : Fin (m + 1), j₁ ≠ j₂ →
    (WSq (pathList Lu Lv Li j₁.castSucc) (pathList Lu Lv Li j₁.succ) (E j₁) (A j₁) ∨
      HexB (pathList Lu Lv Li j₁.castSucc) (pathList Lu Lv Li j₁.succ) (E j₁) (A j₁) 3) →
    (WSq (pathList Lu Lv Li j₂.castSucc) (pathList Lu Lv Li j₂.succ) (E j₂) (A j₂) ∨
      HexB (pathList Lu Lv Li j₂.castSucc) (pathList Lu Lv Li j₂.succ) (E j₂) (A j₂) 3) →
    HexB Lu Lv (faceSum Li (fun _ _ => 1) E) (faceConst3 m * ∏ j, A j) 3

/-- **Hypothesis C8.3, one S(3) side on an odd face** (M10a; blueprint L10.5 `longOddOneS`). -/
def LongOddOneSHyp : Prop :=
  ∀ (m : ℕ), Odd m → 3 ≤ m → ∀ (Lu Lv : Finset ℕ) (Li : Fin m → Finset ℕ), Lu.card = 3 →
    Lv.card = 3 → (∀ j, (Li j).card = 3) → ∀ (E : Fin (m + 1) → ℕ → ℕ → ℝ),
    (∀ j c d, 0 ≤ E j c d) → ∀ (A : Fin (m + 1) → ℝ), (∀ j, 0 < A j) →
    (∀ j, AutoCls WSq (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j)) →
    ∀ k : Fin (m + 1),
    HexB (pathList Lu Lv Li k.castSucc) (pathList Lu Lv Li k.succ) (E k) (A k) 3 →
    HexB Lu Lv (faceSum Li (fun _ _ => 1) E) (faceConst3 m * ∏ j, A j) 3

/-- **Hypothesis C8.3, one S(3) side on an even face** (M10b; blueprint L10.13 `longEvenOneS`). -/
def LongEvenOneSHyp : Prop :=
  ∀ (m : ℕ), Even m → 4 ≤ m → ∀ (Lu Lv : Finset ℕ) (Li : Fin m → Finset ℕ), Lu.card = 3 →
    Lv.card = 3 → (∀ j, (Li j).card = 3) → ∀ (E : Fin (m + 1) → ℕ → ℕ → ℝ),
    (∀ j c d, 0 ≤ E j c d) → ∀ (A : Fin (m + 1) → ℝ), (∀ j, 0 < A j) → ∀ k : Fin (m + 1),
    HexB (pathList Lu Lv Li k.castSucc) (pathList Lu Lv Li k.succ) (E k) (A k) 3 →
    (∀ j, j ≠ k →
      Dominant (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j) ∨
        DomX (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j)) →
    HexB Lu Lv (faceSum Li (fun _ _ => 1) E) (faceConst3 m * ∏ j, A j) 3

/-- The two statements of milestone M10a. -/
def LongM10aHyp : Prop := LongLoaded2Hyp ∧ LongOddOneSHyp

/-- **The closure on long faces**, from C8.1 and C9 (proved) and the hypotheses C8.2, C8.3. -/
theorem longClosed (h82 : LongEven0Hyp) (h10a : LongM10aHyp) (h10b : LongEvenOneSHyp) (m : ℕ)
    (hm : 3 ≤ m) : (autoSys wSq_spec).RuleSound ATag.auto m fun _ => ATag.auto := by
  intro Lu Lv Li hLu hLv hLi E hE0 A hA hE
  change ∀ j, AutoCls WSq _ _ (E j) (A j) at hE
  change AutoCls WSq Lu Lv (faceSum Li (fun _ _ => 1) E) (faceConst3 m * ∏ j, A j)
  classical
  have h4 : Even m → 4 ≤ m := fun he => by
    obtain ⟨r, hr⟩ := he; omega
  by_cases hall : ∀ j,
      Dominant (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j) ∨
        DomX (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j)
  · rcases Nat.even_or_odd m with he | ho
    · -- C8.2
      rcases h82 m he (h4 he) Lu Lv Li hLu hLv hLi E hE0 A hA hall with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
    · -- C8.1
      exact Or.inl (oddFace_dom ho Lu Lv Li hLu hLv hLi E hE0 A (fun j => (hA j).le) fun j =>
        kDom_of_unloaded (pathList_card3 hLu hLv hLi _) (pathList_card3 hLu hLv hLi _)
          (hA j).le (hall j))
  · push Not at hall
    obtain ⟨p, hp1, hp2⟩ := hall
    have hld : ∀ j, ¬ Dominant (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j) →
        ¬ DomX (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j) →
        WSq (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j) ∨
          HexB (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j) 3 := by
      intro j h1 h2
      rcases hE j with h | h | h | h
      · exact absurd h h1
      · exact absurd h h2
      · exact Or.inl h
      · exact Or.inr h
    refine Or.inr (Or.inr (Or.inr ?_))
    by_cases hone : ∀ j, j ≠ p →
        Dominant (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j) ∨
          DomX (pathList Lu Lv Li j.castSucc) (pathList Lu Lv Li j.succ) (E j) (A j)
    · rcases hld p hp1 hp2 with hw | hs
      · -- C9
        exact c9_closed hm hLu hLv hLi hE0 hA p hw hone
      · rcases Nat.even_or_odd m with he | ho
        · -- C8.3, one S(3) side, even face (M10b)
          exact h10b m he (h4 he) Lu Lv Li hLu hLv hLi E hE0 A hA p hs hone
        · -- C8.3, one S(3) side, odd face (M10a)
          exact h10a.2 m ho hm Lu Lv Li hLu hLv hLi E hE0 A hA hE p hs
    · -- C8.3, two loaded sides (M10a)
      push Not at hone
      obtain ⟨j, hjp, hj1, hj2⟩ := hone
      exact h10a.1 m hm Lu Lv Li hLu hLv hLi E hE0 A hA hE p j (Ne.symm hjp) (hld p hp1 hp2)
        (hld j hj1 hj2)

/-- **The face closure of the automaton with the concrete W**, given C8.2 and C8.3. -/
theorem autoClosed_wsq (h82 : LongEven0Hyp) (h10a : LongM10aHyp) (h10b : LongEvenOneSHyp) :
    AutoClosed wSq_spec := by
  intro m hm
  rcases Nat.lt_or_ge m 3 with h | h
  · exact autoClosed_le_two m hm (by omega)
  · exact longClosed h82 h10a h10b m h

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Graphs with a block decomposition are 3-ECC**, given components C8.2 and C8.3 of the
long-face closure (the four hypotheses). -/
theorem ecc_three_of_blocks_long (h82 : LongEven0Hyp) (h10a : LongM10aHyp)
    (h10b : LongEvenOneSHyp) (D : BlockDecomp G ι) : G.ECCAt 3 :=
  ecc_three_of_blocks_auto wSq_spec (autoClosed_wsq h82 h10a h10b) D

end Outerplanar.Full
