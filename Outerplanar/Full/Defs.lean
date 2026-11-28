/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Hex
import Outerplanar.TagBuiltW

/-!
# The four-state edge automaton: definitions

The states of the edge automaton `{D1, DX, W, S(3)}` of the full outerplanar 3-ECC proof
(research note `ai_research_notes/OUTERPLANAR_FULL_3ECC_2026-11-28.md`, by the agy session,
2026-11-28 interactive session; refereed in `ai_research_notes/coord/tasks/R10-ref-logic/` and
`R10-ref-squares/`). A profile `W : ℕ → ℕ → ℝ` on an edge with lists `S`, `T` and constant `A`
stands for the normalised matrix `N = W / A` of the note (`A` is the note's `P(H, 3) / 6`).

* `Dominant S T W A` (D1, from `Outerplanar/Ball.lean`) — `W c d ≥ A` on every pair of distinct
  colours;
* `DomX S T W A` (DX) — the lists share exactly two colours and `W c d ≥ A · dxMin S T c d`, with
  `dxMin = 5/4` on two shared colours, `2/3` on two unshared ones (the *seventh cell*), `1` else;
* `HexB S T W A B` (S(B)) — on every matched six-family the product is at least `B · A⁶`;
  `S(3)` is `HexB _ _ _ _ 3`, and `Hex` (`Outerplanar/Hex.lean`) is `HexB _ _ _ _ 1`;
* the transient state W is kept abstract here: any class `Wk` with the properties
  `WeakSpec Wk` (upward closed, scale and transpose invariant, six-family products at least
  `200/81`, vertex marginal in `M_step` at the row end). The note's W (upward closure of
  `W_bare ∪ W_1L`) is to be shown to satisfy it;
* `MStep S b` — the vertex set `M_step(½ log 3)`: `b ≥ 1` on `S`, or `(∏ b)² ≥ 3`;
* `rowM T W A c` — half the row sum of the normalised matrix off the diagonal, the vertex profile
  of an edge at its first end;
* `AutoCls Wk` — the union class `D1 ∪ DX ∪ W ∪ S(3)`, and `autoSys` the class system with the
  tags `plain` (the `Dominant` class) and `auto` (the union class).

The automaton proof is agy's (2026-11-28 interactive session). The six-families are those of
Bradshaw, Masařík and Stacho, J. Graph Theory 101(4) (2022), Theorem 3.2 (arXiv:2006.15837), as
formalized in `Outerplanar/SixFamily.lean`. These formal statements are new to this project;
formalized by Claude.
-/

namespace Outerplanar.Full

open Finset

/-! ### The states -/

/-- The minimum of the overlap-two state DX at the pair `(c, d)`. -/
noncomputable def dxMin (S T : Finset ℕ) (c d : ℕ) : ℝ :=
  if c ∈ T ∧ d ∈ S then 5 / 4 else if c ∉ T ∧ d ∉ S then 2 / 3 else 1

/-- **The state DX**: the lists share exactly two colours, and the profile dominates `dxMin`. -/
def DomX (S T : Finset ℕ) (W : ℕ → ℕ → ℝ) (A : ℝ) : Prop :=
  (S ∩ T).card = 2 ∧ ∀ c ∈ S, ∀ d ∈ T, c ≠ d → A * dxMin S T c d ≤ W c d

/-- **The state S(B)**: on every matched six-family the product is at least `B · A⁶`. -/
def HexB (S T : Finset ℕ) (W : ℕ → ℕ → ℝ) (A B : ℝ) : Prop :=
  ∀ p q : Fin 6 → ℕ, Matched S T p q → (∀ i, p i ≠ q i) → B * A ^ 6 ≤ ∏ i, W (p i) (q i)

/-- Half the off-diagonal row sum of the normalised profile: the vertex profile at the first end. -/
noncomputable def rowM (T : Finset ℕ) (W : ℕ → ℕ → ℝ) (A : ℝ) (c : ℕ) : ℝ :=
  (∑ d ∈ T.erase c, W c d) / (2 * A)

/-- **The vertex set `M_step(½ log 3)`**: at least `1` everywhere, or a squared product at least
`3`. -/
def MStep (S : Finset ℕ) (b : ℕ → ℝ) : Prop :=
  (∀ c ∈ S, 1 ≤ b c) ∨ 3 ≤ (∏ c ∈ S, b c) ^ 2

/-- The properties of the transient state W that the automaton uses outside single faces. -/
structure WeakSpec (Wk : Finset ℕ → Finset ℕ → (ℕ → ℕ → ℝ) → ℝ → Prop) : Prop where
  mono : ∀ S T W W' A, Wk S T W A → (∀ c d, 0 ≤ W c d) →
    (∀ c ∈ S, ∀ d ∈ T, c ≠ d → W c d ≤ W' c d) → Wk S T W' A
  smul : ∀ S T W A (k : ℝ), 0 < k → Wk S T W A → Wk S T (fun c d => k * W c d) (k * A)
  swap : ∀ S T W A, Wk S T W A → Wk T S (fun d c => W c d) A
  hex : ∀ S T W A, 0 ≤ A → Wk S T W A → HexB S T W A (200 / 81)
  vert : ∀ S T W A, S.card = 3 → T.card = 3 → 0 < A → (∀ c d, 0 ≤ W c d) → Wk S T W A →
    MStep S (rowM T W A)

/-- **The union class `D1 ∪ DX ∪ W ∪ S(3)`.** -/
def AutoCls (Wk : Finset ℕ → Finset ℕ → (ℕ → ℕ → ℝ) → ℝ → Prop) (S T : Finset ℕ)
    (W : ℕ → ℕ → ℝ) (A : ℝ) : Prop :=
  Dominant S T W A ∨ DomX S T W A ∨ Wk S T W A ∨ HexB S T W A 3

variable {S T : Finset ℕ} {W W' : ℕ → ℕ → ℝ} {A B : ℝ}

/-! ### The seventh cell -/

theorem dxMin_ge {c d : ℕ} : 2 / 3 ≤ dxMin S T c d := by
  unfold dxMin; split_ifs <;> norm_num

theorem dxMin_ge_one {c d : ℕ} (hc : c ∈ T) : 1 ≤ dxMin S T c d := by
  unfold dxMin; split_ifs with h1 h2
  · norm_num
  · exact absurd hc h2.1
  · exact le_rfl

theorem dxMin_swap (c d : ℕ) : dxMin T S d c = dxMin S T c d := by
  unfold dxMin
  by_cases h1 : c ∈ T <;> by_cases h2 : d ∈ S <;> simp [h1, h2]

/-- **No cell of a matched six-family is the seventh cell** when the lists share two colours: the
bijection of the six-family fixes the shared colours, so it pairs the two unshared ones. -/
theorem matched_not_seventh (hS : S.card = 3) (hT : T.card = 3) (hST : (S ∩ T).card = 2)
    {p q : Fin 6 → ℕ} (hm : Matched S T p q) (hpq : ∀ i, p i ≠ q i) (i : Fin 6) :
    ¬ (p i ∉ T ∧ q i ∉ S) := by
  obtain ⟨α, β, hα, hβ, hαm, hβm, hab⟩ := hm
  obtain ⟨κ, hκb, hκ⟩ := matched_reindex hα hβ hab
  obtain ⟨j, rfl⟩ := hκb.2 i
  rw [(hκ j).1, (hκ j).2]
  rintro ⟨hs, ht⟩
  have hne : (offPair j).1 ≠ (offPair j).2 := offPair_ne j
  -- the enumerations are aligned
  have hal : ∀ x y, α x = β y → x = y := by
    intro x y e
    by_contra hxy
    obtain ⟨k, hk1, hk2⟩ := hab x y hxy
    exact hpq k (hk1.trans (e.trans hk2.symm))
  -- the two other colours of `S` are shared
  have hsub : S ∩ T ⊆ S.erase (α (offPair j).1) := fun x hx => by
    obtain ⟨hxS, hxT⟩ := mem_inter.mp hx
    exact mem_erase.mpr ⟨fun e => hs (e ▸ hxT), hxS⟩
  have hcard : (S.erase (α (offPair j).1)).card = 2 := by
    rw [card_erase_of_mem (hαm _), hS]
  have heq : S ∩ T = S.erase (α (offPair j).1) :=
    eq_of_subset_of_card_le hsub (by rw [hcard, hST])
  have hbT : α (offPair j).2 ∈ T := by
    have : α (offPair j).2 ∈ S.erase (α (offPair j).1) :=
      mem_erase.mpr ⟨fun e => hne (hα e).symm, hαm _⟩
    rw [← heq] at this
    exact (mem_inter.mp this).2
  rw [← image_enum hT hβ hβm] at hbT
  obtain ⟨y, -, hy⟩ := mem_image.mp hbT
  have hyb := hal _ _ hy.symm
  rw [hyb, hy] at ht
  exact ht (hαm _)

/-! ### Monotonicity, scaling, transposition, the hexagon bound -/

theorem HexB.mono (h : HexB S T W A B) (h0 : ∀ c d, 0 ≤ W c d)
    (hle : ∀ c ∈ S, ∀ d ∈ T, c ≠ d → W c d ≤ W' c d) : HexB S T W' A B := by
  intro p q hm hpq
  exact (h p q hm hpq).trans (Finset.prod_le_prod₀ (fun i _ => h0 _ _)
    fun i _ => hle _ (hm.mem i).1 _ (hm.mem i).2 (hpq i))

theorem HexB.smul {k : ℝ} (h : HexB S T W A B) (hk : 0 ≤ k) :
    HexB S T (fun c d => k * W c d) (k * A) B := by
  intro p q hm hpq
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow,
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h p q hm hpq) (pow_nonneg hk 6)

theorem HexB.swap (h : HexB S T W A B) : HexB T S (fun d c => W c d) A B := fun p q hm hpq =>
  h q p hm.symm fun i => (hpq i).symm

theorem HexB.anti {B' : ℝ} (h : HexB S T W A B) (hA : 0 ≤ A) (hB : B' ≤ B) : HexB S T W A B' :=
  fun p q hm hpq => le_trans (mul_le_mul_of_nonneg_right hB (pow_nonneg hA 6)) (h p q hm hpq)

theorem HexB.hex (h : HexB S T W A B) (hA : 0 ≤ A) (hB : 1 ≤ B) : Hex S T W A := fun p q hm hpq =>
  le_trans (by nlinarith [pow_nonneg hA 6]) (h p q hm hpq)

theorem Hex.hexB (h : Hex S T W A) : HexB S T W A 1 := fun p q hm hpq => by
  rw [one_mul]; exact h p q hm hpq

theorem DomX.mono (h : DomX S T W A) (hle : ∀ c ∈ S, ∀ d ∈ T, c ≠ d → W c d ≤ W' c d) :
    DomX S T W' A :=
  ⟨h.1, fun c hc d hd hcd => (h.2 c hc d hd hcd).trans (hle c hc d hd hcd)⟩

theorem DomX.smul {k : ℝ} (h : DomX S T W A) (hk : 0 ≤ k) :
    DomX S T (fun c d => k * W c d) (k * A) :=
  ⟨h.1, fun c hc d hd hcd => by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h.2 c hc d hd hcd) hk⟩

theorem DomX.swap (h : DomX S T W A) : DomX T S (fun d c => W c d) A :=
  ⟨by rw [inter_comm]; exact h.1, fun d hd c hc hdc => by
    rw [dxMin_swap]; exact h.2 c hc d hd (Ne.symm hdc)⟩

/-- **DX has the hexagon bound**: a matched six-family avoids the seventh cell. -/
theorem DomX.hex (hS : S.card = 3) (hT : T.card = 3) (h : DomX S T W A) (hA : 0 ≤ A) :
    Hex S T W A := by
  intro p q hm hpq
  have key : ∀ i, A ≤ W (p i) (q i) := by
    intro i
    have hmem := hm.mem i
    refine le_trans ?_ (h.2 _ hmem.1 _ hmem.2 (hpq i))
    have h1 : 1 ≤ dxMin S T (p i) (q i) := by
      unfold dxMin
      split_ifs with h1 h2
      · norm_num
      · exact absurd h2 (matched_not_seventh hS hT h.1 hm hpq i)
      · exact le_rfl
    nlinarith
  calc A ^ 6 = ∏ _i : Fin 6, A := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hA) fun i _ => key i

theorem Dominant.smul {k : ℝ} (h : Dominant S T W A) (hk : 0 ≤ k) :
    Dominant S T (fun c d => k * W c d) (k * A) := fun c hc d hd hcd =>
  mul_le_mul_of_nonneg_left (h c hc d hd hcd) hk

theorem Dominant.mono (h : Dominant S T W A) (hle : ∀ c ∈ S, ∀ d ∈ T, c ≠ d → W c d ≤ W' c d) :
    Dominant S T W' A := fun c hc d hd hcd => (h c hc d hd hcd).trans (hle c hc d hd hcd)

variable {Wk : Finset ℕ → Finset ℕ → (ℕ → ℕ → ℝ) → ℝ → Prop}

theorem AutoCls.mono (hW : WeakSpec Wk) (h : AutoCls Wk S T W A) (h0 : ∀ c d, 0 ≤ W c d)
    (hle : ∀ c ∈ S, ∀ d ∈ T, c ≠ d → W c d ≤ W' c d) : AutoCls Wk S T W' A := by
  rcases h with h | h | h | h
  · exact Or.inl (Dominant.mono h hle)
  · exact Or.inr (Or.inl (h.mono hle))
  · exact Or.inr (Or.inr (Or.inl (hW.mono _ _ _ _ _ h h0 hle)))
  · exact Or.inr (Or.inr (Or.inr (h.mono h0 hle)))

theorem AutoCls.smul (hW : WeakSpec Wk) {k : ℝ} (h : AutoCls Wk S T W A) (hk : 0 < k) :
    AutoCls Wk S T (fun c d => k * W c d) (k * A) := by
  rcases h with h | h | h | h
  · exact Or.inl (Dominant.smul h hk.le)
  · exact Or.inr (Or.inl (h.smul hk.le))
  · exact Or.inr (Or.inr (Or.inl (hW.smul _ _ _ _ _ hk h)))
  · exact Or.inr (Or.inr (Or.inr (h.smul hk.le)))

theorem AutoCls.swap (hW : WeakSpec Wk) (h : AutoCls Wk S T W A) :
    AutoCls Wk T S (fun d c => W c d) A := by
  rcases h with h | h | h | h
  · exact Or.inl (Dominant.swap h)
  · exact Or.inr (Or.inl h.swap)
  · exact Or.inr (Or.inr (Or.inl (hW.swap _ _ _ _ h)))
  · exact Or.inr (Or.inr (Or.inr h.swap))

/-- **Every state has the hexagon bound** (the note's "`∏_M N ≥ 1` on every six-family"). -/
theorem AutoCls.hex (hW : WeakSpec Wk) (hS : S.card = 3) (hT : T.card = 3)
    (h : AutoCls Wk S T W A) (hA : 0 ≤ A) : Hex S T W A := by
  rcases h with h | h | h | h
  · exact Dominant.hex h hA
  · exact DomX.hex hS hT h hA
  · exact (hW.hex _ _ _ _ hA h).hex hA (by norm_num)
  · exact h.hex hA (by norm_num)

/-! ### The class system -/

/-- The two tags: `plain` (the `Dominant` class) and `auto` (the union class). -/
inductive ATag
  | plain
  | auto
  deriving DecidableEq

/-- The class of a tag. -/
def acls (Wk : Finset ℕ → Finset ℕ → (ℕ → ℕ → ℝ) → ℝ → Prop) :
    ATag → Finset ℕ → Finset ℕ → (ℕ → ℕ → ℝ) → ℝ → Prop
  | .plain => Dominant
  | .auto => AutoCls Wk

theorem acls_mul_dom (hW : WeakSpec Wk) (t : ATag) (S T : Finset ℕ) (W W' : ℕ → ℕ → ℝ)
    (A A' : ℝ) (hA : 0 ≤ A) (hA' : 0 ≤ A') (h0 : ∀ c d, 0 ≤ W c d) (h0' : ∀ c d, 0 ≤ W' c d)
    (hd : Dominant S T W' A') (h : acls Wk t S T W A) :
    acls Wk t S T (fun c d => W' c d * W c d) (A' * A) := by
  cases t with
  | plain => exact Dominant.mul hA' hA hd h
  | auto =>
    show AutoCls Wk S T _ _
    rcases hA'.lt_or_eq with hA'p | hA'0
    · refine (AutoCls.smul hW (h : AutoCls Wk S T W A) hA'p).mono hW
        (fun c d => mul_nonneg hA'p.le (h0 c d)) fun c hc d hd' hcd => ?_
      exact mul_le_mul_of_nonneg_right (hd c hc d hd' hcd) (h0 c d)
    · refine Or.inl fun c _ d _ _ => ?_
      rw [← hA'0, zero_mul]
      exact mul_nonneg (h0' c d) (h0 c d)

/-- **The class system of the automaton**: `plain` is `Dominant`, `auto` is the union class. -/
def autoSys (hW : WeakSpec Wk) : ClassSys where
  Tag := ATag
  plain := .plain
  cls := acls Wk
  of_dom t S T W A _ h := by
    cases t with
    | plain => exact h
    | auto => exact Or.inl h
  dom_of_plain _ _ _ _ h := h
  mul_dom t S T W W' A A' hA hA' h0 h0' hd h := acls_mul_dom hW t S T W W' A A' hA hA' h0 h0' hd h

end Outerplanar.Full
