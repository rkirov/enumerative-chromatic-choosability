/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.Weak

/-!
# Squares with D1 and DX sides: the finite check (milestone M5, the checker)

Component C2 of the full outerplanar 3-ECC proof (agy, 2026-11-28 interactive session;
`ai_research_notes/OUTERPLANAR_FULL_3ECC_2026-11-28.md`): a square whose three sides are D1 or DX
gives D1, DX, S(3) or W on its root. In normal form (`SqCode`: enumerations aligned around the
square) the sides enter through their minima scaled by `12` (`m12`: `12` for D1; `15`, `12`, `8`
for DX), and the root entries through `cntX`, the output in units of `∏ A / 1728`; the output
constant is `faceConst3 2 = 3`, so D1 is `cntX ≥ 5184`.

The checker is written for the kernel (`decide +kernel`): explicit conjunctions over the nine cells
(`all9`) and explicit sums and products, no `Finset` (see the kernel-cost notes of this
repository). `sliceB d0 d1 d2` runs over all `2⁹` root patterns `E` (`allBMat`), skips those that
four lists cannot have (`consB`: not a partial injection, or three equal colours around the square
without the fourth), and checks a verdict for every admissible choice of side tags (`tags`).

Formal statements new to this project; formalized by Claude.
-/

namespace Outerplanar.Full

open Finset

/-- The minimum of a side with code `d`, D1 (`t = false`) or DX (`t = true`), scaled by `12`. -/
def m12 (t : Bool) (d : Fin 3 → Bool) (s u : Fin 3) : ℕ :=
  if s = u ∧ d s = true then 0
  else if t = false then 12
  else if d s = true ∧ d u = true then 15
  else if d s = false ∧ d u = false then 8 else 12

/-- An output entry of a square, explicitly. -/
def cntX (M0 M1 M2 : Fin 3 → Fin 3 → ℕ) (a b : Fin 3) : ℕ :=
  M0 a 0 * (M1 0 0 * M2 0 b + M1 0 1 * M2 1 b + M1 0 2 * M2 2 b) +
  M0 a 1 * (M1 1 0 * M2 0 b + M1 1 1 * M2 1 b + M1 1 2 * M2 2 b) +
  M0 a 2 * (M1 2 0 * M2 0 b + M1 2 1 * M2 1 b + M1 2 2 * M2 2 b)

theorem cntX_eq (M0 M1 M2 : Fin 3 → Fin 3 → ℕ) (a b : Fin 3) :
    cntX M0 M1 M2 a b = ∑ s, ∑ u, M0 a s * M1 s u * M2 u b := by
  simp only [cntX, Fin.sum_univ_three]; ring

/-- The minimum of DX at the root, scaled by `12`. -/
def dx12 (E : BMat) (a b : Fin 3) : ℕ :=
  if rowHit E a = true ∧ colHit E b = true then 15
  else if rowHit E a = false ∧ colHit E b = false then 8 else 12

/-- All nine cells. -/
def all9 (p : Fin 3 → Fin 3 → Bool) : Bool :=
  p 0 0 && p 0 1 && p 0 2 && p 1 0 && p 1 1 && p 1 2 && p 2 0 && p 2 1 && p 2 2

theorem all9_spec {p : Fin 3 → Fin 3 → Bool} (h : all9 p = true) (a b : Fin 3) : p a b = true := by
  simp only [all9, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h00, h01⟩, h02⟩, h10⟩, h11⟩, h12⟩, h20⟩, h21⟩, h22⟩ := h
  fin_cases a <;> fin_cases b <;> assumption

theorem all9_intro {p : Fin 3 → Fin 3 → Bool} (h : ∀ a b, p a b = true) : all9 p = true := by
  simp only [all9, h, Bool.and_self]

/-- The number of `true` values. -/
def nTrue (d : Fin 3 → Bool) : ℕ :=
  (if d 0 = true then 1 else 0) + (if d 1 = true then 1 else 0) + (if d 2 = true then 1 else 0)

theorem card_filter_eq_nTrue : ∀ d : Fin 3 → Bool,
    (univ.filter fun a => d a = true).card = nTrue d := by decide

/-- `σ` sends the common colours of `E` to themselves (for a permutation `σ`). -/
def compatB (σ : Fin 3 → Fin 3) (E : BMat) : Bool := all9 fun c d => !E c d || decide (σ c = d)

/-- The product over the six cells of a matching. -/
def prod6 (C : Fin 3 → Fin 3 → ℕ) (σ : Fin 3 → Fin 3) : ℕ :=
  C 0 (σ 1) * C 0 (σ 2) * C 1 (σ 0) * C 1 (σ 2) * C 2 (σ 0) * C 2 (σ 1)

theorem prod6_eq (C : Fin 3 → Fin 3 → ℕ) (σ : Fin 3 → Fin 3) :
    prod6 C σ = ∏ k, C (gp σ k).1 (gp σ k).2 := by
  simp only [prod6, Fin.prod_univ_six, gp, offPair]
  rfl

/-- The S(3) test at the six matchings. -/
def vS3 (E : BMat) (C : Fin 3 → Fin 3 → ℕ) : Bool :=
  (!compatB (perms6 0) E || Nat.ble (3 * 5184 ^ 6) (prod6 C (perms6 0))) &&
  (!compatB (perms6 1) E || Nat.ble (3 * 5184 ^ 6) (prod6 C (perms6 1))) &&
  (!compatB (perms6 2) E || Nat.ble (3 * 5184 ^ 6) (prod6 C (perms6 2))) &&
  (!compatB (perms6 3) E || Nat.ble (3 * 5184 ^ 6) (prod6 C (perms6 3))) &&
  (!compatB (perms6 4) E || Nat.ble (3 * 5184 ^ 6) (prod6 C (perms6 4))) &&
  (!compatB (perms6 5) E || Nat.ble (3 * 5184 ^ 6) (prod6 C (perms6 5)))

/-- **The verdict**: D1, DX, S(3), or the flag `w` (a W code with D1 sides). -/
def verdictC (E : BMat) (C : Fin 3 → Fin 3 → ℕ) (w : Bool) : Bool :=
  all9 (fun a b => E a b || Nat.ble 5184 (C a b)) ||
  (nTrue (rowHit E) == 2 && all9 (fun a b => E a b || Nat.ble (5184 * dx12 E a b) (12 * C a b))) ||
  vS3 E C || w

/-- What four lists force on a root pattern in normal form. -/
def consB (d0 d1 d2 : Fin 3 → Bool) (E : BMat) : Bool :=
  all9 (fun a b => !(E a b && E a ((b + 1 : Fin 3))) && !(E a b && E (a + 1) b)) &&
  all9 (fun a b => !(E a b && d2 b && d1 b) || (decide (a = b) && d0 a)) &&
  all9 (fun a b => !(E a b && d0 a && d1 a) || (decide (a = b) && d2 a)) &&
  all9 (fun a b => !(E a b && d0 a && d2 b) || (decide (a = b) && d1 a)) &&
  (!(d0 0 && d1 0 && d2 0) || E 0 0) && (!(d0 1 && d1 1 && d2 1) || E 1 1) &&
  (!(d0 2 && d1 2 && d2 2) || E 2 2)

/-- The code is one of the codes of W. -/
def inWB (d0 d1 d2 : Fin 3 → Bool) (E : BMat) : Bool :=
  wCodes.any fun c => decide (c.d0 = d0) && decide (c.d1 = d1) && decide (c.d2 = d2) &&
    decide (c.E = E)

/-- The admissible tags of a side: DX only if its lists share two colours. -/
def tags (d : Fin 3 → Bool) : List Bool := if nTrue d = 2 then [false, true] else [false]

/-- The matrix of nine Booleans. -/
def mkB (b00 b01 b02 b10 b11 b12 b20 b21 b22 : Bool) : BMat :=
  ![![b00, b01, b02], ![b10, b11, b12], ![b20, b21, b22]]

/-- All `2⁹` root patterns. -/
def allBMat (p : BMat → Bool) : Bool :=
  [false, true].all fun b00 => [false, true].all fun b01 => [false, true].all fun b02 =>
  [false, true].all fun b10 => [false, true].all fun b11 => [false, true].all fun b12 =>
  [false, true].all fun b20 => [false, true].all fun b21 => [false, true].all fun b22 =>
  p (mkB b00 b01 b02 b10 b11 b12 b20 b21 b22)

theorem bmat_eq (E : BMat) :
    E = mkB (E 0 0) (E 0 1) (E 0 2) (E 1 0) (E 1 1) (E 1 2) (E 2 0) (E 2 1) (E 2 2) := by
  funext a b; fin_cases a <;> fin_cases b <;> rfl

theorem mem_bools (b : Bool) : b ∈ [false, true] := by cases b <;> simp

theorem allBMat_spec {p : BMat → Bool} (h : allBMat p = true) (E : BMat) : p E = true := by
  rw [bmat_eq E]
  simp only [allBMat, List.all_eq_true] at h
  exact h _ (mem_bools _) _ (mem_bools _) _ (mem_bools _) _ (mem_bools _) _ (mem_bools _) _
    (mem_bools _) _ (mem_bools _) _ (mem_bools _) _ (mem_bools _)

/-- **One slice of the finite check**: the codes `d0 d1 d2` of the path edges are fixed. -/
def sliceB (d0 d1 d2 : Fin 3 → Bool) : Bool :=
  allBMat fun E => !consB d0 d1 d2 E ||
    ((tags d0).all fun t0 => (tags d1).all fun t1 => (tags d2).all fun t2 =>
      verdictC E (cntX (m12 t0 d0) (m12 t1 d1) (m12 t2 d2))
        (!t0 && !t1 && !t2 && inWB d0 d1 d2 E))

/-- The eight codes. -/
def codes3 : List (Fin 3 → Bool) :=
  [![false, false, false], ![false, false, true], ![false, true, false], ![false, true, true],
   ![true, false, false], ![true, false, true], ![true, true, false], ![true, true, true]]

theorem mem_codes3 : ∀ d : Fin 3 → Bool, d ∈ codes3 := by decide

end Outerplanar.Full
