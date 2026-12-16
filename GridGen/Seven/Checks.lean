/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import GridGen.Seven.Data
import GridGen.MathlibImports

/-!
# Integer enclosures for the seven-row transfer

Three transient boxes lead to a single invariant box. All coordinates are relative to
coordinate zero. Keeping the scale as a multiplier avoids divisions and rounding in the
induction. The certificate is about the concrete matrix in Data. Its interpretation as a
count of compatible columns is a separate combinatorial obligation.
-/

namespace GridGen.Seven
open Finset

abbrev Orbit := Fin 116
abbrev Phase := Fin 4
abbrev Vec := Orbit → ℤ
abbrev scale : ℤ := 10000000

def entry (a : List (List ℕ)) (i j : ℕ) : ℤ := (a.getD i []).getD j 0
def get12 (row : ℕ) (j : Orbit) : ℤ :=
  Int.ofNat (Nat.land (Nat.shiftRight row (Nat.mul 12 j.val)) 4095)
def get24 (row : ℕ) (j : Orbit) : ℤ :=
  Int.ofNat (Nat.land (Nat.shiftRight row (Nat.mul 24 j.val)) 16777215)
def mat (i j : Orbit) := get12 (matrix.getD i 0) j
def lo (d : Phase) := get24 (lower.getD d 0)
def hi (d : Phase) := get24 (upper.getD d 0)
def advance (d : Phase) : Phase := ⟨min (d.val + 1) 3, by omega⟩

def step (v : Vec) (i : Orbit) : ℤ := ∑ j, mat i j * v j
def future : ℕ → Vec
  | 0 => fun _ => 1
  | n+1 => step (future n)

def phase : ℕ → Phase
  | 0 => 0
  | n+1 => advance (phase n)

def Enclosed (d : Phase) (v : Vec) : Prop :=
  0 ≤ v 0 ∧ ∀ i, lo d i * v 0 ≤ scale * v i ∧ scale * v i ≤ hi d i * v 0

/-- The worst value of a linear form on the box is the sum of the coordinate minima. -/
def floorSum (d : Phase) (c : Vec) : ℤ :=
  ∑ j, min (c j * lo d j) (c j * hi d j)

def below (d : Phase) (i j : Orbit) : ℤ :=
  scale * mat i j - lo (advance d) i * mat 0 j

def above (d : Phase) (i j : Orbit) : ℤ :=
  hi (advance d) i * mat 0 j - scale * mat i j


-- Splitting by phase bounds the memory used by each kernel reduction.
set_option maxHeartbeats 5000000 in
private theorem transition0 : ∀ i : Orbit,
    0 ≤ floorSum 0 (below 0 i) ∧ 0 ≤ floorSum 0 (above 0 i) := by
  decide +kernel

set_option maxHeartbeats 5000000 in
private theorem transition1 : ∀ i : Orbit,
    0 ≤ floorSum 1 (below 1 i) ∧ 0 ≤ floorSum 1 (above 1 i) := by
  decide +kernel

set_option maxHeartbeats 5000000 in
private theorem transition2 : ∀ i : Orbit,
    0 ≤ floorSum 2 (below 2 i) ∧ 0 ≤ floorSum 2 (above 2 i) := by
  decide +kernel

set_option maxHeartbeats 5000000 in
private theorem transition3 : ∀ i : Orbit,
    0 ≤ floorSum 3 (below 3 i) ∧ 0 ≤ floorSum 3 (above 3 i) := by
  decide +kernel

theorem transitionChecks : ∀ d : Phase, ∀ i : Orbit,
    0 ≤ floorSum d (below d i) ∧ 0 ≤ floorSum d (above d i) := by
  intro d
  fin_cases d
  · exact transition0
  · exact transition1
  · exact transition2
  · exact transition3

theorem rangeChecks : ∀ d : Phase, ∀ i : Orbit,
    9300000 ≤ lo d i ∧ hi d i ≤ scale := by decide +kernel

theorem initialChecks : ∀ i : Orbit, lo 0 i = scale ∧ hi 0 i = scale := by decide +kernel

end GridGen.Seven
