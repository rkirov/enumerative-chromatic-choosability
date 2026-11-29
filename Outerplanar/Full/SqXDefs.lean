/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.SqGFace

/-!
# Composite records: the steps out of W (milestone M7, the checker)

Component C6 (T1–T3) of the full outerplanar 3-ECC proof (agy, 2026-11-28 interactive session;
`ai_research_notes/OUTERPLANAR_FULL_3ECC_2026-11-28.md`): a face with a side in the transient state
W. A side in W dominates the output of a W-square (`WSq`, `Outerplanar/Full/Weak.lean`), so the
face is a *2-face composite*: the W side is replaced by the three sides of its square, the two outer
ones at their D1 minimum. The note certifies these composites by exact evaluations and by
pure-integer Gibbs certificates on the composite; this file is the kernel checker for both.

A composite is read as a path `(a, s, u, b)` with three sides, as the squares of
`Outerplanar/Full/SqGDefs.lean`, but a side now has a *kind* (`XSide`):

* `0` — unloaded, at its D1/DX minimum `mm md cd` (scale `12`);
* `1` — loaded (a side with a six-family bound), its cell is the cell `(x, y)` of the path
  (scale `1`);
* `2` — a W side with an S(3) middle, *expanded*: its weight between `x` and `y` through the middle
  cell `(s, t)` is `[¬ E x y] · nbd d₀ x s · nbd d₂ t y` for the W code `wc = (d₀, d₁, d₂, E)`;
  the loaded cell is the middle cell `(s, t)` (scale `3`, the constant of the W-square);
* `3` — a W side with a dominant middle (W_bare): the fixed table `[¬ E x y] · wcnt` (scale `3`);
* `4` — the identity (a triangle read as a square, scale `1`).

`sw k x y c` is the weight of a side of kind `k` between `x` and `y` with loaded cell `c` (cell
`(0, 0)` on the unloaded kinds). A record (`XRec`) is then exactly a record of `SqGDefs` with the
side weights `sw` and the constant `kcX = (fc · ∏ scale)⁶`, `fc` the constant of the face (`3` for a
square, `1` for a triangle). The tables `xQ` are the exact outputs of composites without loaded
sides.

The checker is written for the kernel: explicit Booleans and sums, no `Finset`.

The automaton proof and the 2-face composites are agy's (2026-11-28 interactive session); the
six-families are Bradshaw–Masařík–Stacho (J. Graph Theory 2022, Theorem 3.2). Formal statements
new to this project; formalized by Claude.
-/

namespace Outerplanar.Full

/-! ### Sides -/

/-- **A side of a composite.** -/
structure XSide where
  /-- the kind: `0` unloaded minimum, `1` loaded, `2` W expanded, `3` W bare, `4` identity -/
  kd : Fin 5
  /-- the mode of an unloaded side -/
  md : Fin 3
  /-- the code of an unloaded or loaded side -/
  cd : Fin 3 → Bool
  /-- the W code of a W side -/
  wc : SqCode

/-- The bare output of a W code, explicitly. -/
def wcntX (c : SqCode) (a b : Fin 3) : ℕ := cntX (nbd c.d0) (nbd c.d1) (nbd c.d2) a b

/-- **The weight of a side** between `x` and `y`, with loaded cell `c`. -/
def sw (k : XSide) (x y : Fin 3) (c : Cell) : ℕ :=
  if k.kd = 0 then (if c = (0, 0) then mm k.md k.cd x y else 0)
  else if k.kd = 1 then (if c = (x, y) then 1 else 0)
  else if k.kd = 2 then
    (if k.wc.E x y = true then 0 else nbd k.wc.d0 x c.1 * nbd k.wc.d2 c.2 y)
  else if k.kd = 3 then (if c = (0, 0) ∧ k.wc.E x y = false then wcntX k.wc x y else 0)
  else (if c = (0, 0) ∧ x = y then 1 else 0)

/-- The scale of a side. -/
def sclX (k : XSide) : ℕ :=
  if k.kd = 0 then 12 else if k.kd = 2 ∨ k.kd = 3 then 3 else 1

/-- The side carries a loaded cell. -/
def ldk (k : XSide) : Bool := decide (k.kd = 1) || decide (k.kd = 2)

/-! ### Records -/

/-- **A composite record.** -/
structure XRec where
  /-- the sides -/
  sd : Fin 3 → XSide
  /-- the constant of the face -/
  fc : ℕ
  /-- the pinned root matching -/
  s0 : Fin 6
  /-- the weights of the child matchings on each loaded side (summing to `r`) -/
  mu : Fin 3 → Fin 6 → ℕ
  /-- the mass of every root cell -/
  r : ℕ
  /-- numerator of the ratio -/
  Rn : ℕ
  /-- denominator of the ratio -/
  Rd : ℕ
  /-- the number of entries -/
  cnt : ℕ
  /-- the entries, packed as in `GRec` -/
  pk : ℕ

/-- The weight of the paths from `a` to `b` through the loaded cells `y`. -/
def pathX (g : XRec) (a b : Fin 3) (y : Cells) : ℕ :=
  sw (g.sd 0) a 0 y.1 * sw (g.sd 1) 0 0 y.2.1 * sw (g.sd 2) 0 b y.2.2 +
  sw (g.sd 0) a 0 y.1 * sw (g.sd 1) 0 1 y.2.1 * sw (g.sd 2) 1 b y.2.2 +
  sw (g.sd 0) a 0 y.1 * sw (g.sd 1) 0 2 y.2.1 * sw (g.sd 2) 2 b y.2.2 +
  sw (g.sd 0) a 1 y.1 * sw (g.sd 1) 1 0 y.2.1 * sw (g.sd 2) 0 b y.2.2 +
  sw (g.sd 0) a 1 y.1 * sw (g.sd 1) 1 1 y.2.1 * sw (g.sd 2) 1 b y.2.2 +
  sw (g.sd 0) a 1 y.1 * sw (g.sd 1) 1 2 y.2.1 * sw (g.sd 2) 2 b y.2.2 +
  sw (g.sd 0) a 2 y.1 * sw (g.sd 1) 2 0 y.2.1 * sw (g.sd 2) 0 b y.2.2 +
  sw (g.sd 0) a 2 y.1 * sw (g.sd 1) 2 1 y.2.1 * sw (g.sd 2) 1 b y.2.2 +
  sw (g.sd 0) a 2 y.1 * sw (g.sd 1) 2 2 y.2.1 * sw (g.sd 2) 2 b y.2.2

/-- The weight of the paths through root cell `i` and loaded cells `y`. -/
def pathTX (g : XRec) (i : Fin 6) (y : Cells) : ℕ :=
  pathX g (gp (perms6 g.s0) i).1 (gp (perms6 g.s0) i).2 y

/-- The mass prescribed on the cell `c` by the child weights `m`. -/
def tgtM (m : Fin 6 → ℕ) (c : Cell) : ℕ :=
  m 0 * b2n (inFam (perms6 0) c) + m 1 * b2n (inFam (perms6 1) c) +
  m 2 * b2n (inFam (perms6 2) c) + m 3 * b2n (inFam (perms6 3) c) +
  m 4 * b2n (inFam (perms6 4) c) + m 5 * b2n (inFam (perms6 5) c)

/-- The total of the child weights. -/
def musumM (m : Fin 6 → ℕ) : ℕ := m 0 + m 1 + m 2 + m 3 + m 4 + m 5

/-- On every loaded side: the weights sum to `r`, and every cell has its prescribed mass. -/
def margOKX (g : XRec) (es : List (ℕ × ℕ)) : Bool :=
  allFin3 fun j => !ldk (g.sd j) || (musumM (g.mu j) == g.r &&
    allCell fun c => lsum es (fun x => decide (ycomp x.2 j = c)) == tgtM (g.mu j) c)

/-- `∏ pathTX^n`. -/
def prodTnX (g : XRec) (es : List (ℕ × ℕ)) : ℕ :=
  (es.map fun e => pathTX g (decK e.1).1 (decK e.1).2 ^ e.2).prod

/-- The constant `(fc · ∏ scale)⁶`. -/
def kcX (g : XRec) : ℕ := (g.fc * (sclX (g.sd 0) * sclX (g.sd 1) * sclX (g.sd 2))) ^ 6

/-- **The check of a record**, on its entries. -/
def checkEX (g : XRec) (es : List (ℕ × ℕ)) : Bool :=
  decide (0 < g.r) && decide (0 < g.Rd) && keysOK es && rowOK es g.r && margOKX g es &&
    Nat.ble (g.Rn ^ g.r * kcX g ^ g.r * prodNn es) (g.Rd ^ g.r * g.r ^ (6 * g.r) * prodTnX g es)

/-- **The check of a record.** -/
def checkX (g : XRec) : Bool := checkEX g (unpack g.cnt g.pk)

/-! ### Exact outputs -/

/-- **The exact output** of a composite without loaded sides, at the root pair `(a, b)`. -/
def xQ (k0 k1 k2 : XSide) (a b : Fin 3) : ℕ :=
  cntX (fun x y => sw k0 x y (0, 0)) (fun x y => sw k1 x y (0, 0)) (fun x y => sw k2 x y (0, 0)) a b

/-- The table of an exact output. -/
def xTab (k0 k1 k2 : XSide) : Fin 3 → Fin 3 → ℕ := fun a b => xQ k0 k1 k2 a b

/-- The scale of a composite: `fc · ∏ scale`. -/
def kX (fc : ℕ) (k0 k1 k2 : XSide) : ℕ := fc * (sclX k0 * sclX k1 * sclX k2)

/-- **The verdict on an exact output** `C` at the root pattern `E`, in units of `K`: D1, DX or
S(3). -/
def verdictX (E : BMat) (C : Fin 3 → Fin 3 → ℕ) (K : ℕ) : Bool :=
  all9 (fun a b => E a b || Nat.ble K (C a b)) ||
  (nTrue (rowHit E) == 2 && all9 (fun a b => E a b || Nat.ble (K * dx12 E a b) (12 * C a b))) ||
  ((!compatB (perms6 0) E || Nat.ble (3 * K ^ 6) (prod6 C (perms6 0))) &&
   (!compatB (perms6 1) E || Nat.ble (3 * K ^ 6) (prod6 C (perms6 1))) &&
   (!compatB (perms6 2) E || Nat.ble (3 * K ^ 6) (prod6 C (perms6 2))) &&
   (!compatB (perms6 3) E || Nat.ble (3 * K ^ 6) (prod6 C (perms6 3))) &&
   (!compatB (perms6 4) E || Nat.ble (3 * K ^ 6) (prod6 C (perms6 4))) &&
   (!compatB (perms6 5) E || Nat.ble (3 * K ^ 6) (prod6 C (perms6 5))))

/-! ### Side constructors -/

/-- An unloaded side with mode `md` and code `d`. -/
def sMM (md : Fin 3) (d : Fin 3 → Bool) : XSide := ⟨0, md, d, w0⟩

/-- A loaded side with code `d`. -/
def sLD (d : Fin 3 → Bool) : XSide := ⟨1, 0, d, w0⟩

/-- An expanded W side with code `c`. -/
def sWX (c : SqCode) : XSide := ⟨2, 0, ![false, false, false], c⟩

/-- A bare W side with code `c`. -/
def sWB (c : SqCode) : XSide := ⟨3, 0, ![false, false, false], c⟩

/-- The identity side. -/
def sID : XSide := ⟨4, 0, ![false, false, false], w0⟩

end Outerplanar.Full
