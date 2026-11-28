/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.Sq0

/-!
# Gibbs records for squares with loaded sides: the checker (milestone M6)

Components C3–C5 of the full outerplanar 3-ECC proof (agy, 2026-11-28 interactive session;
`ai_research_notes/OUTERPLANAR_FULL_3ECC_2026-11-28.md`): squares with one, two or three loaded
sides (sides in S(3), or more generally with a six-family bound `B`). A square is read in normal
form (`Outerplanar/Full/Sq0.lean`): the enumerations `α, γ₀, γ₁, β` of its four lists are aligned
along the path, so the path edges have the diagonal patterns `diagP d`. A path of the square is
`(a, s, u, b)`, with cells `(a, s)`, `(s, u)`, `(u, b)` on the three sides.

A record (`GRec`) is a pure-integer Gibbs certificate in agy's format, aggregated by cells:

* the loaded sides (`ld`), the codes `cd` and modes `md` of the unloaded sides (an unloaded side
  enters through its minimum `mm`, scaled by `12`: mode `0` is the D1 minimum, `1` the DX minimum,
  `2` the pointwise minimum of the two);
* the pinned root matching `perms6 s0` and, on each loaded side `j`, integer weights `mu j f` of the
  child matchings `perms6 f`, summing to `r` (agy pins one child matching: `mu j = r · e_f`; a
  mixture of the matchings compatible with the side's lists is the dual of the full S(B) polytope,
  and is needed for the squares whose loaded side shares one colour);
* masses `n` on pairs (root cell `i`, loaded cells `y`), packed into one number (`unpack`); every
  root cell has mass `r`, every cell `c` of a loaded side has mass `∑_f mu j f · [c ∈ perms6 f]`;
* the ratio `Rn / Rd`.

`pathT g i y` is the total weight of the paths through root cell `i` and loaded cells `y`.
`checkG` checks the marginals and the integer inequality
`Rn^r · kc^r · ∏ n^n ≤ Rd^r · r^(6r) · ∏ pathT^n` (`kc = 3⁶ · 12^(6 · #unloaded)`). Its soundness
(`Outerplanar/Full/SqGSound.lean`) is `gibbs_pow`.

A record's validity does not depend on the root pattern `E` nor on the codes of the loaded sides:
`E` only decides which root matchings are needed, and a loaded code which child matchings may carry
weight (`serves`). So one record serves every square with the same unloaded sides.

The checker is written for the kernel: explicit Booleans and sums, no `Finset`.

The automaton proof is agy's; the six-families are those of Bradshaw, Masařík and Stacho
(J. Graph Theory 2022, Theorem 3.2). Formal statements new to this project; formalized by Claude.
-/

namespace Outerplanar.Full

/-! ### Minima, cells, matchings -/

/-- The minimum of an unloaded side with code `d`, scaled by `12`. Mode `0`: the D1 minimum;
mode `1`: the DX minimum (`m12 true`); mode `2`: a lower bound for D1 and DX alike (`8` on the
seventh cell, `12` elsewhere). -/
def mm (md : Fin 3) (d : Fin 3 → Bool) (s u : Fin 3) : ℕ :=
  if s = u ∧ d s = true then 0
  else if md = 0 then 12
  else if md = 1 ∧ d s = true ∧ d u = true then 15
  else if d s = false ∧ d u = false then 8 else 12

/-- The index of a cell in the six cells of a matching. -/
def famIdx (σ : Fin 3 → Fin 3) (c : Fin 3 × Fin 3) : Option (Fin 6) :=
  if gp σ 0 = c then some 0 else if gp σ 1 = c then some 1 else if gp σ 2 = c then some 2
  else if gp σ 3 = c then some 3 else if gp σ 4 = c then some 4
  else if gp σ 5 = c then some 5 else none

/-- A cell of a side: a pair of indices. -/
abbrev Cell := Fin 3 × Fin 3

/-- The loaded cells of a path: one cell per side (`(0, 0)` on unloaded sides). -/
abbrev Cells := Cell × Cell × Cell

/-- The cell of side `j`. -/
def ycomp (y : Cells) (j : Fin 3) : Cell := if j = 0 then y.1 else if j = 1 then y.2.1 else y.2.2

/-- The cell is one of the six cells of the matching `σ`. -/
def inFam (σ : Fin 3 → Fin 3) (c : Cell) : Bool := (famIdx σ c).isSome

/-! ### Records -/

/-- **A Gibbs record** for a square with loaded sides. -/
structure GRec where
  /-- the loaded sides -/
  ld : Fin 3 → Bool
  /-- the codes of the sides (only the unloaded ones are used) -/
  cd : Fin 3 → Fin 3 → Bool
  /-- the modes of the unloaded sides -/
  md : Fin 3 → Fin 3
  /-- the pinned root matching -/
  s0 : Fin 6
  /-- the weights of the child matchings `perms6 f` on each loaded side (summing to `r`) -/
  mu : Fin 3 → Fin 6 → ℕ
  /-- the mass of every root cell -/
  r : ℕ
  /-- numerator of the ratio -/
  Rn : ℕ
  /-- denominator of the ratio -/
  Rd : ℕ
  /-- the number of entries -/
  cnt : ℕ
  /-- the entries, packed: `key · 2^16 + n` in 32-bit words,
  `key = i + 6 (c₀ + 9 c₁ + 81 c₂)`, `cⱼ = 3 p + q` for the cell `(p, q)` of side `j` -/
  pk : ℕ

/-- The cell of side `j` on a path, if loaded. -/
def lcell (g : GRec) (c : Cell) (j : Fin 3) : Cell := if g.ld j = true then c else (0, 0)

/-- The loaded cells of the path `(a, s, u, b)`. -/
def yOf (g : GRec) (a s u b : Fin 3) : Cells := (lcell g (a, s) 0, lcell g (s, u) 1, lcell g (u, b) 2)

/-- The weight of side `j` on a cell: its minimum if unloaded, `1` if loaded. -/
def ewt (g : GRec) (c : Cell) (j : Fin 3) : ℕ :=
  if g.ld j = true then 1 else mm (g.md j) (g.cd j) c.1 c.2

/-- The weight of the path `(a, s, u, b)` from its unloaded sides. -/
def wtOf (g : GRec) (a s u b : Fin 3) : ℕ := ewt g (a, s) 0 * ewt g (s, u) 1 * ewt g (u, b) 2

/-- The path `(a, s, u, b)` if its loaded cells are `y`. -/
def pterm (g : GRec) (a b : Fin 3) (y : Cells) (s u : Fin 3) : ℕ :=
  if yOf g a s u b = y then wtOf g a s u b else 0

/-- The weight of the paths from `a` to `b` through the loaded cells `y`. -/
def pathAB (g : GRec) (a b : Fin 3) (y : Cells) : ℕ :=
  pterm g a b y 0 0 + pterm g a b y 0 1 + pterm g a b y 0 2 +
  pterm g a b y 1 0 + pterm g a b y 1 1 + pterm g a b y 1 2 +
  pterm g a b y 2 0 + pterm g a b y 2 1 + pterm g a b y 2 2

/-- The weight of the paths through root cell `i` and loaded cells `y`. -/
def pathT (g : GRec) (i : Fin 6) (y : Cells) : ℕ :=
  pathAB g (gp (perms6 g.s0) i).1 (gp (perms6 g.s0) i).2 y

/-! ### Entries -/

/-- The entries `(key, n)` of a packed table. -/
def unpack : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | c + 1, p => ((p % 4294967296) / 65536, p % 65536) :: unpack c (p / 4294967296)

/-- A cell from its number. -/
def cellN (n : ℕ) : Cell := (Fin.ofNat 3 ((n % 9) / 3), Fin.ofNat 3 n)

/-- A key, decoded. -/
def decK (k : ℕ) : Fin 6 × Cells := (Fin.ofNat 6 k, cellN (k / 6), cellN (k / 54), cellN (k / 486))

/-- The keys are below `6 · 9³` and strictly increasing. -/
def keysOK : List (ℕ × ℕ) → Bool
  | [] => true
  | e :: rest => decide (e.1 < 4374) &&
      (match rest with
        | [] => true
        | f :: _ => decide (e.1 < f.1)) && keysOK rest

/-- The mass of the entries with property `p`. -/
def lsum (es : List (ℕ × ℕ)) (p : Fin 6 × Cells → Bool) : ℕ :=
  (es.map fun e => if p (decK e.1) = true then e.2 else 0).sum

/-- All six. -/
def allFin6 (p : Fin 6 → Bool) : Bool := p 0 && p 1 && p 2 && p 3 && p 4 && p 5

/-- All three. -/
def allFin3 (p : Fin 3 → Bool) : Bool := p 0 && p 1 && p 2

/-- All nine cells. -/
def allCell (p : Cell → Bool) : Bool :=
  p (0, 0) && p (0, 1) && p (0, 2) && p (1, 0) && p (1, 1) && p (1, 2) && p (2, 0) && p (2, 1) &&
    p (2, 2)

/-- Every root cell has mass `r`. -/
def rowOK (es : List (ℕ × ℕ)) (r : ℕ) : Bool :=
  allFin6 fun i => lsum es (fun x => decide (x.1 = i)) == r

/-- `1` on true. -/
def b2n (b : Bool) : ℕ := if b = true then 1 else 0

/-- The mass prescribed on the cell `c` of the loaded side `j`. -/
def tgt (g : GRec) (j : Fin 3) (c : Cell) : ℕ :=
  g.mu j 0 * b2n (inFam (perms6 0) c) + g.mu j 1 * b2n (inFam (perms6 1) c) +
  g.mu j 2 * b2n (inFam (perms6 2) c) + g.mu j 3 * b2n (inFam (perms6 3) c) +
  g.mu j 4 * b2n (inFam (perms6 4) c) + g.mu j 5 * b2n (inFam (perms6 5) c)

/-- The total weight of the child matchings of side `j`. -/
def musum (g : GRec) (j : Fin 3) : ℕ :=
  g.mu j 0 + g.mu j 1 + g.mu j 2 + g.mu j 3 + g.mu j 4 + g.mu j 5

/-- On every loaded side: the weights sum to `r`, and every cell has its prescribed mass. -/
def margOK (g : GRec) (es : List (ℕ × ℕ)) : Bool :=
  allFin3 fun j => !g.ld j || (musum g j == g.r &&
    allCell fun c => lsum es (fun x => decide (ycomp x.2 j = c)) == tgt g j c)

/-- `∏ pathT^n`. -/
def prodTn (g : GRec) (es : List (ℕ × ℕ)) : ℕ :=
  (es.map fun e => pathT g (decK e.1).1 (decK e.1).2 ^ e.2).prod

/-- `∏ n^n`. -/
def prodNn (es : List (ℕ × ℕ)) : ℕ := (es.map fun e => e.2 ^ e.2).prod

/-- The scale of the unloaded sides. -/
def scl (g : GRec) (j : Fin 3) : ℕ := if g.ld j = true then 1 else 12

/-- The constant `3⁶ · 12^(6 · #unloaded)`. -/
def kc (g : GRec) : ℕ := 729 * (scl g 0 * scl g 1 * scl g 2) ^ 6

/-- **The check of a record**, on its entries. -/
def checkE (g : GRec) (es : List (ℕ × ℕ)) : Bool :=
  decide (0 < g.r) && decide (0 < g.Rd) && keysOK es && rowOK es g.r && margOK g es &&
    Nat.ble (g.Rn ^ g.r * kc g ^ g.r * prodNn es) (g.Rd ^ g.r * g.r ^ (6 * g.r) * prodTn g es)

/-- **The check of a record.** -/
def checkG (g : GRec) : Bool := checkE g (unpack g.cnt g.pk)

/-! ### Which squares a record serves -/

/-- Equal codes. -/
def eq3 (f h : Fin 3 → Bool) : Bool := (f 0 == h 0) && (f 1 == h 1) && (f 2 == h 2)

/-- **The record `g` serves** the squares with loaded sides `ld`, codes `cd`, tags `t` of the
unloaded sides (`true` = DX), root matching `perms6 s0`, at ratio at least `Rn / Rd`. -/
def serves (g : GRec) (ld : Fin 3 → Bool) (cd : Fin 3 → Fin 3 → Bool) (t : Fin 3 → Bool)
    (s0 : Fin 6) (Rn Rd : ℕ) : Bool :=
  eq3 g.ld ld && decide (g.s0 = s0) && Nat.ble (Rn * g.Rd) (g.Rn * Rd) &&
    allFin3 fun j => if ld j = true then
        allFin6 (fun f => g.mu j f == 0 || compatB (perms6 f) (diagP (cd j)))
      else eq3 (g.cd j) (cd j) && (decide (g.md j = 2) || (decide (g.md j = 1) == t j))

/-- Some record of the list serves the key. -/
def cover (recs : List GRec) (ld : Fin 3 → Bool) (cd : Fin 3 → Fin 3 → Bool) (t : Fin 3 → Bool)
    (s0 : Fin 6) (Rn Rd : ℕ) : Bool :=
  recs.any fun g => serves g ld cd t s0 Rn Rd

/-- No root pattern of four lists with these codes admits the root matching `perms6 s0`. -/
def noNeed (cd : Fin 3 → Fin 3 → Bool) (s0 : Fin 6) : Bool :=
  allBMat fun E => !consB (cd 0) (cd 1) (cd 2) E || !compatB (perms6 s0) E

/-- The codes `![d0, d1, d2]`. -/
def cd3 (d0 d1 d2 : Fin 3 → Bool) : Fin 3 → Fin 3 → Bool := ![d0, d1, d2]

/-- The tags of side `j`: only `false` if it is loaded. -/
def tagsOf (ld : Fin 3 → Bool) (cd : Fin 3 → Fin 3 → Bool) (j : Fin 3) : List Bool :=
  if ld j = true then [false] else tags (cd j)

/-- The root pattern compatible with the matching `perms6 s0` with common colours at the
indices of `m`. -/
def rootPat (s0 : Fin 6) (m : Fin 3 → Bool) : BMat := fun a b => decide (perms6 s0 a = b) && m a

/-- **The coverage of a code triple**: for all tags and root matchings, a record serves the key,
or no root pattern of four lists with these codes admits the root matching, or the square is an
exception (`exc`, the W squares of component C3). The root patterns compatible with a matching are
the `rootPat`. -/
def covKey (recs : List GRec) (ld : Fin 3 → Bool) (cd : Fin 3 → Fin 3 → Bool) (Rn Rd : ℕ)
    (exc : (Fin 3 → Bool) → BMat → Bool) : Bool :=
  (tagsOf ld cd 0).all fun t0 => (tagsOf ld cd 1).all fun t1 => (tagsOf ld cd 2).all fun t2 =>
    allFin6 fun s0 => cover recs ld cd ![t0, t1, t2] s0 Rn Rd ||
      codes3.all fun m => !consB (cd 0) (cd 1) (cd 2) (rootPat s0 m) ||
        exc ![t0, t1, t2] (rootPat s0 m)

/-- The codes of side `j` in a slice: the slice's code if fixed (`fx`), every code otherwise. -/
def choices (fx : Fin 3 → Bool) (base : Fin 3 → Fin 3 → Bool) (j : Fin 3) : List (Fin 3 → Bool) :=
  if fx j = true then [base j] else codes3

/-- **The coverage of a slice** of code triples. -/
def covSlice (recs : List GRec) (ld fx : Fin 3 → Bool) (base : Fin 3 → Fin 3 → Bool) (Rn Rd : ℕ)
    (exc : (Fin 3 → Fin 3 → Bool) → (Fin 3 → Bool) → BMat → Bool) : Bool :=
  (choices fx base 0).all fun d0 => (choices fx base 1).all fun d1 =>
    (choices fx base 2).all fun d2 => covKey recs ld (cd3 d0 d1 d2) Rn Rd (exc (cd3 d0 d1 d2))

/-- **A slice of records**: the records pass, and they cover the slice. -/
def sliceOK (recs : List GRec) (ld fx : Fin 3 → Bool) (base : Fin 3 → Fin 3 → Bool) (Rn Rd : ℕ)
    (exc : (Fin 3 → Fin 3 → Bool) → (Fin 3 → Bool) → BMat → Bool) : Bool :=
  recs.all checkG && covSlice recs ld fx base Rn Rd exc

/-- No exceptions. -/
def noExc : (Fin 3 → Fin 3 → Bool) → (Fin 3 → Bool) → BMat → Bool := fun _ _ _ => false

/-- The exceptions of component C3: the W squares (`inWB`) with D1 outer sides and loaded middle. -/
def wExc : (Fin 3 → Fin 3 → Bool) → (Fin 3 → Bool) → BMat → Bool := fun cd t E =>
  !t 0 && !t 2 && inWB (cd 0) (cd 1) (cd 2) E

end Outerplanar.Full
