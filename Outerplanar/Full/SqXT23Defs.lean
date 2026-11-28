/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.SqXW

/-!
# The steps out of W on squares: the finite checks (milestone M7, T2 and T3)

Components C6-T2 and C6-T3 of the full outerplanar 3-ECC proof (agy, 2026-11-28 interactive
session; `ai_research_notes/OUTERPLANAR_FULL_3ECC_2026-11-28.md`). The checks are organised for
`sqW_frames` (`Outerplanar/Full/SqXW.lean`): a square with a W side `p` is closed by composite
records in the W frame, or by square records in the aligned frame behind `p`.

* **T2** (one W side `p`, two D1/DX sides with codes `da`, `db`): `t2Aln` — in the aligned frame,
  records at ratio `20/17` with the W side loaded (W_1L is in S(51/20)), on every needed key outside
  an explicit list `exc` of exceptions; `t2Adp` — in the W frame, for every W code, tag and root
  pattern the lists allow (`consG`): a verdict on the bare composite, and either no root matching of
  the realigned pattern has an exceptional key, or composite records at ratio `1` cover the root
  pattern;
* **T3** (a free D1/DX side `q`, a W side `j1`, the third side `S(200/81)`): `t3Aln` — aligned
  records at ratio `½` (both loaded sides in S(200/81)); `t3Adp` — in the W frame of `j1`: no
  exceptional realigned key, or composite records for both kinds of W side (expanded, ratio
  `81/200`; bare, ratio `243/200`).

Keys are encoded by `akey`. The automaton proof and its 2-face composites are agy's; formal
statements new to this project; formalized by Claude.
-/

namespace Outerplanar.Full

/-- The two sides other than `p`, in order. -/
def oth (p : Fin 3) (i : Fin 2) : Fin 3 :=
  if p = 0 then i.succ else if p = 1 then (if i = 0 then 0 else 2) else i.castSucc

/-- `k` at `p`, `a` and `b` at the other two sides in order. -/
def place {α : Type} (p : Fin 3) (k a b : α) : Fin 3 → α :=
  fun j => if j = p then k else if j = oth p 0 then a else b

/-- The third side. -/
def thd (q j1 : Fin 3) : Fin 3 := Fin.ofNat 3 (3 - q.val - j1.val)

/-- `kq` at `q`, `kw` at `j1`, `ko` at the third side. -/
def place3 {α : Type} (q j1 : Fin 3) (kq kw ko : α) : Fin 3 → α :=
  fun j => if j = q then kq else if j = j1 then kw else ko

/-- A code as a number. -/
def code3 (d : Fin 3 → Bool) : ℕ := b2n (d 0) + 2 * b2n (d 1) + 4 * b2n (d 2)

/-- **A key**: side, codes, tags, root matching. -/
def akey (p : Fin 3) (cd : Fin 3 → Fin 3 → Bool) (t : Fin 3 → Bool) (s0 : Fin 6) : ℕ :=
  p.val + 3 * (code3 (cd 0) + 8 * (code3 (cd 1) + 8 * (code3 (cd 2) + 8 * (code3 t + 8 * s0.val))))

/-- The aligned codes of W sides. -/
def wRows : List (Fin 3 → Bool) := codes3.filter fun d => nTrue d == 1 || nTrue d == 2

/-- Some root pattern compatible with `perms6 s0` is admitted by an aligned square with codes
`cd`. -/
def neededB (cd : Fin 3 → Fin 3 → Bool) (s0 : Fin 6) : Bool :=
  codes3.any fun m => consG (diagP (cd 0)) (diagP (cd 1)) (diagP (cd 2)) (rootPat s0 m)

/-- The code of side `j` after realignment behind side `p`. -/
def alnC (p : Fin 3) (ρ : Fin 3 → Fin 3) (j : Fin 3) (d : Fin 3 → Bool) : Fin 3 → Bool :=
  if p.val < j.val then d ∘ ρ else d

/-! ### T2 -/

/-- **T2, aligned frame.** -/
def t2Aln (recs : List XRec) (exc : List ℕ) (p : Fin 3) (da db : Fin 3 → Bool) : Bool :=
  wRows.all fun cl => (tags da).all fun ta => (tags db).all fun tb => allFin6 fun s0 =>
    exc.elem (akey p (place p cl da db) (place p false ta tb) s0) ||
    !neededB (place p cl da db) s0 ||
    recs.any fun g => servesX g (place p (sLD cl) (sMM (tmode ta) da) (sMM (tmode tb) db)) 3 s0 20 17

/-- **T2, W frame.** -/
def t2Adp (recs : List XRec) (exc : List ℕ) (p : Fin 3) (da db : Fin 3 → Bool) : Bool :=
  wCodes.all fun c => (tags da).all fun ta => (tags db).all fun tb => pinjs.all fun E =>
    !consG (place p c.E (diagP da) (diagP db) 0) (place p c.E (diagP da) (diagP db) 1)
      (place p c.E (diagP da) (diagP db) 2) E ||
    (verdictX E (xTab (place p (sWB c) (sMM (tmode ta) da) (sMM (tmode tb) db) 0)
        (place p (sWB c) (sMM (tmode ta) da) (sMM (tmode tb) db) 1)
        (place p (sWB c) (sMM (tmode ta) da) (sMM (tmode tb) db) 2)) 1296 &&
     ((allFin6 fun s0 => !compatB (perms6 s0) (rePat E (rhoW c)) ||
        !exc.elem (akey p (place p (rowHit c.E) (alnC p (rhoW c) (oth p 0) da)
          (alnC p (rhoW c) (oth p 1) db)) (place p false ta tb) s0)) ||
      (allFin6 fun s0 => !compatB (perms6 s0) E || recs.any fun g =>
        servesX g (place p (sWX c) (sMM (tmode ta) da) (sMM (tmode tb) db)) 3 s0 1 1)))

/-! ### T3 -/

/-- **T3, aligned frame.** -/
def t3Aln (recs : List XRec) (exc : List ℕ) (q : Fin 3) (dq : Fin 3 → Bool) : Bool :=
  codes3.all fun d1 => codes3.all fun d2 => (tags dq).all fun tq => allFin6 fun s0 =>
    exc.elem (akey q (place q dq d1 d2) (place q tq false false) s0) ||
    !neededB (place q dq d1 d2) s0 ||
    recs.any fun g => servesX g (place q (sMM (tmode tq) dq) (sLD d1) (sLD d2)) 3 s0 1 2

/-- **T3, W frame of the side `j1`.** -/
def t3Adp (recs : List XRec) (exc : List ℕ) (q j1 : Fin 3) (dq d2 : Fin 3 → Bool) : Bool :=
  wCodes.all fun c => (tags dq).all fun tq => pinjs.all fun E =>
    !consG (place3 q j1 (diagP dq) c.E (diagP d2) 0) (place3 q j1 (diagP dq) c.E (diagP d2) 1)
      (place3 q j1 (diagP dq) c.E (diagP d2) 2) E ||
    ((allFin6 fun s0 => !compatB (perms6 s0) (rePat E (rhoW c)) ||
        !exc.elem (akey q (place3 q j1 (alnC j1 (rhoW c) q dq) (rowHit c.E)
          (alnC j1 (rhoW c) (thd q j1) d2)) (place3 q j1 tq false false) s0)) ||
     ((allFin6 fun s0 => !compatB (perms6 s0) E || recs.any fun g =>
        servesX g (place3 q j1 (sMM (tmode tq) dq) (sWX c) (sLD d2)) 3 s0 81 200) &&
      (allFin6 fun s0 => !compatB (perms6 s0) E || recs.any fun g =>
        servesX g (place3 q j1 (sMM (tmode tq) dq) (sWB c) (sLD d2)) 3 s0 243 200)))

end Outerplanar.Full
