/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.Sq0Defs
import Outerplanar.GainBare

/-!
# Even long faces with D1 sides: the finite check F9 (milestone M9, the checker)

Component C8.2(b) of the automaton proof: an even face of length `n + 1 ≥ 6` (`n` odd) whose sides
are all D1. In the aligned frames of `psum_aligned` (`Outerplanar/GainBare.lean`) the face
dominates `amat δs`, the product of the aligned matrices `K + D_δ` (`δ` true at a **changed** index;
the opposite of the kept-index codes of `Sq0Defs`). If an aligned proper diagonal cell `(x, x)` is
deficient, the structure lemma of the long-face blueprint (L9.6, round R14) leaves only four
nonzero masks, so that `amat δs = P (t J − I) Q = A t − B` with `P = (K + D₀)(K + D₁)`,
`Q = (K + D_{n-2})(K + D_{n-1})`, `A = P J Q` (`capA`), `B = P Q` (`capB`), `t = d_{n-4} ≥ 1`, and the
target `d_n = 16 t − 5`. The check `slice82` decides D1, DX or S(3) for every real `t ≥ 1` by linear
per-cell tests (`lin12`), over every root pattern compatible with the keep clause (a data-free
superset of the realizable configurations).

The automaton proof is agy's (2026-11-28 interactive session); the structure lemma and the linear
tests are new in the R14 blueprint (refereed in R15). Formalized by Claude.
-/

namespace Outerplanar.Full

/-- The aligned matrix of two steps. -/
def amat2 (d e : Fin 3 → Bool) : Fin 3 → Fin 3 → ℕ := amat [d, e]

/-- `P J Q`. -/
def capA (P Q : Fin 3 → Fin 3 → ℕ) (i l : Fin 3) : ℕ :=
  (P i 0 + P i 1 + P i 2) * (Q 0 l + Q 1 l + Q 2 l)

/-- `P Q`. -/
def capB (P Q : Fin 3 → Fin 3 → ℕ) (i l : Fin 3) : ℕ :=
  P i 0 * Q 0 l + P i 1 * Q 1 l + P i 2 * Q 2 l

/-- The linear test `A t − B ≥ (μ / 12)(16 t − 5)` for all `t ≥ 1`. -/
def lin12 (A B μ : ℕ) : Bool := Nat.ble (16 * μ) (12 * A) && Nat.ble (11 * μ + 12 * B) (12 * A)

/-- `176 μ` for the S(3) test. -/
def mu176 (A B : ℕ) : ℕ := min (11 * A) (16 * (A - B))

/-- The S(3) test at the six matchings, constant `3 · 176⁶`. -/
def vS3m (E : BMat) (C : Fin 3 → Fin 3 → ℕ) : Bool :=
  (!compatB (perms6 0) E || Nat.ble (3 * 176 ^ 6) (prod6 C (perms6 0))) &&
  (!compatB (perms6 1) E || Nat.ble (3 * 176 ^ 6) (prod6 C (perms6 1))) &&
  (!compatB (perms6 2) E || Nat.ble (3 * 176 ^ 6) (prod6 C (perms6 2))) &&
  (!compatB (perms6 3) E || Nat.ble (3 * 176 ^ 6) (prod6 C (perms6 3))) &&
  (!compatB (perms6 4) E || Nat.ble (3 * 176 ^ 6) (prod6 C (perms6 4))) &&
  (!compatB (perms6 5) E || Nat.ble (3 * 176 ^ 6) (prod6 C (perms6 5)))

/-- **The verdict**: D1, DX or S(3) for the entries `A t − B`. -/
def verdict82 (E : BMat) (A B : Fin 3 → Fin 3 → ℕ) : Bool :=
  all9 (fun a b => E a b || lin12 (A a b) (B a b) 12) ||
  (nTrue (rowHit E) == 2 && all9 (fun a b => E a b || lin12 (A a b) (B a b) (dx12 E a b))) ||
  (all9 (fun a b => Nat.ble (B a b) (A a b)) && vS3m E (fun a b => mu176 (A a b) (B a b)))

/-- The pattern is a partial injection. -/
def pinj82 (E : BMat) : Bool := all9 fun a b => !(E a b && E a (b + 1)) && !(E a b && E (a + 1) b)

/-- The mask is true at most at `x`. -/
def onlyX (x : Fin 3) (d : Fin 3 → Bool) : Bool :=
  (decide (0 = x) || !d 0) && (decide (1 = x) || !d 1) && (decide (2 = x) || !d 2)

/-- The root patterns the keep clause allows: a partial injection, `(x, x)` proper, every never
changed index kept. -/
def keepB (x : Fin 3) (d0 d1 d2 d3 : Fin 3 → Bool) (E : BMat) : Bool :=
  pinj82 E && !E x x && (d0 0 || d1 0 || d2 0 || d3 0 || E 0 0) &&
    (d0 1 || d1 1 || d2 1 || d3 1 || E 1 1) && (d0 2 || d1 2 || d2 2 || d3 2 || E 2 2)

/-- **One slice of F9**: the deficient index `x` and the outer masks `d0`, `d3` are fixed. -/
def slice82 (x : Fin 3) (d0 d3 : Fin 3 → Bool) : Bool :=
  d0 x || d3 x || codes3.all fun d1 => codes3.all fun d2 =>
    !(onlyX x d1 && onlyX x d2 && (d1 x || d2 x)) ||
    allBMat fun E => !keepB x d0 d1 d2 d3 E ||
      verdict82 E (capA (amat2 d0 d1) (amat2 d2 d3)) (capB (amat2 d0 d1) (amat2 d2 d3))

end Outerplanar.Full
