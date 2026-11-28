/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.LongPath
import Outerplanar.Full.WeakDefs

/-!
# Long faces with one S(3) side: the base certificates, the checker (milestone M10b, L10.11)

The base of the shape induction of the long-face blueprint
(`ai_research_notes/OUTERPLANAR_LONG_FACES_LEAN_BLUEPRINT_2026-11-28.md`, L10.11, round R14;
refereed correct in round R15): a shape is `(side, p, q, b, z, σ)` with `p + q + b = 3` and
`σ z ≠ z`. Its 6 × 6 matrix, rows and columns indexed by `offPair`, is

  `C[(i, j), (x, y)] = PA i x · PB y (σ j)`,

with `PA = K^p (K + ⅔ E_zz) K^q`, `PB = K^b` (`side = true`, the boost on the arc before the loaded
side) or `PA = K^b`, `PB = K^p (K + ⅔ E_zz) K^q` (`side = false`). The certificate is an integer
matrix `f` with all line sums `r` and the AM–GM inequality

  `(∏ f^f) · 33^{6r} ≤ r^{6r} · ∏ (3C)^f`,

which gives `cap(C) ≥ 11⁶` (`capCheck_sound`, `Outerplanar/Full/LongOneSCap.lean`).

* `b3N`, `arc3N`, `t3` — the matrix `3C` in natural numbers (`kN` of `LongPath.lean`);
* `fE` — the entries of a certificate, stored as a list of 36 numbers (row-major);
* `capCheck` — the check of one certificate (explicit Booleans, for the kernel);
* `capTab` — the slice check of one `(side, p, q)`: a list of 18 certificates indexed by
  `6 z + s` (`σ = perms6 s`), the entries with `σ z = z` unused.

The data (240 certificates, `r ∈ {6, 12, 24}`) are R14's `m10_base.json`, re-emitted by
`ai_research_notes/full3ecc_lean_gen/m10/gen_m10.py`. The automaton proof is agy's (2026-11-28
interactive session); the base certificates are new in the R14 blueprint. Formalized by Claude.
-/

namespace Outerplanar.Full

/-- `3 · (K + ⅔ E_zz)` in natural numbers. -/
def b3N (z x y : Fin 3) : ℕ := if x = y then (if x = z then 2 else 0) else 3

/-- A sum over `Fin 3`. -/
def sum3N (g : Fin 3 → ℕ) : ℕ := g 0 + g 1 + g 2

/-- `3 · K^p (K + ⅔ E_zz) K^q` in natural numbers. -/
def arc3N (p q : ℕ) (z a b : Fin 3) : ℕ :=
  sum3N fun x => sum3N fun y => kN p a x * b3N z x y * kN q y b

/-- The matrix `3C` of a shape. -/
def t3 (side : Bool) (p q b : ℕ) (z : Fin 3) (σ : Fin 3 → Fin 3) (P Q : Fin 6) : ℕ :=
  match side with
  | true => arc3N p q z (offPair P).1 (offPair Q).1 * kN b (offPair Q).2 (σ (offPair P).2)
  | false => kN b (offPair P).1 (offPair Q).1 * arc3N p q z (offPair Q).2 (σ (offPair P).2)

/-- The `n`-th entry of a list, `0` past its end. -/
def nth0 : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, n + 1 => nth0 l n

/-- The entries of a certificate (row-major). -/
def fE (f : List ℕ) (P Q : Fin 6) : ℕ := nth0 f (6 * P.val + Q.val)

/-- A sum over `Fin 6`. -/
def sum6N (g : Fin 6 → ℕ) : ℕ := g 0 + g 1 + g 2 + g 3 + g 4 + g 5

/-- A product over `Fin 6`. -/
def prod6N (g : Fin 6 → ℕ) : ℕ := g 0 * g 1 * g 2 * g 3 * g 4 * g 5

/-- All six. -/
def all6B (g : Fin 6 → Bool) : Bool := g 0 && g 1 && g 2 && g 3 && g 4 && g 5

/-- All three. -/
def all3B (g : Fin 3 → Bool) : Bool := g 0 && g 1 && g 2

/-- **The check of one certificate**: line sums `r > 0`, and the AM–GM inequality for
`cap(C) ≥ 11⁶`. -/
def capCheck (side : Bool) (p q b : ℕ) (z : Fin 3) (s : Fin 6) (r : ℕ) (f : List ℕ) : Bool :=
  Nat.ble 1 r && all6B (fun P => sum6N (fun Q => fE f P Q) == r) &&
    all6B (fun Q => sum6N (fun P => fE f P Q) == r) &&
    Nat.ble (prod6N (fun P => prod6N fun Q => fE f P Q ^ fE f P Q) * 33 ^ (6 * r))
      (r ^ (6 * r) * prod6N (fun P => prod6N fun Q => t3 side p q b z (perms6 s) P Q ^ fE f P Q))

/-- The certificate of index `n` in a slice (an empty one past its end). -/
def cget : List (ℕ × List ℕ) → ℕ → ℕ × List ℕ
  | [], _ => (0, [])
  | a :: _, 0 => a
  | _ :: l, n + 1 => cget l n

/-- **The slice check** of `(side, p, q)`: for every `z` and every matching `perms6 s` moving
`z`, the certificate at `6 z + s` passes. -/
def capTab (side : Bool) (p q b : ℕ) (D : List (ℕ × List ℕ)) : Bool :=
  all3B fun z => all6B fun s => decide (perms6 s z = z) ||
    capCheck side p q b z s (cget D (6 * z.val + s.val)).1 (cget D (6 * z.val + s.val)).2

end Outerplanar.Full
