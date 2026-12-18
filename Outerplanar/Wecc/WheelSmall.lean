/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.WheelUncond
import Outerplanar.Wecc.WheelFive
import Outerplanar.Wecc.P1Cert.K5
import Outerplanar.Wecc.P1Cert.K6
import Outerplanar.Wecc.P1Cert.K7
import Outerplanar.Wecc.P1Cert.K8

/-!
# Theorem W★ without hypotheses for `k ≥ 5`

`WStarCert k` holds for every `k ≥ 5`: for `k ≥ 9` by `wStarCert_of_nine` (`WheelUncond.lean`),
for `k = 5, …, 8` by Proposition P1c (`chainSI_5`, …, `chainSI_8`, the kernel-checked dual
certificates of `P1Cert/`) and `wStarCert_of_p1c` (`WheelFive.lean`). Hence:

* `wecc_wheelStrips_of_five` — a wheel with `q ≥ 3` rim vertices and every rim edge replaced by
  a path (any lengths) is weighted `k`-ECC for `k ≥ 5`;
* `wecc_wheelSpoke_of_five` — the same with one spoke replaced as well;
* `wecc_wheelStrips_core_of_five`, `wecc_wheelSpoke_core_of_five` — with decorations.

## Provenance

Theorem W★ of `ai_research_notes/k24free/FABLE_CHAINS.md`, §5, with Proposition R1 (§3.3) and
Theorem CH₁ (§2.4; for `k ≤ 8` Proposition P1c with Lemma D, §2.2), refereed CORRECT in
`ai_research_notes/k24free/REFEREE_CHAINS.md` and `REFEREE_WHEELS.md`.

Formalized by Claude.
-/

namespace Outerplanar.Wecc

/-- **The certificate statements of W★ hold for every `k ≥ 5`.** -/
theorem wStarCert_of_five {k : ℕ} (hk : 5 ≤ k) : WStarCert k := by
  rcases Nat.lt_or_ge k 9 with h | h
  · interval_cases k
    · exact wStarCert_of_p1c le_rfl chainSI_5
    · exact wStarCert_of_p1c (by norm_num) chainSI_6
    · exact wStarCert_of_p1c (by norm_num) chainSI_7
    · exact wStarCert_of_p1c (by norm_num) chainSI_8
  · exact wStarCert_of_nine h

/-- **Theorem W★, `k ≥ 5`**: the wheel with `q ≥ 3` rim vertices and every rim edge replaced
by a path is weighted `k`-ECC. -/
theorem wecc_wheelStrips_of_five {k q : ℕ} (hk : 5 ≤ k) (hq : 3 ≤ q) (m : Fin q → ℕ) :
    WECC (wheelStrips q m) k :=
  wecc_wheelStrips (by omega) hq m (wStarCert_of_five hk)

/-- **Theorem W★ with a replaced spoke, `k ≥ 5`.** -/
theorem wecc_wheelSpoke_of_five {k p : ℕ} (hk : 5 ≤ k) (hp : 1 ≤ p)
    (m : Option (Fin (p + 2)) → ℕ) : WECC (wheelSpoke p m) k :=
  wecc_wheelSpoke (by omega) hp m (wStarCert_of_five hk)

end Outerplanar.Wecc

namespace Outerplanar

open Finset Wecc

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Theorem W★ with decorations, `k ≥ 5`.** -/
theorem wecc_wheelStrips_core_of_five {k q : ℕ} (hk : 5 ≤ k) (hq : 3 ≤ q) (m : Fin q → ℕ)
    (φ : SubV (Option (Fin q)) (Fin q) m → V)
    (hφ : Function.Injective φ) (hadj : ∀ a b, G.Adj (φ a) (φ b) ↔ (wheelStrips q m).Adj a b)
    (hext : EarBlockExt G 1 k (univ.image φ) univ) : WECC G k :=
  wecc_wheelStrips_core G (by omega) hq m (wStarCert_of_five hk) φ hφ hadj hext

/-- **Theorem W★ with a replaced spoke and decorations, `k ≥ 5`.** -/
theorem wecc_wheelSpoke_core_of_five {k p : ℕ} (hk : 5 ≤ k) (hp : 1 ≤ p)
    (m : Option (Fin (p + 2)) → ℕ)
    (φ : SubV (Option (Fin (p + 2))) (Option (Fin (p + 2))) m → V)
    (hφ : Function.Injective φ) (hadj : ∀ a b, G.Adj (φ a) (φ b) ↔ (wheelSpoke p m).Adj a b)
    (hext : EarBlockExt G 1 k (univ.image φ) univ) : WECC G k :=
  wecc_wheelSpoke_core G (by omega) hp m (wStarCert_of_five hk) φ hφ hadj hext

end Outerplanar
