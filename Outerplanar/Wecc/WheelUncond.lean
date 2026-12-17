/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.WheelMain
import Outerplanar.Wecc.WheelSpokeMain
import Outerplanar.Wecc.ChainR1Big
import Outerplanar.Wecc.ChainR1K1011
import Outerplanar.Wecc.ChainOnePlus
import Outerplanar.Wecc.ChainR1K89

/-!
# Theorem W★ without hypotheses for `k ≥ 9`

`WStarCert k` holds for every `k ≥ 9`: its row part is `r1Hyp_big` (`ChainR1Big.lean`, `k ≥ 12`)
and `r1Hyp_9`, `r1Hyp_10`, `r1Hyp_11` (`ChainR1K89.lean`, `ChainR1K1011.lean`), its one-vertex
part is `ch1Hyp_of_ten` (`ChainOneCore.lean`, Lemma CH1) and `ch1Hyp_nine` (`ChainOnePlus.lean`,
Lemma CH1⁺). Hence:

* `wecc_wheelStrips_of_nine` — a wheel with `q ≥ 3` rim vertices and every rim edge replaced by
  a path (any lengths) is weighted `k`-ECC for `k ≥ 9`;
* `wecc_wheelSpoke_of_nine` — the same with one spoke replaced as well;
* `wecc_wheelStrips_core_of_nine`, `wecc_wheelSpoke_core_of_nine` — with decorations.

## Provenance

Theorem W★ of `ai_research_notes/k24free/FABLE_CHAINS.md`, §5, with Proposition R1 (§3.3) and
Theorem CH₁ (§2.4, cases `k ≥ 9`: Lemmas CH1, CH1⁺ of `FABLE_WHEELS.md` §2.1), refereed
CORRECT in `ai_research_notes/k24free/REFEREE_CHAINS.md` and `REFEREE_WHEELS.md`.

Formalized by Claude.
-/

namespace Outerplanar.Wecc

/-- **Theorem CH₁ for every `k ≥ 9`.** -/
theorem ch1Hyp_of_nine {k : ℕ} (hk : 9 ≤ k) : CH1Hyp k (rho k ^ 2 * (1 + eps0 k)) := by
  rcases Nat.lt_or_ge k 10 with h | h
  · obtain rfl : k = 9 := by omega
    exact ch1Hyp_nine
  · exact ch1Hyp_of_ten h

/-- **The certificate statements of W★ hold for every `k ≥ 9`.** -/
theorem wStarCert_of_nine {k : ℕ} (hk : 9 ≤ k) : WStarCert k := by
  refine ⟨?_, ch1Hyp_of_nine hk⟩
  rcases Nat.lt_or_ge k 12 with h | h
  · interval_cases k
    · exact r1Hyp_9
    · exact r1Hyp_10
    · exact r1Hyp_11
  · exact r1Hyp_big h

/-- **Theorem W★, `k ≥ 9`**: the wheel with `q ≥ 3` rim vertices and every rim edge replaced
by a path is weighted `k`-ECC. -/
theorem wecc_wheelStrips_of_nine {k q : ℕ} (hk : 9 ≤ k) (hq : 3 ≤ q) (m : Fin q → ℕ) :
    WECC (wheelStrips q m) k :=
  wecc_wheelStrips (by omega) hq m (wStarCert_of_nine hk)

/-- **Theorem W★ with a replaced spoke, `k ≥ 9`.** -/
theorem wecc_wheelSpoke_of_nine {k p : ℕ} (hk : 9 ≤ k) (hp : 1 ≤ p)
    (m : Option (Fin (p + 2)) → ℕ) : WECC (wheelSpoke p m) k :=
  wecc_wheelSpoke (by omega) hp m (wStarCert_of_nine hk)

end Outerplanar.Wecc

namespace Outerplanar

open Finset Wecc

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Theorem W★ with decorations, `k ≥ 9`.** -/
theorem wecc_wheelStrips_core_of_nine {k q : ℕ} (hk : 9 ≤ k) (hq : 3 ≤ q) (m : Fin q → ℕ)
    (φ : SubV (Option (Fin q)) (Fin q) m → V)
    (hφ : Function.Injective φ) (hadj : ∀ a b, G.Adj (φ a) (φ b) ↔ (wheelStrips q m).Adj a b)
    (hext : EarBlockExt G 1 k (univ.image φ) univ) : WECC G k :=
  wecc_wheelStrips_core G (by omega) hq m (wStarCert_of_nine hk) φ hφ hadj hext

/-- **Theorem W★ with a replaced spoke and decorations, `k ≥ 9`.** -/
theorem wecc_wheelSpoke_core_of_nine {k p : ℕ} (hk : 9 ≤ k) (hp : 1 ≤ p)
    (m : Option (Fin (p + 2)) → ℕ)
    (φ : SubV (Option (Fin (p + 2))) (Option (Fin (p + 2))) m → V)
    (hφ : Function.Injective φ) (hadj : ∀ a b, G.Adj (φ a) (φ b) ↔ (wheelSpoke p m).Adj a b)
    (hext : EarBlockExt G 1 k (univ.image φ) univ) : WECC G k :=
  wecc_wheelSpoke_core G (by omega) hp m (wStarCert_of_nine hk) φ hφ hadj hext

end Outerplanar
