/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.WheelUncond
import Outerplanar.Wecc.ChainR1K5
import Outerplanar.Wecc.ChainR1K67
import Outerplanar.Wecc.ChainR1K89
import Outerplanar.Wecc.ChainP1Dual

/-!
# Theorem W★ for `k ≥ 5`, given the one-vertex chain inequality

Proposition R1 is now proved for every `k ≥ 5` (`r1Hyp_of_five`: the boxes of
`ChainR1K5.lean` … `ChainR1K1011.lean` and `r1Hyp_big`). So the only certificate statement of W★
left for `5 ≤ k ≤ 8` is `CH1Hyp k (ρ² (1 + ε₀))` (Theorem CH₁ of the paper, there by the
computer-certified Proposition P1c); it is an explicit hypothesis of the theorems below, and it is
proved for `k ≥ 9` (`ch1Hyp_of_nine`, `WheelUncond.lean`). By Lemma θ (`ch1Hyp_of_chainSI`,
`ChainP1.lean`) it follows from the chain-type strip inequality at the single ratio
`ρ² (1 + ε₀)`, `ChainSI k 0 (ρ² (1 + ε₀))` — the statement of Proposition P1c; the `_of_p1c`
theorems take that as their hypothesis. (Lemma D, the dual bound used by P1c, is
`core_of_dual`, `ChainP1Dual.lean`.)

## Provenance

Theorem W★ of `ai_research_notes/k24free/FABLE_CHAINS.md`, §5, with Proposition R1 (§3.3) and
Theorem CH₁ (§2.4), refereed CORRECT in `ai_research_notes/k24free/REFEREE_CHAINS.md`.

Formalized by Claude.
-/

namespace Outerplanar.Wecc

/-- **Proposition R1 for every `k ≥ 5`.** -/
theorem r1Hyp_of_five {k : ℕ} (hk : 5 ≤ k) :
    ∀ s ∈ DK k, ∀ t ∈ Set.Icc (tLo k) (rho k), R1Hyp k s t := by
  rcases Nat.lt_or_ge k 12 with h | h
  · interval_cases k
    · exact r1Hyp_5
    · exact r1Hyp_6
    · exact r1Hyp_7
    · exact r1Hyp_8
    · exact r1Hyp_9
    · exact r1Hyp_10
    · exact r1Hyp_11
  · exact r1Hyp_big h

/-- The certificate statements of W★ from the one-vertex chain inequality, `k ≥ 5`. -/
theorem wStarCert_of_ch1 {k : ℕ} (hk : 5 ≤ k) (hch : CH1Hyp k (rho k ^ 2 * (1 + eps0 k))) :
    WStarCert k :=
  ⟨r1Hyp_of_five hk, hch⟩

/-- **Theorem W★, `k ≥ 5`, given `CH1Hyp`.** -/
theorem wecc_wheelStrips_of_ch1 {k q : ℕ} (hk : 5 ≤ k)
    (hch : CH1Hyp k (rho k ^ 2 * (1 + eps0 k))) (hq : 3 ≤ q) (m : Fin q → ℕ) :
    WECC (wheelStrips q m) k :=
  wecc_wheelStrips (by omega) hq m (wStarCert_of_ch1 hk hch)

/-- **Theorem W★ with a replaced spoke, `k ≥ 5`, given `CH1Hyp`.** -/
theorem wecc_wheelSpoke_of_ch1 {k p : ℕ} (hk : 5 ≤ k)
    (hch : CH1Hyp k (rho k ^ 2 * (1 + eps0 k))) (hp : 1 ≤ p)
    (m : Option (Fin (p + 2)) → ℕ) : WECC (wheelSpoke p m) k :=
  wecc_wheelSpoke (by omega) hp m (wStarCert_of_ch1 hk hch)

/-- The certificate statements of W★ from the chain-type strip inequality at `ρ² (1 + ε₀)`. -/
theorem wStarCert_of_p1c {k : ℕ} (hk : 5 ≤ k) (hp : ChainSI k 0 (rho k ^ 2 * (1 + eps0 k))) :
    WStarCert k :=
  wStarCert_of_ch1 hk (ch1Hyp_of_chainSI (by omega) hp)

/-- **Theorem W★, `k ≥ 5`, given (P1c).** -/
theorem wecc_wheelStrips_of_p1c {k q : ℕ} (hk : 5 ≤ k)
    (hp : ChainSI k 0 (rho k ^ 2 * (1 + eps0 k))) (hq : 3 ≤ q) (m : Fin q → ℕ) :
    WECC (wheelStrips q m) k :=
  wecc_wheelStrips (by omega) hq m (wStarCert_of_p1c hk hp)

/-- **Theorem W★ with a replaced spoke, `k ≥ 5`, given (P1c).** -/
theorem wecc_wheelSpoke_of_p1c {k p : ℕ} (hk : 5 ≤ k)
    (hp : ChainSI k 0 (rho k ^ 2 * (1 + eps0 k))) (hp1 : 1 ≤ p)
    (m : Option (Fin (p + 2)) → ℕ) : WECC (wheelSpoke p m) k :=
  wecc_wheelSpoke (by omega) hp1 m (wStarCert_of_p1c hk hp)

end Outerplanar.Wecc

namespace Outerplanar

open Finset Wecc

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Theorem W★ with decorations, `k ≥ 5`, given `CH1Hyp`.** -/
theorem wecc_wheelStrips_core_of_ch1 {k q : ℕ} (hk : 5 ≤ k)
    (hch : CH1Hyp k (rho k ^ 2 * (1 + eps0 k))) (hq : 3 ≤ q) (m : Fin q → ℕ)
    (φ : SubV (Option (Fin q)) (Fin q) m → V)
    (hφ : Function.Injective φ) (hadj : ∀ a b, G.Adj (φ a) (φ b) ↔ (wheelStrips q m).Adj a b)
    (hext : EarBlockExt G 1 k (univ.image φ) univ) : WECC G k :=
  wecc_wheelStrips_core G (by omega) hq m (wStarCert_of_ch1 hk hch) φ hφ hadj hext

/-- **Theorem W★ with a replaced spoke and decorations, `k ≥ 5`, given `CH1Hyp`.** -/
theorem wecc_wheelSpoke_core_of_ch1 {k p : ℕ} (hk : 5 ≤ k)
    (hch : CH1Hyp k (rho k ^ 2 * (1 + eps0 k))) (hp : 1 ≤ p)
    (m : Option (Fin (p + 2)) → ℕ)
    (φ : SubV (Option (Fin (p + 2))) (Option (Fin (p + 2))) m → V)
    (hφ : Function.Injective φ) (hadj : ∀ a b, G.Adj (φ a) (φ b) ↔ (wheelSpoke p m).Adj a b)
    (hext : EarBlockExt G 1 k (univ.image φ) univ) : WECC G k :=
  wecc_wheelSpoke_core G (by omega) hp m (wStarCert_of_ch1 hk hch) φ hφ hadj hext

end Outerplanar
