/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.WheelRatio
import Outerplanar.Wecc.WheelPhi
import Outerplanar.Wecc.StartBlock

/-!
# Theorem W★: wheels with every rim edge replaced by a strip

For `k ≥ 4` (the certificates are for `k ≥ 5`) and `q ≥ 3`, the wheel with hub `h` and rim
`r₀, …, r_{q-1}` in which every rim edge is replaced by a path (`wheelStrips q m`, `m j + 1`
interior vertices on rim edge `j`) is weighted `k`-ECC, given the two certificate statements
bundled in `WStarCert k`:

* `R1Hyp k s t` on `𝔻_k × [t₂, ρ]` (Proposition R1, the hand argument for `k ≥ 12`);
* `CH1Hyp k (ρ² (1 + ε₀))` (Theorem CH₁ on the one-vertex strip, Proposition P1c).

Lemma Φ (`lemmaPhi`) and Lemma R (`wheelRatio`) are proved; Theorem B^ch (`transport_subdivG`)
and Theorem CH (`ch`) are proved from the two certificate statements.

* `wecc_wheelStrips` — Theorem W★ (no spoke replaced) for `wheelStrips q m`;
* `wecc_wheelStrips_core` — the same for any graph obtained from an induced copy of
  `wheelStrips q m` by pendant vertices, ears on edges (this covers arbitrary `xy`-outerplanar
  strips in place of the paths), hanging cliques and hanging weighted `k`-ECC blocks.

## Provenance

`ai_research_notes/k24free/FABLE_CHAINS.md`, §5 (Theorem W★), refereed CORRECT in
`ai_research_notes/k24free/REFEREE_CHAINS.md` (2026-12 AI research collaboration on this
repository).

Formalized by Claude.
-/

namespace Outerplanar.Wecc

open Finset

/-- **The certificate statements of Theorem W★**: Proposition R1 on `𝔻_k × [t₂, ρ]` and
Theorem CH₁ up to `ρ² (1 + ε₀)`. -/
def WStarCert (k : ℕ) : Prop :=
  (∀ s ∈ DK k, ∀ t ∈ Set.Icc (tLo k) (rho k), R1Hyp k s t) ∧
    CH1Hyp k (rho k ^ 2 * (1 + eps0 k))

/-- **Theorem W★** (no spoke replaced): the wheel with `q ≥ 3` rim vertices and every rim edge
replaced by a path is weighted `k`-ECC, given the certificate statements. -/
theorem wecc_wheelStrips {k q : ℕ} (hk : 4 ≤ k) (hq : 3 ≤ q) (m : Fin q → ℕ)
    (hcert : WStarCert k) : WECC (wheelStrips q m) k :=
  wecc_wheelStrips_of hk m hcert.1 hcert.2 (lemmaPhi k q) (wheelRatio hk hq m)

end Outerplanar.Wecc

namespace Outerplanar

open Finset Wecc

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Theorem W★ with decorations**: a graph obtained from an induced copy of `wheelStrips q m`
(`q ≥ 3`) by pendant vertices, ears on edges, hanging cliques and hanging weighted `k`-ECC blocks
is weighted `k`-ECC (`k ≥ 4`), given the certificate statements. -/
theorem wecc_wheelStrips_core {k q : ℕ} (hk : 4 ≤ k) (hq : 3 ≤ q) (m : Fin q → ℕ)
    (hcert : WStarCert k) (φ : SubV (Option (Fin q)) (Fin q) m → V)
    (hφ : Function.Injective φ) (hadj : ∀ a b, G.Adj (φ a) (φ b) ↔ (wheelStrips q m).Adj a b)
    (hext : EarBlockExt G 1 k (univ.image φ) univ) : WECC G k :=
  wecc_of_core G (wheelStrips q m) hk (wecc_wheelStrips hk hq m hcert) φ hφ hadj (.inl none)
    hext

end Outerplanar
