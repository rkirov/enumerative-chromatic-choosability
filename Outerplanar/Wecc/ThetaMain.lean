/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Theta
import Outerplanar.Wecc.PairRowSmall

/-!
# Every theta graph is weighted `k`-ECC for `k ≥ 4`

* `wecc_theta` — `θ(m₀ + 1, m₁ + 1, m₂ + 1)` (three internally disjoint paths between two
  non-adjacent hubs, each with at least one interior vertex) is weighted `k`-ECC for every
  `k ≥ 4`; unconditional.
* `wecc_thetaN` — `n` such paths, when every product of `n - 1` of the path ratios
  `pD k (m j) / pA k (m j)` lies in `I_k = [sLo k, ρ²]`. Each ratio lies in `[tLo k, ρ]`, so for
  `n = 3` this always holds (`sOther_mem_three`); for `n ≥ 4` it can fail (for example three
  one-vertex paths give `ρ³ > ρ²`).

## Provenance

`ai_research_notes/k24free/FABLE_SI_PATHS.md`, §6 (Corollary: theta graphs), refereed in
`ai_research_notes/k24free/REFEREE_SI_PATHS.md`; milestone L.2 of
`ai_research_notes/K24_FIX_PLAN_2026-12-14.md`.

Formalized by Claude.
-/

namespace Outerplanar.Wecc

/-- **Theta graphs are weighted `k`-ECC for every `k ≥ 4`.** -/
theorem wecc_theta {k : ℕ} (hk : 4 ≤ k) (m : Fin 3 → ℕ) : WECC (thG m) k :=
  wecc_theta_of_PR hk (prHyp_all hk) m

/-- `n` internally disjoint hub-to-hub paths: weighted `k`-ECC (`k ≥ 4`) as soon as every product
of `n - 1` path ratios lies in `[sLo k, ρ²]`. -/
theorem wecc_thetaN {n k : ℕ} (hk : 4 ≤ k) (m : Fin n → ℕ)
    (hs : ∀ i, sOther k m i ∈ Set.Icc (sLo k) (rho k ^ 2)) : WECC (thG m) k :=
  wecc_thG hk (prHyp_all hk) m hs

end Outerplanar.Wecc
