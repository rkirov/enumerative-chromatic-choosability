/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Hanging
import Outerplanar.Wecc.K2n

/-!
# Hanging copies of `K₂,ₙ`: the two-root step of the `K₂,₄`-minor-free programme

`EarBlockBuilt G 1 k univ` builds `G` from pendant vertices, ears on edges, hanging cliques, and
hanging blocks that are weighted `k`-ECC (`Outerplanar/Wecc/Hanging.lean`). Copies of `K₂,ₙ`
qualify when `((k - 1) / (k - 2))ⁿ ≤ 81 / 16` and `k ≥ 4` (`Outerplanar/Wecc/K2n.lean`); in particular
copies of `K₂,₃` and `K₂,₄` for every `k ≥ 4`, in any labelling (any vertex may be the root).

Since an ear on an edge of a block, repeated, glues an outerplanar piece onto that edge, this
covers Theorem 5 of the note: three `xy`-outerplanar strips glued at non-adjacent `x`, `y`, in
each of which `x` and `y` have a common neighbour (`K₂,₃` with outerplanar pieces 2-summed on its
six edges), together with anything hanging at cut vertices.

* `wecc_of_iso_K2n`, `wecc_of_iso_K23` — the block hypotheses for copies of `K₂,ₙ`, `K₂,₃`;
* `ecc_of_earBlockBuilt_of_four_le` (in `Hanging.lean`) — the conclusion `G.ECCAt k`.

## Provenance

`ai_research_notes/k24free/FABLE_TWO_ROOT_IDEAS.md`, Theorem 5, refereed in
`ai_research_notes/k24free/REFEREE_TWO_ROOT.md` (2026-11 AI research collaboration on this
repository).

Formalized by Claude.
-/

namespace Outerplanar

open Wecc

variable {r : ℕ} (H : SimpleGraph (Fin (r + 1))) [DecidableRel H.Adj]

/-- A copy of `K₂,ₙ` is a weighted `k`-ECC block when `((k - 1) / (k - 2))ⁿ ≤ 5`, `k ≥ 4`. -/
theorem wecc_of_iso_K2n {n k : ℕ} (e : H ≃g K2n n) (hk : 4 ≤ k)
    (hR : (((k : ℝ) - 1) / ((k : ℝ) - 2)) ^ n ≤ 5) : WECC H k :=
  (wecc_K2n (Or.inr ⟨hk, hR⟩)).iso e.symm

/-- **A copy of `K₂,₃` is a weighted `k`-ECC block for every `k ≥ 4`.** -/
theorem wecc_of_iso_K23 {k : ℕ} (e : H ≃g K2n 3) (hk : 4 ≤ k) : WECC H k :=
  (wecc_K23 hk).iso e.symm

/-- A copy of K₂,₄ can hang at any vertex for k ≥ 4. -/
theorem wecc_of_iso_K24 {k : ℕ} (e : H ≃g K2n 4) (hk : 4 ≤ k) : WECC H k :=
  (wecc_K24 hk).iso e.symm

end Outerplanar
