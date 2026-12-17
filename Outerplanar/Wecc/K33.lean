/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.K33Big
import Outerplanar.Wecc.K33Certs

/-!
# `K₃,₃` is weighted `k`-ECC for every `k ≥ 4`

Theorem A of the paper note: for every `k ≥ 4`, every `k`-list assignment of `K₃,₃` and all
positive weights, the weighted number of colourings is at least `P(K₃,₃, k)` times the product of
the geometric means of the weights.

* `Outerplanar/Wecc/K33Crit.lean` — the three-root criterion: one AM–GM over the colour triples
  of one side reduces the claim to the one-vertex inequality `OV`;
* `Outerplanar/Wecc/K33Label.lean` — a labelling of the three root lists for which every fourth
  list sees a unit structure, so that `OVL k l` for lists `l` of units suffices;
* `Outerplanar/Wecc/K33Coef.lean`, `K33Dom.lean`, `K33Big.lean` — `OVL k l` for `k ≥ 6`, by
  expanding the logarithm and comparing coefficients with the constant lists;
* `Outerplanar/Wecc/K33Small.lean`, `K33Certs.lean` — `OVL k l` for `k = 4, 5`, by integer
  certificates checked in the kernel.

Main statements: `wecc_K33`, its unweighted form `ecc_K33`, and `wecc_of_iso_K33` for copies of
`K₃,₃` as hanging blocks (`Outerplanar/Wecc/Hanging.lean`).

## Provenance

`ai_research_notes/k24free/FABLE_R19B_K33.md`, Theorem A (§2–§3), refereed in
`ai_research_notes/k24free/REFEREE_R19B.md` (2026-12 AI research collaboration on this
repository).

Formalized by Claude.
-/

namespace Outerplanar.Wecc

open ThreeRoot in
/-- **`K₃,₃` is weighted `k`-ECC for every `k ≥ 4`.** -/
theorem wecc_K33 {k : ℕ} (hk : 4 ≤ k) : WECC K33 k := by
  refine wecc_K33_of_OVL hk ?_
  obtain rfl | rfl | h6 : k = 4 ∨ k = 5 ∨ 6 ≤ k := by omega
  · exact ovl_four
  · exact ovl_five
  · exact ovl_big h6

/-- `K₃,₃` is `k`-ECC for every `k ≥ 4`. -/
theorem ecc_K33 {k : ℕ} (hk : 4 ≤ k) : K33.ECCAt k := (wecc_K33 hk).eccAt

end Outerplanar.Wecc

namespace Outerplanar

open Wecc

/-- **A copy of `K₃,₃` is a weighted `k`-ECC block for every `k ≥ 4`.** -/
theorem wecc_of_iso_K33 {r : ℕ} (H : SimpleGraph (Fin (r + 1))) [DecidableRel H.Adj] {k : ℕ}
    (e : H ≃g K33) (hk : 4 ≤ k) : WECC H k :=
  (wecc_K33 hk).iso e.symm

end Outerplanar
