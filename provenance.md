# Provenance — who proved what

`references.md` is the bibliography. **This file is the credit ledger**: for every headline result in
the formalization, which theorem in which paper it is, or — where that is the honest answer — that it
is not in the literature at all.

The rule this project follows:

> **Every top-level theorem carries its attribution in its docstring.** A result that is *not* from
> the literature says so explicitly. Nothing is left for a reader to infer from context.

Formalizing a known theorem is not a mathematical contribution and is not presented as one. What is
new here is the mechanization, and — separately and much more modestly — a handful of findings listed
in §3 that only surfaced because a machine insisted on the details.

---

## 1. Theorems formalized from the literature

These are known results. The Lean proof is ours; the mathematics is not.

| Lean name | Result | Credit |
|---|---|---|
| `SimpleGraph.eval_chromaticPolynomial` | the Whitney subset expansion evaluates to the colouring count | **Whitney 1932**; Birkhoff 1912 for the polynomial itself |
| `SimpleGraph.ecc_iff_listColorFunction_eq_eval` | enumeratively chromatic-choosable at `n` (`n`-monophilic) ⟺ `P_ℓ(G,n) = P(G,n)` | definitional bridge; the notions are **Kostochka–Sidorenko 1990/92** and **Kirov–Naimi 2016** |
| `SimpleGraph.ERT.not_choosable`, `ERT.colorable` | `K_{n,nⁿ}` is `n`-colourable but not `n`-choosable | **Erdős–Rubin–Taylor 1980**; also Kirov–Naimi §5 |
| `SimpleGraph.ecc_of_isChordal`, `SimpleGraph.IsChordal.ecc` | chordal ⟹ enumeratively chromatic-choosable at every `n` | **Kostochka–Sidorenko 1990/92**; = Thm 2(i) of Chi et al. 2026 |
| `SimpleGraph.isChordal_iff_exists_cliqueTower` | chordal ⟺ has a simplicial elimination ordering | **Dirac 1961**; Fulkerson–Gross 1965 |
| `ListColoring.ecc_closePath_of_two_le`, `ListColoring.closePath_ecc` | **every cycle is enumeratively chromatic-choosable, every `n ≥ 2`** | **Kirov–Naimi 2016, Theorem 1**; = Thm 2(ii) of Chi et al. 2026 |
| `ListColoring.choosable_two_of_rubinFamily` | a vertex / even cycle / `θ_{2,2,2m}` is 2-choosable | **Rubin**, in Erdős–Rubin–Taylor 1980 — the *easy* direction |
| Theorem 2 (`ecc_two_iff…`) | connected `G` is enumeratively chromatic-choosable at `2` (the paper's "2-monophilic") ⟺ core is a vertex, a cycle, `K₂,₃`, or `G` has an odd cycle | **Kirov–Naimi 2016, Theorem 2**; = Thm 2(iv) of Chi et al. 2026, there attributed to [1, 6, 13, 16, 17] |
| `SimpleGraph.KN5.not_ecc`, `KN5.choosable`, `KN5.exists_choosable_not_ecc` | `H_{n+1}` is `(n+1)`-choosable but not enumeratively chromatic-choosable at `n+1`, for `n ≥ 2` | **Kirov–Naimi 2016, §5**, Lemmas 7 and 10 |
| `SimpleGraph.KN5.left_disjoint`, `KN5.left_card_eq`, `KN5.badColor_unique` | the two structural facts about `n`-lists on `K_{n,nⁿ}` with no colouring, and the uniqueness of a killing colour | **Kirov–Naimi 2016, §5**, Lemmas 8 and 9 |
| `SimpleGraph.KN5.exists_choosable_not_ecc_of_two_le` | for **every** list size `k ≥ 2`, a graph that is `k`-choosable but not enumeratively chromatic-choosable at `k` | **Kirov–Naimi 2016, §5**; the `k = 2` case is `θ_{2,2,4}`, not their `H₂` — see §3 |
| `SimpleGraph.exists_ecc_forall_ge` | `P_ℓ(G,m) = P(G,m)` for all large `m` | **Donner 1992**; threshold via **Wang–Qian–Yan 2017** |
| `SimpleGraph.ecc_of_two_pow_lt` | explicit threshold `2^{\|E(G)\|} < m` | weaker form of **Wang–Qian–Yan 2017**; superseded by **Dong–Zhang 2023** (`m ≥ \|E(G)\| − 1`) |
| Lemmas 1–6 | the supporting lemmas | **Kirov–Naimi 2016**, numbered as in the paper |
| `SimpleGraph.TwoDegenerate.completeBipartite_two_eccAt_{three,four,five}_iff` | `K₂,ₙ` is ECC at 3 for `2 ≤ n ≤ 10` and not for `n ≥ 12`; at 4 for `2 ≤ n ≤ 24` and not for `n ≥ 27`; at 5 exactly for `n ≤ 43` | **Kaul–Kumar–Liu–Mudrock–Rewers–Shin–Tanahara–To 2023** (Involve 16), Theorem 7 — proved here by a different method; the remaining cases `n = 11` (at 3) and `n = 25, 26` (at 4) are new, §3 |

### Rubin's theorem

**Rubin's theorem** (A. L. Rubin, in **Erdős–Rubin–Taylor**, *Choosability in graphs*,
Congr. Numer. **26** (1980), 125–157): *a connected graph is 2-choosable iff its core is a single
vertex, an even cycle, or `θ_{2,2,2m}` for some `m ≥ 1`.* Kirov–Naimi cite it; it is **proved here**
(`ListColoring.rubinTheorem`), so Theorem 2 carries no hypothesis
(`ListColoring.ecc_two_iff`).

| piece | Result | Credit |
|---|---|---|
| ⟸ | the three families are 2-choosable (`choosable_two_of_rubinFamily`) | **Rubin** — **proved** |
| 5 | `Θ(k₁,…,k_n)` is 2-choosable ⟺ `n = 3` and shape `(2,2,even)`, **arity arbitrary** (`choosable_two_gtheta_iff`) | a component of **Rubin's theorem**; as a statement it is a corollary of it. Proved here directly from list assignments, so it can feed the proof of Rubin without circularity — **proved** |
| 1 | core reduction, `G` 2-choosable ⟺ its core is (`choosable_iff_of_coreIs`) | standard, part of **Rubin's** argument — **proved** |
| 2 | every connected finite graph has a core (`hasCore`) | standard, assumed without proof wherever "the core" is used — **proved** |
| 3 | a **dumbbell** — two cycles joined by a path — is not 2-choosable (`not_choosable_two_of_dumbbell`) | standard, part of **Rubin's** argument — **proved** |
| 4–6 | shortest cycle `C₁` plus a shortest edge-disjoint path `P₁` between two of its vertices: `C₁` is a 4-cycle, `P₁` is even, and no edge lies outside `C₁ ∪ P₁` (`rubin_structure`) | **Rubin**, pp. 131–134 (his steps 4, 5, 6) — **proved** |
| ⟹ | assembly: core, structure, and the two isomorphism constructions (`rubinTheorem`) | **Rubin** — **proved** |

The structural theorem for 2-connected non-cycles that an earlier plan routed through is **not**
established here, and is not needed: Rubin's own steps 4–6 replace it. The refutations that killed
that route are recorded in §3 below and in the module docstring of `ListColoring.Rubin`.

**None of this is novel.** It is a theorem from 1980 that appears not to have been machine-checked before.

## 2. Theorems in the literature that this project does *not* claim

Listed so no reader mistakes an absence for a claim.

* **Chi, Lee, Morrissette, Mudrock, Nguyen, Whatley (arXiv:2605.10861, 2026), Theorem 4** —
  `Θ(l₁,l₂,l₃)` with `l₂,l₃ ≥ 2` is *not* enumeratively chromatic-choosable iff `l₁,l₂,l₃` all have
  the same parity and `{l₁,l₂,l₃} ≠ {2}`. **Not formalized.** Note this is a *different* statement
  from the generalized-theta classification above: it is about `P_ℓ = P` at every `m` (a counting
  property) for three arms, whereas ours is about 2-choosability (an existence property) for
  arbitrary arity. Their proof uses DP-coloring, which is not formalized here either.
* **Chi et al., Theorem 2(iii)** — `Θ(l₁,l₂,l₃)` is enumeratively chromatic-choosable when `l₁` has
  a different parity from both `l₂` and `l₃` (Halberg–Kaul–Liu–Mudrock–Shin–Thomason 2024;
  Bui–Kaul–Maxfield–Mudrock–Shin–Thomason 2023). **Not formalized.**
* **Dong–Zhang 2023** — the sharp threshold `m ≥ |E(G)| − 1`. **Not formalized**; we prove a weaker
  exponential bound.
* **Kirov–Naimi's §3 remark** that for `n = 2` a minimizing list assignment on a path need not be of
  type A or type B ("examples are easy to construct"). **Not formalized.**
* **Kirov–Naimi §6, Question 1's negative answer at `n = 2`** — that `P₂ □ P₃` is not
  `2`-monophilic while every path is. A corollary of Theorem 2 rather than a separate argument.
  **Stated but not proved**, as `ListColoring.OpenProblem.not_ecc_two_boxProd_path_two_three`.
* **Kirov–Naimi §6, Question 1** — **refuted** (recorded 2026-11-09). `K_k □ K_{1,k!}` has a
  `k`-list assignment with no colouring, while a clique and a star are chordal. The construction is
  the standard proof that a Cartesian product with a large star is not chromatic-choosable:
  Borowiecki–Jendrol'–Král'–Miškuf, Discrete Math. 306 (2006), and Kaul–Mudrock,
  arXiv:1811.02420. **The mathematics is theirs**; ours is only the observation that it answers
  Question 1 — we have not found that stated in either paper — and the Lean in
  `ProductCounterexample/` (`not_ecc_top_boxProd_star`, `not_productQuestion`), recorded as
  `ListColoring.OpenProblem.not_question1`. `OpenProblems.lean` stays a separate `lean_lib` so
  that no theorem can rest on its one remaining `sorry` (the remark above). **Question 2** — the modern `ν = τ`
  question recorded in §4 below — was answered negatively by Zhang–Dong (arXiv:2608.19773);
  their theorem *is* formalized, in `NonPersistence/`, and `ListColoring.OpenProblem.not_question2` is proved.
* **Dong–Koh 2008** (*Bounds for the real zeros of chromatic polynomials*, CPC 17) — real chromatic
  roots lie below `5.664Δ` (below `4.765Δ` when `Δ = 3`). **Not formalized as such**; the positivity
  half of `GridGen/`'s argument reaches the same constants and should be credited to them — see §3.
* **Zhang–Dong, arXiv:2609.08540 (2026)** — `P_ℓ(G,k) = P(G,k)` for `k ≥ 23.41Δ`, with a
  quantitative strictness estimate. **Not formalized as stated**; `GridGen/`'s theorems imply its
  qualitative content at the smaller threshold `⌈5.67Δ⌉`, by the same interpolation method.

## 3. Not from the literature

Most items here are artifacts of mechanization, recorded because they are the parts a reader could
not get from the papers. The first item is a small mathematical improvement found while auditing a
published construction.

* **`K₂,₂₆` is not ECC at four.** Kaul–Kumar–Liu–Mudrock–Rewers–Shin–Tanahara–To,
  *Bounding the List Color Function Threshold from Above* (2023), Theorem 7(ii), proves
  `Pℓ(K₂,n,4) = P(K₂,n,4)` for `n ≤ 24`, strict inequality for `n ≥ 27`, and explicitly leaves
  `n = 25,26` open. Re-evaluating their balanced four-list construction at `n = 26` gives
  `9,925,029,789,650 < 10,168,268,619,684`. The exact list, independent checker, and kernel proof
  are in `TwoDegenerate/`. This closes `n = 26` negatively.
* **`K₂,₁₁` is ECC at three and `K₂,₂₅` is ECC at four**, which, with the `K₂,₂₆` item above,
  settles all three cases that Kaul et al.'s Theorem 7 states are unknown. So `K₂,ₙ` is ECC at 3, 4,
  5 exactly for `n ≤ 11, 25, 43` (`SimpleGraph.TwoDegenerate.completeBipartite_two_eccAt_three_iff`
  and the `four`, `five` versions). The known ranges of those statements are Kaul et al.'s (§1). The
  reduction to one numeric inequality per overlap of the hub lists (push the right lists into
  `A ∪ B`, encode them by membership, group by type), the kernel-checked AM–GM branch-and-bound
  certificates, and the induction on `n / 4` that replaces their appeal to a companion paper for large
  `n` are ours (`TwoDegenerate/K2n/`). The list family of the negative side is their Lemma 11, and the
  push-into-`A ∪ B` step is their Lemma 5. Weighted AM–GM, and bounding convex relaxations by Lagrange
  duality, are standard. As far as a targeted search found, the three cases were open.
* **Monotonicity of ECC in n for K₂,ₙ** (`TwoDegenerate/K2nSqrt/Monotonicity.lean`).
  The statement is Conjecture 8 of Kaul et al. (arXiv:2207.04831).
  The two-endpoint interpolation, extension by the hub with the larger mixed
  rectangle, and bounds for the periodic witness were developed here. The push, the
  overlap k−1 lemma and the witness family are their Lemmas 5, 6 and 11.
  For k ≥ 6 the first failure lies strictly between
  C−7 and C+8 with C = 4 log(2)(k−1)². Combining these estimates with the
  small-list cases proves persistence in list size for K₂,ₙ starting at k ≥ 2.

* **`τ(K₂,ₙ) = O(√n)` (`TwoDegenerate/K2nSqrt/`).** `K₂,ₙ` is ECC at every `k ≥ 300` with
  `n ≤ k²` (`SimpleGraph.TwoDegenerate.K2nSqrt.completeBipartite_two_eccAt_of_sq_le`). Kaul–Kumar–
  Mudrock–Rewers–Shin–To, *On the List Color Function Threshold* (arXiv:2202.03431), prove the lower
  bound `τ(K₂,ₗ) − χ_ℓ(K₂,ₗ) ≥ C√l` (Theorem 4, not formalized) and conjecture `τ(K₂,ₗ) = Θ(√l)`
  (Conjecture 5; Conjecture 4 of arXiv:2207.04831, which proves the linear upper bound
  `⌈(n + 2.05)/1.24⌉` and calls the conjecture open). With their Theorem 4 the result here proves the
  conjecture. Ours: the four-class AM–GM with exact per-type class averages
  (`TwoDegenerate/K2nSqrt/Classes.lean`), and the four-regime analytic inequality
  (`TwoDegenerate/K2nSqrt/Analytic.lean`). Theirs: pushing lists into `A ∪ B` (Lemma 5) and the
  overlap-`k − 1` case (Lemma 6, reproved as `lemma6`). A targeted search on 2026-09-28 found no
  proof of the conjecture in the literature.

* **Every grid at `k ≥ 7` (`GridGen/Gauge/`).** Every rectangle `P_m □ P_n`, of any height and
  width, is ECC at every `k ≥ 7` (`ListColoring.ecc_boxProd_pathG_of_seven`). GridGen's column
  telescope is run with each column relabelled by a vertically consistent bijection onto
  `{0, …, k−1}`, so the telescoped quantity counts DP-colourings of an explicit cover; at each seam
  a box bound gives the gain of a deleted seam pair, and a Kempe-chain swap with a crossing-path
  count bounds the loss of each label transposition. For every `k ≥ 8` (`GridGen/Gauge/Eight/`):
  the next column's colour-proper, label-improper states are counted as relaxed diagonal pairs, each with a
  box-bounded gain, so a potential `(1 − ε)^{D_j} W_j` charges every transposition to a vertical
  list difference or a star; the transpositions run through labels that the deleted pairs leave
  unmatched, so the 4-cycle bad event has one phase; and crossing paths are counted exactly up to
  eighteen cells by a kernel-checked dynamic program (for `k ≥ 9` the constants are uniform in `k`,
  since the path-shape counts do not depend on `k`). At `k = 7` (`GridGen/Gauge/Seven/`): each
  transposition is charged to the star deleted just before it, in the same cover, so crossing
  paths with an end at the hole row and the three-cell path through the star's own cell are bounded
  against the star's hit event by box bounds (`θ₂ ≤ 512/3969`, `7/81` per phase), the other paths
  against the whole count; shortest witnesses are chordless and counted to twenty cells; a colour's
  two transpositions are pooled with its star, and the growth of the hit event between them is
  bounded by the chain bound inside the hit event (factor `1 + 7/50`). **Credits.** The route and
  its proof are this repository's (Claude, 2026-10-15 to 2026-10-18 for `k ≥ 8`, 2026-10-18 to
  2026-10-22 for `k = 7`); DP-colourings are Dvořák–Postle's and the swap is Kempe's. It supersedes
  the grid corollaries of the maximum-degree items below (`k ≥ 20`, then `17`, then `16`), which
  have been removed, and the height-four item's range above `k = 6`. Not checked against the
  literature beyond Kirov–Naimi's Question 1; `3 ≤ k ≤ 6` remains open at heights `≥ 7`,
  `3 ≤ k ≤ 5` at height six, `3 ≤ k ≤ 4` at height five and `k = 3` at height four.

* **Height-six grids at `k ≥ 6` (`GridGen/Six/`).** Every `6 × (n+1)` grid is ECC at every
  `k ≥ 6` (`GridGen.Six.ecc_boxProd_pathG_five`); before this, height six was known at `k ≥ 7`.
  The column-lookback route with six rows (52 patterns, 32 reflection orbits): the pattern weights
  lie in a cone of five transient rays and a narrow invariant box; a chain-fibre pattern bound
  (`0.0122`); a symbolic greedy count minimality; 7,768 mismatch classes pointwise (checked at 496
  dominating classes), 803 by dual certificates over the state bits, three by exact certificates;
  an exact initial inequality. **Credits.** The route and its certificates are Codex's (OpenAI,
  2026-10-29, `ai_research_notes/cx/h6k6/NOTE.md`); the independent review, which finished the
  exact check of the 803 certificates (`ai_research_notes/H6_K6_REVIEW_2026-10-29.md`), and the
  Lean development are this repository's (Claude, 2026-10-29/30). The route needs height ≤ `k`
  (the pattern map `patCap`), so heights `≥ 7` at `k = 6` need a new reference.

* **Height-five grids at `k ≥ 5` (`GridGen/Five/`).** Every `5 × (n+1)` grid is ECC at every
  `k ≥ 5` (`GridGen.Five.ecc_boxProd_pathG_four`); before this, height five was known at `k ≥ 7`
  (the gauge item above). The route is the height-four item's, with five rows: an invariant
  per-pattern box of the fifteen pattern weights (eleven reflection orbits); a universal lower
  bound `|sts A| ≥ κ·n₁·∏ r̃ⱼ`, `κ = 123125/128018`, from greedy interval profiles; a chain-fibre
  lemma for the pattern term with exact dual certificates at the 1,024 box corners; an analytic
  certificate for every list-mismatch quad outside 24 small ones and 38 dual certificates over the
  state bits; exact certificates for the 24 small quads (13 up to row reflection, 58 list shapes,
  137,717 column types, kernel-checked); and an analytic initial inequality. **Credits.** The
  height-five box, count, pattern and bit-level certificates, the exact-layer reductions and the
  Lean development are this repository's (Claude, 2026-10-23), built on the height-four method
  (whose credits, including Codex's, are in the next item). Not checked against the literature
  beyond Kirov–Naimi's Question 1. **`k = 5` (Codex, OpenAI, 2026-10-27; review and Lean by
  Claude, 2026-10-28/29).** The box of the `k = 6` argument is too loose at `k = 5`; Codex's route
  replaces it by a cone of five transient rays and a narrow invariant box around the Perron vector
  (pattern term `0.025`), with the bit-level and exact certificates of the earlier items (16
  exact classes, 227 shapes, 813,495 column types). The independent review
  (`ai_research_notes/H5_K5_REVIEW_2026-10-28.md`) completed Codex's unfinished exact checks.
  `3 ≤ k ≤ 4` remains open at height five, and the method degrades with height (the
  single-mismatch margin at height six is about `0.0036`).

* **Height-four grids at `k ≥ 4` (`GridGen/Four/`).** Every `4 × (n+1)` grid is ECC at every
  `k ≥ 4` (`GridGen.Four.ecc_boxProd_pathG_three`); before this, height four was known only at
  `k ≥ 16`, from the maximum-degree item below. The certificates covered `7 ≤ k ≤ 15`; as the
  gauge item above reached `8` and then `7` they were removed (the `k = 7` ones on 2026-10-22), and
  `k = 6` was added on 2026-10-21. The route is GridGen's column telescoping: one seam
  inequality between consecutive columns for every horizon, reduced to the eight corners of a box of
  pattern weights that the uniform transfer maps into itself, then proved per previous column by
  factoring its successor count into four row rates, bounding each rate's log against the uniform
  one, and averaging the state-dependent terms with fibre bounds. At `k = 7` (removed) the pattern
  term was capped at `(1-ρ)/ρ`, which left five small list-mismatch triples; for those each
  successor count was computed exactly from membership bits and checked against a linear lower
  bound by kernel evaluation over every column type (`GridGen/Four/Exact.lean` keeps the method). **Credits.** The reduction to the box, the row-rate localisation, the
  reference-palette pattern term in its final form, the initial inequality, the concavity reduction
  of the `k = 8` certificate to fourteen vertices, the `k = 7` cap and exact certificates,
  and the Lean development are this repository's (Claude, 2026-10-10 to 2026-10-16). **Codex
  (OpenAI), consulted on 2026-10-15** (`ai_research_notes/CODEX_H4_SEAM_BOUNDS_2026-10-15.md`),
  supplied the symbolic invariant box `ρ = 1 − 2/(k−2)³`, the one-sided error bounds for rows three
  and four (`rate3_err`, `rate4_err` and their uniform counterparts), the observation that strict
  three-row locality is false together with the defect-free tail bound that replaces it
  (`rate4_tail`), and the first certificate at `k = 8`. **`k = 6` (Claude, 2026-10-21).** The box
  edge `487/500`; sharp fibre bounds (`R + m − 1` options, with end rows separate); the cap
  `min(q|D|, 1)` on pinned sums; the `e`-min form of the row-three and row-four errors; the
  chord bound on the state-bit loss (`zslope`); a pattern lemma comparing the uniform class
  frequencies at list size `5` with the box corners (`pattern_six`, cap `209/14123`); and exact
  certificates for the sixteen remaining mismatch triples, 69 list shapes and 79,439 column types
  (`GridGen/Four/Exact6.lean`, `Small6/`). Not checked against the literature beyond Kirov–Naimi's
  Question 1, which asks this for every grid. **`k = 5` (Claude, 2026-10-24).** The averaged
  inequality of the `k = 6` argument fails at `k = 5` (about `−0.019` at `(0,1,0)`), but the true
  one-column inequality holds. The box edge `118/125`; a universal count constant from greedy
  profiles; new pins, an event-conditioned fibre bound and a marginal bound for one or two adjacent
  middle rows from the path marginals on both sides (`Pins5`, `Block5`); dual certificates over the
  state bits for 201 triples; exact certificates for fourteen small triples (59 list shapes, 62.5k
  column types); `(0,0,0)` pointwise; an analytic initial inequality. **`k = 4` (Codex, OpenAI,
  2026-10-25; Lean by Claude, 2026-10-26/27).** The one-column inequality is false at `k = 4`.
  Codex's argument: a depth-two lookback with an invariant twelve-ray cone, a classification of the
  four list patterns where the one-column seam is negative (a min-over-three recurrence lower bound,
  palette reduction and exact branching), and an endpoint-fibre pairing. Reviewed independently in
  this repository (`ai_research_notes/H4_K4_REVIEW_2026-10-26.md`), which also designed the
  kernel certificate (branch-and-bound trees, option merging, reversal). `k = 3` remains open at
  height four.

* **Degree-sensitive deletion ratios (`GridGen/PolymerPeel*.lean`, `PeelDegree.lean`).** The same
  interpolation, but the deletion ratio `Z(U) ≥ q Z(U − v)` is required only when `v` has at most
  `Δ − 1` neighbours in `U`; every comparison the argument makes deletes a connected block outward
  from a root or an anchor edge, and each step of that deletion removes a vertex that has already
  lost a neighbour. Full-degree roots then only need positivity (root odd mass `< 1`). This lowers
  every degree threshold by about four: `Δ ≤ 3, 4, 5, 6, 7, 8` at `k ≥ 11, 17, 22, 28, 33, 39`
  (`SimpleGraph.eccAt_of_degree_le_three_eleven`, …).
  A second refinement (`GridGen/PolymerPair*.lean`, `PolymerUpperRoot.lean`) proves the upper ratio
  `Z(U) ≤ k x Z(U − v)` alongside, and uses it to keep the positive neighbour-pair blocks `{v, u, w}`
  at a root; that takes `Δ ≤ 4, 6, 8` to `k ≥ 16, 27, 38`, and every rectangular grid to `k ≥ 16`
  (`SimpleGraph.eccAt_of_degree_le_four_sixteen`; the grid corollary is superseded by the gauge
  item and removed).
  **Both ideas are Codex's (OpenAI), proposed when consulted on 2026-10-07**
  (`ai_research_notes/CODEX_GRID_ALL_HEIGHTS_2026-10-07.md` §3, including the `k ≥ 16` sketch);
  the Lean development, the certificates for `Δ ≠ 4` and the `Δ − 2`-port treatment of smaller roots
  are this repository's. Strictness is not proved at these thresholds. Not checked against the
  literature beyond the sources credited in the item below.

* **Maximum-degree thresholds for the list colour function (`GridGen/`).** Every finite graph is
  `k`-ECC once `567Δ ≤ 100k`, and there adjacent unequal lists force `P(G,L) > P(G,k)`, so on a
  connected graph only constant assignments attain equality (`SimpleGraph.eccAt_of_maxDegree_bound`,
  `GridGen.Polymer.col_eq_colConst_iff_of_certifiedAt`). The same certificate gave
  `Δ ≤ 3, 4, 5, 6, 7, 8` at `k ≥ 15, 20, 26, 32, 37, 43` (every rectangular grid at `k ≥ 20`);
  those instances were removed on 2026-10-17, superseded by the item above and the gauge item.
  **Mostly not new ideas, and credited in `GridGen/README.md`:** the connected-block expansion
  and tree-graph bound (standard; Sokal 2001), the tree deficiency inequality (Wang–Qian–Yan
  2017), the interpolation with tree-wise charging (Zhang–Dong 2026, who get `23.41Δ`), and — by
  the exact agreement of constants — the sign-separated positivity recursion (Dong–Koh 2008,
  real chromatic roots). What is ours is carrying Dong–Koh's constants over to the comparison with
  arbitrary list assignments: charging only odd blocks, tree by tree, in the derivative, while
  keeping the edge-deletion partition functions. The strictness statements were first proved at the
  uniform threshold by a concurrent Codex review (2026-09-23). No optimality is claimed. A result
  of the 2026 AI research collaboration, like `Cacti/`, `Ladder/` and `Grid3/`.

* **Outerplanar graphs and ears on edges (`Outerplanar/`).** Graphs built by pendant vertices and
  ears on edges are `k`-ECC for `k ≥ 4`, and `3`-ECC when no ear closes a triangle
  (`ecc_of_earBuilt_of_four_le`, `ecc_three_of_earBuilt`; for polygon dissections
  `ecc_of_isDissection`; for `k ≥ 4` with cut vertices, given a block decomposition,
  `ecc_of_blocks_of_four_le`, added 2026-11-29 by Claude: such graphs are ear-built). **New as far as we can determine**, with one exception: maximal
  outerplanar graphs are 2-trees, hence chordal, so they are ECC at every `n` by
  Kostochka–Sidorenko (the chordal row in §1); no other outerplanar result was found in the
  literature (2026-11). A result of the 2026-11 AI research collaboration, paper proof in
  `ai_research_notes/OUTERPLANAR_PROOF_DRAFT_2026-11-09.md`, reviewed adversarially once before
  formalization. **Not ours:** Egerváry's theorem (1931), reproved in `Outerplanar/Egervary.lean`;
  the twisted-cycle count reuses `Cacti/`. **Overlap:** Chi et al. (arXiv:2605.10861) classify
  theta graphs (two cycles sharing an edge is the smallest case here; only their abstract and
  main theorem were read); cacti and ladders are earlier special cases in this repository. The
  inclusion of all outerplanar graphs in the class is formal for those with a Hamiltonian cycle
  and for those given by a block decomposition (`earBuilt_of_blockDecomp`). Mathlib has no
  planarity, so "outerplanar implies such a decomposition" is not formalized. At three colours one triangle is allowed as the seed of the construction
  (`ecc_three_of_triangle_seed`, same collaboration, 2026-11-10; the triangle's capacity bound is
  a short variant of the one-thread theorem and not taken from `Cacti/`), and more generally any
  2-tree (`ecc_three_of_twoTree_seed`, same collaboration, 2026-11-10). **Not ours:** the six
  colourings matched on every edge of a 2-tree are Bradshaw–Masařík–Stacho, *Flexible list
  colorings in graphs with special degeneracy conditions*, J. Graph Theory 101(4) (2022) 717–745,
  Theorem 3.2 (arXiv:2006.15837). They were rediscovered here and are formalized with a different
  proof (a monodromy-parity argument, `Outerplanar/SixFamily.lean`). A 2-tree on its own is
  chordal and already covered by Kostochka–Sidorenko. What is new is the bound when ears are glued
  onto the seed.

* **Every outerplanar graph is `3`-ECC (`Outerplanar/Full/`).** `P(G, L) ≥ P(G, 3)` for every
  3-list assignment, triangles included (`Outerplanar.Full.ecc_three_of_blocks_full`,
  `ecc_three_of_isDissection_full`, comparator shard `outerplanar`). Combined with the `k ≥ 4`
  ear construction: `ecc_of_blocks_of_three_le`, every graph with a block decomposition is
  `k`-ECC for every `k ≥ 3` (also claimed). **New as far as we can
  determine.** The proof is agy's (2026-11-28 interactive session of the AI research
  collaboration): a four-state invariant on the normalised pair profile of each edge, closed
  under gluing faces and under cut vertices. The paper proof was refereed in rounds R10–R15
  (`ai_research_notes/OUTERPLANAR_FULL_3ECC_2026-11-28.md` and the blueprint
  `OUTERPLANAR_LONG_FACES_LEAN_BLUEPRINT_2026-11-28.md`), and the formalization is by Claude
  subagents. **Not ours:** the six-families in the strongest state, which are
  Bradshaw–Masařík–Stacho 2022 as above. The block-decomposition model (`BlockModel.lean`) comes
  from an earlier round of the same collaboration. Some intermediate theorems were removed on
  2026-11-29 because this result subsumes them: those for at most 7, 13 or 15 even faces per
  block, and for light triangles. They are kept on the branch `outerplanar-partial-results`. The
  six-even-face theorem (`SixEvenBuild.lean`) stays, because `Full/` builds on it.

* **Graphs with no `K₂,₃` minor are `k`-ECC for every `k ≥ 3` (`Outerplanar/Minor/`,
  `Outerplanar/Clique*.lean`).** The theorem is `ecc_of_not_K23`, claimed in the comparator.
  **New as far as we can determine.** It is a result of the 2026-11-29 session of the AI
  research collaboration, with these parts:
  - The clique lemma and its rooted form are by Claude (note
    `ai_research_notes/K23_MINOR_FREE_EXPLORE_2026-11-29.md`). They use the relabelling-bijection
    idea behind Egerváry-type rank-one dominance.
  - The elementary existence proof (a minimum separation by a clique of size at most two, then
    Theta certificates) is by a Fable subagent and was refereed by Claude
    (`ai_research_notes/k23free/FABLE_EXISTENCE_IDEAS.md`).
  - The formalization is by Claude subagents.

  **Not ours:** the classical facts this matches. A 2-connected graph with no `K₂,₃` minor is
  outerplanar or `K₄`, and outerplanar graphs are exactly the graphs with no `K₄` and no `K₂,₃`
  minor (Chartrand–Harary 1967). Neither is used in the proof, which derives the block structure
  it needs.

* **The minor-closed dichotomy (`Outerplanar/Wecc/Dichotomy/`).** A minor-closed class of finite
  graphs is `k`-ECC for all large `k`, with one threshold for the class, iff it excludes some `K₂,ₜ`
  (`uniform_iff`); graphs without a `K₂,ₜ` minor are weighted `k`-ECC for every `k ≥ dichK t`
  (`wecc_of_not_K2t`). The first is claimed in the comparator. **New as far as we can determine** (web
  and arXiv search of 2026-12-22; no expert has been asked). It is a result of the AI research
  collaboration of December 2026:
  - The statement and the analytic half (balanced laws on a tree decomposition, the cavity estimate,
    the labelling) are by Codex (`Outerplanar/Wecc/MinorDichotomy.md`), refereed by Claude.
  - The bounded tree decomposition used in Lean (`Decomp/`) is by a Claude subagent and replaces §2
    of that note. Its only referee is Lean.
  - The formalization is by Claude.

  **Not ours:**
  - Necessity rests on the lists of Kaul et al., *Bounding the list color function threshold from
    above* ([arXiv:2207.04831](https://arxiv.org/abs/2207.04831)), Lemma 11. That `τ(K₂,ₙ)` is
    unbounded is due to Kaul, Kumar, Mudrock, Rewers, Shin and To
    ([arXiv:2202.03431](https://arxiv.org/abs/2202.03431)).
  - The structure of graphs without a large `K₂,ₙ` minor is due to Guoli Ding
    ([arXiv:1702.01355](https://arxiv.org/abs/1702.01355), Theorem 1.5): iterated 2-sums of
    outerplanar-like graphs and of bounded graphs with fans and strips added. A decomposition with
    *some* bound on bags and pairs probably follows from it; we have not worked this out. What we
    did not find stated is the bound on the number of bags containing a given pair, or explicit
    bounds.
  - Bounded treewidth without a `K₂,ₜ` minor is due to Bodlaender, van Leeuwen, Tan and Thilikos
    (*On interval routing schemes and treewidth*, Inform. and Comput. 139 (1997), width `2t - 2`);
    Liu and Yoo ([arXiv:2509.09895](https://arxiv.org/abs/2509.09895)) prove the best possible
    width `t`, for every excluded apex-forest.
  - The Erdős–Pósa property of connected subgraphs, balanced separators and the recursion on them
    are standard.

  **Related.** Excluding `K₂,ₜ` also governs uniform bounds for degree-truncated choosability of
  2-connected graphs: Zhou, Zhu and Zhu ([arXiv:2308.15853](https://arxiv.org/abs/2308.15853)) and
  H. Zhou ([arXiv:2610.36586](https://arxiv.org/abs/2610.36586)). That is a different problem, about
  the existence of one colouring.

* **The topological dichotomy (`Outerplanar/Wecc/Dichotomy/Top/`).** A class of finite graphs closed
  under topological minors is `k`-ECC for all large `k`, with one threshold for the class, iff it
  excludes some `K₂,ₜ` as a topological minor (`topMinorClosed_iff`). It is claimed in the second comparator run
  (`comparator/thresholds.json`), with the thresholds below.
  **New as far as we can determine** (short web searches of 2026-12-24; no expert has been asked). It
  is a result of the AI research collaboration of December 2026:
  - The conjecture, the mixed averages and a first, incomplete proof are by Claude.
  - The first complete proof is by Codex (`Outerplanar/Wecc/TopologicalDichotomy.md`), reviewed by
    Claude. The inequality for the pair weights and the bounds independent of depth are due to it.
  - A first proof in Lean (commit 05d7366, threshold `t^O(t)`) follows its outline with a different
    elimination order, a one-vertex expansion and a direct bound for the densities. These changes are
    by Claude; their only referee is Lean.
  - **The threshold `O(t²)`**, also for ordinary minors (`wecc_of_not_isTopMinor`, `wecc_of_not_isMinor`),
    is by Codex (`Outerplanar/Wecc/QuadraticTopological.md`): finite differences of the log
    interaction, with the maximum over the unmarked vertices inside the average over the marked ones.
    It keeps the order and the density bound of the first Lean proof. Reviewed and formalized by
    Claude; `Top/Quadratic.lean` is by Codex.
  - **The linear lower bound for the threshold** (`le_threshold`, `Top/Lower.lean`) is a short remark by
    Claude on a known graph: `K₄,₂,…,₂` with an even number `k` of parts is not `k`-choosable, by
    H. Enomoto, K. Ohba, K. Ota and J. Sakamoto (Discrete Math. 244 (2002), 55–66), with the lists given
    by J. Noel ([arXiv:1309.0225](https://arxiv.org/abs/1309.0225), Proposition 3.6).
  - **The lower bound `t² / log t` for topological minors** (`exists_not_eccAt_of_log`,
    `sq_lt_of_threshold_top`, `Top/Ordered.lean`; `Outerplanar/Wecc/TopologicalLowerBound.md`) is by Claude.
    No separate literature search was made for it.
  - **The threshold `O(t log t)` for ordinary minors** (`edgeEstimate_of_not_minor`, `wecc_of_not_minor_log`,
    `wecc_of_not_minor_explicit`, `Top/Minor.lean`) is by Codex (`Outerplanar/Wecc/ConnectedBoundary.md`):
    change all remaining labels at once and count in the contracted graph. The logarithmic comparison
    `wecc_of_edgeEstimate_log` is also by Codex, with its Lean proof. Reviewed and formalized by Claude, who
    replaced the distance order by layers for graphs which need not be connected, and the differentiation
    by products of pairs. No literature search was made.
  - **The linear threshold for ordinary minors** (`wecc_of_not_minor_linear`, `threshold_linear`,
    `Top/Linear.lean`). The statement was proposed by Codex with a paper proof (`Outerplanar/Wecc/LinearMinor.md`,
    `PairPieces.md`), which Claude read but did not check in full. The proof in Lean is a different one, by Claude
    (`LinearThreshold.md`): insertion of the colours one at a time, second differences, and a bound for the
    influence of disjoint changes. It uses the order and the bounds of `ConnectedBoundary.md` (Codex). Two
    lemmas for Codex's version are in `Dichotomy/PairBudget.lean` (Codex) and are not used. No literature search was
    made.
  - **The upper bound `O(t² / log t)` for topological minors** (`wecc_of_not_isTopMinor_log`, `threshold_top`,
    `Top/Sharp.lean`) is by Codex (`Outerplanar/Wecc/LogTopological.md`), including the Lean files
    `Top/LongWalks.lean` and `Top/MeanBalance.lean`. The rest was formalized by Claude (`Top/Dom.lean`, `Wide.lean`,
    `WideLog.lean`, `History.lean`, `LogState.lean`), who bounded the interaction pointwise by functions of two
    labels (`Dom.lean`), from which the averaged estimates of the note follow. No literature search was made.
  - **Paper proof, not in Lean**, by Codex, checked by Claude; no literature search was made: the limit of
    simultaneous labelling (`LabellingBarrier.md`), which applies a theorem of T. Li, J. Liang, H. Yu and R. Zhou on
    stateless allocation (*Tight Cell-Probe Lower Bounds for Dynamic Succinct Dictionaries*, Theorem 1.5).

  **Not ours:** Menger's theorem (`Top/Menger.lean`, the proof in Diestel, *Graph Theory*, §3.3);
  Weißauer's theorem on graphs without a large block
  ([arXiv:1702.04245](https://arxiv.org/abs/1702.04245)), used in the note but not in Lean; the notion
  of `∞`-admissibility, which the elimination order bounds, see Dvořák
  ([arXiv:1209.0129](https://arxiv.org/abs/1209.0129)). We did not find the bound for graphs without a
  topological `K₂,ₜ` stated, but it may well be known.

* **Graphs with no `K₂,₄` minor are `k`-ECC for every `k ≥ 7` (`Outerplanar/Wecc/VertexRemoval/`).** The
  theorems are `ecc_of_not_K24` and `wecc_of_not_K24`, claimed in the second comparator run. A result of the AI
  research collaboration of December 2026; no literature search was made for this theorem, and no expert has been
  asked. The vertex-removal step (`wecc_of_removable`), the proof that a removable vertex exists (`stuck_iso`) and
  the formalization are by Claude, for `k ≥ 8`. The removal step at degree three and `k = 7`
  (`Seven.wecc_of_pairs_seven`) is by Codex (`Outerplanar/Wecc/VertexRemovalSeven.md`), reviewed and formalized by
  Claude. An independent Claude agent reviewed an earlier version of the rest, for `k ≥ 9`; its present form was
  checked by Lean only.

  **Not ours:** Menger's theorem, and the structure theorem for graphs with no `K₂,₄` minor by Ellingham,
  Marshall, Ozeki and Tsuchiya ([arXiv:1409.4632](https://arxiv.org/abs/1409.4632)). The first version of the
  proof used that theorem; the present one does not.

* **The formalization itself.** As far as we can determine, list coloring and choosability had not
  been formalized in any proof assistant before this project.
* **A Mathlib `TODO` discharged.** *A graph that is not 2-colourable contains an odd cycle* is listed
  as an open `TODO` in Mathlib's `Combinatorics/SimpleGraph/Bipartite.lean` at the pinned revision.
  Theorem 2's converse needs it, so it is proved here —
  `ListColoring.exists_odd_isCycle_of_odd_closed_walk` (strong induction on walk length: rotate to a
  repeated vertex, cut at its second visit, and one of the two shorter closed walks is odd) plus the
  bridge from Mathlib's `cycleGraph` to `closePath`. Classical mathematics, but a genuine and
  reusable gap in the library rather than a fact about this project. Worth upstreaming.
* **`ListColoring.const_block`, `armBlockLists_forced`, `alt_chain`** (`ThetaClass.lean`) — the
  induction along an arm of unbounded length. The informal proofs say "it is then easy to check";
  these lemmas are what that phrase expands to. Presentation, not mathematics.
* **Lemma 3(c) fails at `k = 0`.** Kirov–Naimi's hypothesis "path of length at least one" is
  load-bearing, not decorative — machine-checked witness in `plan.md`. This *confirms* the paper.
* **`ThetaAlternative` was false.** An auxiliary hypothesis invented *in this repository* to split
  Rubin's theorem into a structural half and a colouring half. `K₂,₄` refutes it. It has been
  deleted. This is a defect in our scaffolding and **not** an error in Kirov–Naimi, which cites
  Rubin's theorem rather than proving it. Recorded in `plan.md`.
* **Three further structural claims of ours, all refuted.** Recorded because the *shape* of the
  mistake repeated: **`contains` and `is` are not interchangeable here**, and neither is
  "a theta" and "a *bad* theta".
  * *connected, min degree `≥ 2`, not a cycle ⟹ **contains** a theta subgraph* — **false**: the
    **bowtie** (two triangles sharing a vertex) contains no theta at all. And useless even where it
    holds, since the theta produced may be a *good* one, and good thetas are 2-choosable.
  * *connected, min degree `≥ 2`, not a cycle ⟹ **is** a generalized theta, or contains two cycles
    meeting in ≤ 1 vertex* — **false**, refuted by `K₃,₃ − e` on six vertices; 4,162 of the 129,073
    bipartite 2-connected non-cycle graphs on `≤ 9` vertices satisfy neither branch. (Note the *is*:
    under a `contains` reading `K₃,₃ − e` refutes nothing, since it contains both `θ(1,3,3)` and
    `θ(2,2,2)` — which is precisely why containment is the wrong predicate.)
  * *two cycles meeting in at most one vertex are not 2-choosable* — **false** without a connecting
    path, since two **disjoint** even cycles are 2-choosable.

  All are defects in this repository's scaffolding; none appears in Kirov–Naimi. `plan.md` records
  a corrected three-branch alternative, which is **empirical and unproved**.
* **`ListColoring.not_choosable_two_of_dumbbell`** — two cycles joined by a path are not 2-choosable.
  A standard step of Rubin's argument, proved here. Mildly notable: it needs **no parity case
  split**, because the forcing chain kills a prescribed colour at a cycle's base point regardless
  of the cycle's parity.
* **One error found in Kirov–Naimi: §5's Lemmas 7, 9 and 10 fail at `n = 1`.** The paper states
  Lemmas 7 and 10 "for all `n ≥ 1`" — i.e. down to list size `2` — and §5's opening sentence claims
  the construction for each `n ≥ 2` in the `H_n` indexing. It does not reach the bottom case:
  * `p` is the least integer with `nᵖ > x^{n²}`, which at `n = 1` reads `1 > x` with
    `x = col(K_{1,1}, L_j) = 2`. **No such `p` exists**, so `H₂` is not defined.
  * For any `p` whatsoever, `v₁` is joined to both ends of the single edge of `G_{1,1} = K_{1,1}`,
    so `H₂` contains a **triangle**. Then `col(H₂, 2) = 0 < 2 = col(H₂, L)` — Lemma 7's inequality
    reversed — and `H₂` is vacuously enumeratively chromatic-choosable at `2` by the paper's own
    fact (2); not being `2`-colourable it is not `2`-choosable, so Lemma 10 fails as well.
  * Lemma 9 fails independently at `n = 1`: `K_{1,1}` with both lists `{0,1}` has **two** colours
    whose deletion destroys every colouring, not at most one.

  All three are machine-checked `#guard`s in `ListColoring/Section5.lean`, which assumes `2 ≤ n`
  throughout. **The paper's conclusion survives**: at list size `2` the witness is `θ_{2,2,4}`,
  which is `2`-choosable by Rubin's theorem and not enumeratively chromatic-choosable at `2` by
  Kirov–Naimi's own Figure 2 — both proved here, and `SimpleGraph.KN5.exists_choosable_not_ecc_of_two_le`
  assembles the two ranges into the statement for every `k ≥ 2`. The defect is in the stated range
  of three lemmas, not in the theorem they serve.

  This is the **only** error found in the paper. Every other refuted claim in this project has been
  one of ours — see the four above.

## 4. A note on the name

Kirov–Naimi's "`n`-monophilic" is the pointwise property `P_ℓ(G,n) = P(G,n)` at one `n`. The term
that has since taken hold is **enumeratively chromatic-choosable**, first formally defined in Kaul
et al., *Bounding the list color function threshold from above*, Involve **16** (2023) 849–882.

Allred and Mudrock, *Enumerative Chromatic Choosability* ([arXiv:2505.05662](https://arxiv.org/abs/2505.05662)),
give the precise vocabulary, built on two invariants:

* **`ν(G)`**, the *list color function number* — the smallest `t ≥ χ(G)` with `P_ℓ(G,t) = P(G,t)`.
* **`τ(G)`**, the *list color function threshold* — the smallest `k ≥ χ(G)` such that
  `P_ℓ(G,m) = P(G,m)` for **every** `m ≥ k`. Always `χ(G) ≤ χ_ℓ(G) ≤ ν(G) ≤ τ(G)`.

| term | definition | |
|---|---|---|
| **enumeratively chromatic-choosable** | `τ(G) = χ(G)` | agreement at every `m` |
| **weakly enumeratively chromatic-choosable** | `ν(G) = χ(G)` | agreement at the single value `m = χ(G)` |

**Why the name is built this way.** *Chromatic-choosable* is Ohba's 2002 notion `χ(G) = χ_ℓ(G)` —
lists cost nothing at the level of the *number*. `P_ℓ` is the enumerative analogue of the chromatic
polynomial, so *enumeratively* chromatic-choosable lifts the same property from a number to a
counting function. The implication runs the right way, which is what justifies the name: if
`P_ℓ(G,χ(G)) = P(G,χ(G))` then that common value is positive, so `G` is `χ(G)`-choosable and
`χ_ℓ(G) = χ(G)`. Allred–Mudrock note that examples separating the two notions are scarce.

**Where Kirov–Naimi sits.** For a graph with `χ(G) = 2`, "2-monophilic" is exactly *weakly
enumeratively chromatic-choosable*, i.e. `ν(G) = 2`. Allred–Mudrock's Theorem 10 obtains the same
classification — core `K₁`, `C_{2k+2}`, or `K₂,₃` — for the full notion, i.e. `τ(G) = 2`. So their
result strengthens Kirov–Naimi's Theorem 2 from `ν` to `τ`, settling the `χ = 2` case of the open
question below. For a general fixed `n` the literature gives the pointwise property **no name at
all**; `n`-monophilic remains the only one anyone has proposed.

**The question, and its answer.** Whether `ν(G) = τ(G)` for every graph — equivalently, whether
`P_ℓ(G,m) = P(G,m)` propagates from `m` to `m+1` — was Question 2 of Allred–Mudrock and Question 1
of Chi et al. 2026, and both trace it to Kirov–Naimi. It is **false**. Zhang and Dong,
*Non-persistence of equality between chromatic polynomials and list-color functions*
([arXiv:2608.19773](https://arxiv.org/abs/2608.19773), 20 August 2026), Theorem 6, construct for
every `k ≥ 3` infinitely many `k`-colourable graphs that agree at `k` and fail at `k+1`. That
theorem is formalized here in `NonPersistence/`, and it is what discharges
`ListColoring.OpenProblem.not_question2`. The mathematics is entirely theirs; see §2 of this file
for how credit is kept.

**This repository's naming.** The pointwise predicate is the workhorse (Theorem 1 is "for every
`n`", Theorem 2 is at `n = 2`), so it is **`SimpleGraph.ECCAt G n`**, with
**`SimpleGraph.ECC G := ∀ n, G.ECCAt n`**, both expanded in the module docstring of
`ListColoring.Defs`, and `n`-monophilic recorded there as the historical name. Every declaration
that used to read `monophilic_…` now reads `ecc_…`; the module namespace and directory are
`ListColoring`, since the library is about list colourings and not only about this one predicate.
Prose throughout the development leads with the modern term and mentions `n`-monophilic in passing;
the one place the old wording is kept verbatim is where the docstrings of
`ListColoring.ecc_two_iff` and `ListColoring.ecc_two_iff_of_rubin` quote Theorem 2 as the paper
prints it.

Two caveats about the fit, both recorded above. First, `ECC` quantifies over every `n`, including
`n < χ(G)` where the property is vacuous (`SimpleGraph.ecc_of_not_colorable`), so it agrees with
`τ(G) = χ(G)`; `SimpleGraph.ecc_iff_forall_two_le` is the reformulation that drops the free cases.
Second, at `χ(G) = 2` the paper's Theorem 2 characterizes `ν(G) = 2`, the *weak* notion, so
`ListColoring.ecc_two_iff` is a statement about `ECCAt _ 2` and **not** about `ECC`; the two do not
coincide in general, by the Zhang–Dong theorem above.
