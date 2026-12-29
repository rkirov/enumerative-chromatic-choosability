# List coloring and enumeratively chromatic-choosable graphs — a Lean 4 formalization

[![CI](https://github.com/rkirov/enumerative-chromatic-choosability/actions/workflows/ci.yml/badge.svg)](https://github.com/rkirov/enumerative-chromatic-choosability/actions/workflows/ci.yml)

📖 **[Read the companion book](https://rkirov.github.io/enumerative-chromatic-choosability/)**

A machine-checked development of Kirov & Naimi, *List coloring and n-monophilic graphs*,
Ars Combinatoria **124** (2016), 329–340 ([arXiv:1004.5183](https://arxiv.org/abs/1004.5183)).

Give each vertex of a graph its own list of `n` permitted colors and count the proper colorings
respecting those lists. A graph is **enumeratively chromatic-choosable at `n`** when that count is
minimized by giving every vertex the *same* list. Kostochka and Sidorenko raised the question in
1990; Kirov and Naimi prove that every cycle is enumeratively chromatic-choosable at `n` for every
`n`, characterize the graphs that are enumeratively chromatic-choosable at `2`, and construct, for
each `n`, a graph that is `n`-choosable but not enumeratively chromatic-choosable at `n`.

**A note on the name.** Kirov and Naimi call this property "`n`-monophilic". The name the literature
settled on is *enumeratively chromatic-choosable* (Kaul et al., Involve **16** (2023) 849–882;
Allred–Mudrock, [arXiv:2505.05662](https://arxiv.org/abs/2505.05662); Chi et al.,
[arXiv:2605.10861](https://arxiv.org/abs/2605.10861)), and that is the name used throughout this
development: `SimpleGraph.ECCAt G n` for the property at one `n`, and `SimpleGraph.ECC G` for
`∀ n, G.ECCAt n`. `provenance.md` §4 records the history, the relation to Ohba's
*chromatic-choosable*, and the invariants `ν(G)` and `τ(G)` the modern papers state things with.

As far as we can determine, **list coloring and choosability have not been formalized in any proof
assistant before**, and Mathlib at the revision targeted here has no chromatic polynomial, no
choosability, no DP-coloring, no chordality, and no Brooks or Vizing. Everything here is built from
`SimpleGraph` and `Finset`.

## Results at a glance

`k`-ECC is short for "enumeratively chromatic-choosable at `k`". Every positive result, order of growth and
refutation in these two tables is proved in Lean from the three standard axioms. **The paper and the results it quotes** are listed under
[What is proved](#what-is-proved). **Beyond the paper**, from the AI research collaboration on this repository in
2026 (credits, and what is known from the literature, are in `provenance.md`):

| Graphs | `k`-ECC for | Remarks |
|---|---|---|
| cacti | every `k ≥ 3` | the cacti that are `2`-ECC are classified |
| no `K₂,₃` minor, in particular outerplanar | every `k ≥ 3` | `3` is best possible |
| no `K₂,₄` minor | every `k ≥ 7` | false at `k = 2`; `3 ≤ k ≤ 6` open |
| no `K₂,ₜ` minor | every `k ≥ 10¹³(t+1)` | linear in `t` is the right order |
| no `K₂,ₜ` as a topological minor | every `k ≥ 10⁶⁰·t²/log t`, `t ≥ 2` | `t²/log t` is the right order |
| `K₂,ₙ` | `n ≤ 11, 25, 43` at `k = 3, 4, 5` | exact; for `k ≥ 6` the first failure is at `n = 4 log(2)(k−1)² + O(1)` |
| grids of height 2, 3 | every `k ≥ 3` | `3` is best possible |
| grids of height 4, 5, 6 | every `k ≥ 4`, `5`, `6` | |
| all rectangular grids | every `k ≥ 7` | |
| maximum degree `Δ` | every `k ≥ 5.67Δ` | slightly better for small `Δ` |

| Question | Answer |
|---|---|
| Which minor-closed classes are `k`-ECC for all large `k`, with one threshold for the class? | exactly those that exclude some `K₂,ₜ`; the same holds for topological minors |
| Kirov–Naimi, Question 1: for `k ≥ 3`, is the Cartesian product of two `k`-ECC graphs `k`-ECC? | no: a clique times a star |
| Kirov–Naimi, Question 2: is a `k`-colourable `k`-ECC graph also `(k+1)`-ECC? | not always (Zhang–Dong) |

What is left open is collected under [Open questions](#open-questions).

## Maximum-degree bounds and arbitrary grids

Every finite simple graph is `k`-ECC whenever `567 * Δ ≤ 100 * k`, equivalently
`k ≥ ceil(5.67Δ)`, where `Δ` is its maximum degree (`SimpleGraph.eccAt_of_maxDegree_bound`).
A degree-sensitive version of the same induction, which needs the deletion ratio only at vertices
with at most `Δ − 1` remaining neighbours, gives `Δ ≤ 3, 4, 5, 6, 7, 8` at
`k ≥ 11, 17, 22, 28, 33, 39`. Keeping the positive neighbour-pair blocks at a root, with an upper
deletion ratio proved alongside, takes degrees four, six and eight one further, to `k ≥ 16, 27, 38`
(`SimpleGraph.eccAt_of_degree_le_three_eleven`, `SimpleGraph.eccAt_of_degree_le_four_sixteen`,
`GridGen/PeelDegree.lean`). Both refinements were proposed by Codex (OpenAI) when consulted on
2026-10-07. At `⌈5.67Δ⌉`, two adjacent vertices with different lists force strictly more
colourings, so on a connected graph only the constant assignments attain `P(G,k)`; strictness is
not proved at the sharper thresholds.

All of these are instances of three theorems with their numbers abstracted into rational
certificates (`GridGen/PolymerCertificate.lean` and its degree-sensitive and neighbour-pair variants). The method is a finite interpolation between `P(G,k)` and
`P(G,L)`. Its positivity half coincides, constants included, with Dong–Koh's 2008 bound on real
chromatic roots. The comparison with list assignments improves Zhang–Dong's `k ≥ 23.41Δ`
(September 2026). [`GridGen/README.md`](GridGen/README.md) has the argument, the certificate
table and the credit. `lake build GridGen.PolymerAxiomAudit` runs 36 guarded axiom checks. None
of this is ECC at every list size.

**Height four.** `P₄ □ Pₙ` is `k`-ECC for every `k ≥ 4` (`GridGen.Four.ecc_boxProd_pathG_three`,
[`GridGen/Four/`](GridGen/Four/README.md)), by the column-lookback route: a seam inequality between
consecutive columns, proved for `k = 6` by bounding each previous column's log count ratio row by
row and averaging with fibre bounds (the smallest list mismatches, 16 triples in 69 list shapes,
are certified exactly, by kernel evaluation over all column types); at `k = 5` with the box edge
`118/125`, dual certificates over the state bits with new pins (event-conditioned fibre bounds and
a marginal bound for one or two adjacent middle rows) for all but fourteen small triples, exact
certificates for those (62.5k column types), and the triple `(0,0,0)` pointwise; `k ≥ 7` is the
next paragraph. At `k = 4` the one-column inequality is false; Codex (OpenAI) found a two-column
lookback with an invariant twelve-ray cone and a classification of the four list patterns where
the one-column seam is negative, each paid by a partner term in its fibre. The classification is
certified in Lean by branch-and-bound trees over the min-over-three recurrence
(`GridGen/Four/K4/`, about an hour of kernel checking).

**Height five.** `P₅ □ Pₙ` is `k`-ECC for every `k ≥ 5` (`GridGen.Five.ecc_boxProd_pathG_four`,
[`GridGen/Five/`](GridGen/Five/README.md)), by the same route with five rows: a per-pattern
invariant box of pattern weights, an analytic certificate (a universal count constant from greedy
interval profiles, a chain-fibre pattern lemma with exact dual certificates at the box corners)
for every list mismatch outside 24 small ones, dual certificates over the state bits for some of
those, and exact certificates (137,717 column types up to row reflection) for the rest (`k = 6`).
At `k = 5` the box is too loose; Codex (OpenAI) replaced it by a cone of five transient rays and a
narrow invariant box around the Perron vector, which cuts the pattern term to `0.025`; dual
certificates and exact certificates for 16 mismatch classes (813,495 column types) finish it
(`GridGen/Five/K5/`).

**Height six.** `P₆ □ Pₙ` is `k`-ECC for every `k ≥ 6` (`GridGen.Six.ecc_boxProd_pathG_five`,
[`GridGen/Six/`](GridGen/Six/README.md)): the same route with six rows and Codex's cone, a
chain-fibre pattern bound of `0.0122`, 7,768 mismatch classes pointwise, 803 by dual certificates
over the state bits and three by exact certificates. The route needs the height to be at most `k`,
so it stops here at `k = 6`.

**Every grid, `k ≥ 7`.** Every rectangle `P_m □ P_n` is `k`-ECC for every `k ≥ 7`
(`ListColoring.ecc_boxProd_pathG_of_seven`, [`GridGen/Gauge/`](GridGen/Gauge/README.md)),
uniformly in the height. This supersedes the polymer route's grid corollaries (every grid at
`k ≥ 20`, then `17`, then `16`), which have been removed. Each column is relabelled by a vertically consistent bijection onto `{0, …, k-1}`, so
the telescoped quantity counts correspondence colourings of an explicit cover. At a seam each
leaving colour gains a box-bounded factor. The label transpositions that keep the gauge
consistent (at most two per leaving colour) lose at most a Kempe-chain bad event, bounded by
counting crossing paths. For every `k ≥ 8` three more things are needed: the next column's
colour-proper but label-improper states are counted (a relaxation gain per vertical list difference, which pays for
the transpositions); the transpositions run through labels left unmatched by the deleted pairs,
so the 4-cycle bad event has one phase instead of two; and crossing paths are counted exactly up
to eighteen cells by a kernel-checked dynamic program (at `k = 8`; for `k ≥ 9` the constants are
uniform in `k`, since the path-shape counts do not depend on `k`). At `k = 7` the losses of a transposition
are charged to the star deleted just before it, in the same cover: crossing paths with an end at
the hole row, and the three-cell path through the star's own cell, are bounded against the star's
hit event by box bounds, the other paths against the whole count, with chordless crossing paths
counted to twenty cells; the growth of the hit event between a colour's two transpositions is
bounded by the chain bound inside the hit event.
The open grid cases are now `k = 3` at height four, `3 ≤ k ≤ 4` at height five, `3 ≤ k ≤ 5` at height six and `3 ≤ k ≤ 6`
at heights `≥ 7`.

## Layout

| | |
|---|---|
| `ListColoring/` | the formalization |
| `Cacti/` | the cactus classification — beyond the paper, see below |
| `Ladder/` | ladders are `k`-ECC for every `k ≥ 3` — beyond the paper, see below |
| `Outerplanar/` | **every outerplanar graph is 3-ECC** (`Outerplanar/Full/`); graphs built by pendant vertices and ears on edges are `k`-ECC for every `k ≥ 4`, and 3-ECC when no ear closes a triangle (triangles are allowed in a 2-tree seed) — beyond the paper, see below. `Outerplanar/Minor/`: no `K₂,₃` minor. `Outerplanar/Wecc/`: weighted `k`-ECC, the dichotomy for minor-closed classes (`Dichotomy/`), graphs with no `K₂,₄` minor (`VertexRemoval/`), and research notes |
| `Grid3/` | height-three grids are `k`-ECC for every `k ≥ 3` (`Grid3/Four/` is the `k = 4` case, `Grid3/Three/` the `k = 3` case) — beyond the paper, see below |
| `GridGen/` | maximum-degree thresholds (`k ≥ ceil(5.67Δ)`; `Δ ≤ 3, 4` at `k ≥ 11, 16` by the degree-sensitive certificates); the column-lookback route, carried out at height four for `k ≥ 4` (`GridGen/Four/`), height five for `k ≥ 5` (`GridGen/Five/`) and height six for `k ≥ 6` (`GridGen/Six/`); and the gauge route, every rectangle at `k ≥ 7` (`GridGen/Gauge/`) |
| `NonPersistence/` | Zhang–Dong's theorem, which refutes Kirov–Naimi §6 Question 2 |
| `ProductCounterexample/` | a clique times a star (Borowiecki–Jendrol'–Král'–Miškuf, Kaul–Mudrock) is not `k`-ECC, which refutes Kirov–Naimi §6 Question 1 |
| `TwoDegenerate/` | `K₂,₂₆` is not 4-ECC (refuting a uniform 2-degenerate-graph conjecture); `K₂,ₙ` is 3-, 4-, 5-ECC exactly for `n ≤ 11, 25, 43`; `τ(K₂,ₙ) = O(√n)` (first failure at `4 log(2)(k−1)² + O(1)`), monotonicity in n for every k |
| `OpenProblems.lean` | Kirov–Naimi §6's questions, both **refuted**; one known remark is still asserted with `sorry` |
| `formalization.yaml` | registry metadata (mathlib-initiative v0.4): sources, main results, fidelity, and the `alignment` map from every numbered result of the paper, and every result beyond it, to its Lean name, file and status |
| `book/` | a Verso textbook companion: the paper, and four chapters on the results beyond it (see `book/README.md`) |
| `plan.md` | milestones, design decisions, progress log, and findings |
| `references.md` | verified bibliography, with corrections to the literature |
| `check-submission.py` | lints the repository against a registry's mechanical requirements — licence, metadata, layout |
| `provenance.md` | **credit ledger** — which theorem in which paper each result is, and what is not claimed |
| `survey.md` | the original scoping report that started the project |

## Building

Toolchain: `leanprover/lean4:v4.35.0`; Mathlib is pinned in `lake-manifest.json` (master `56a00585`).

```sh
lake exe cache get     # fetch Mathlib oleans (first time only)
lake build             # the formalization
```

For the companion book (Verso `v4.35.0`):

```sh
cd book
lake build                                                     # checks every example in the text
lake env lean --run Main.lean --output _out --depth 2 --without-tex
python3 -m http.server 8000 --directory _out/html-multi        # Verso needs a server, not file://
```

Two notes carried over from development, both recorded in `plan.md`:

* The book deliberately declares **no `lean_exe`** — linking a native binary that imports Mathlib
  forces compiling all of Mathlib to object code (~2700 jobs, several GB). Hence the interpreted
  `lake env lean --run` invocation above.
* On the machine this was developed on, `.lake/packages` was a symlink into a sibling Mathlib
  checkout to save disk. That is a purely local optimisation, is `.gitignore`d, and is not needed
  for a fresh clone.

## What is proved

| Paper result | |
|---|---|
| Lemma 1 (cone over a clique) | ✅ |
| Kostochka–Sidorenko — every graph with a simplicial elimination ordering | ✅ |
| Lemma 2 (list swap → nested lists) | ✅ |
| Lemma 3(a),(b),(c) — the `A_k`/`B_k` recurrences and minimizing assignments | ✅ |
| Lemma 4 (strict monotonicity on paths) | ✅ |
| **Theorem 1 — every cycle is enumeratively chromatic-choosable at `n`, every `n ≥ 2`** | ✅ |
| Lemma 5 (cores, as pendant towers) | ✅ |
| Lemma 6 (`K₂,₃` is enumeratively chromatic-choosable at `2`) | ✅ |
| **Theorem 2** — the characterization of the graphs enumeratively chromatic-choosable at `2`, unconditionally | ✅ |
| §5 building block — `K_{n,nⁿ}` is `n`-colourable but not `n`-choosable | ✅ |
| §5 Lemmas 7, 8, 9, 10 and the full `H_{n+1}` construction | ✅ |
| **§5's conclusion at every list size `k ≥ 2`** — a graph that is `k`-choosable but not enumeratively chromatic-choosable at `k` | ✅ |

**One erratum in the paper, at `n = 1`.** Lemmas 7 and 10 of §5 are stated "for all `n ≥ 1`", i.e.
down to list size `2`. Lemmas 7, 9 and 10 are all false there, and
`ListColoring/Section5.lean` therefore assumes `2 ≤ n` throughout. The reason is structural: `p` is
defined as the least integer with `nᵖ > x^{n²}`, which at `n = 1` reads `1 > x` with
`x = col(K_{1,1}, L_j) = 2` — no such `p` exists, so `H₂` is not defined. Take any `p` anyway and
`v₁` is joined to both ends of the single edge of `G_{1,1} = K_{1,1}`, so `H₂` contains a triangle;
then `col(H₂, 2) = 0 < 2 = col(H₂, L)`, which is Lemma 7's inequality reversed, and `H₂` is not
`2`-colourable, so it is not `2`-choosable either. All three failures are `#guard`s at the foot of
that file. The paper's conclusion is unaffected: list size `2` is witnessed instead by `θ_{2,2,4}`,
`2`-choosable by Rubin and not enumeratively chromatic-choosable at `2` by the paper's own Figure 2
— both already proved here, and combined in
`SimpleGraph.KN5.exists_choosable_not_ecc_of_two_le`. This is the only error found in Kirov–Naimi;
`provenance.md` §3 records it, along with the rather longer list of claims of *ours* that were
refuted.

One dependency is worth stating plainly. **Rubin's characterization of 2-choosable graphs** (A. L.
Rubin, in Erdős–Rubin–Taylor 1980, pp. 131–134) had not, as far as we can determine, been formalized
anywhere. It is proved here, in both directions — `ListColoring.rubinTheorem` — out of
`choosable_two_of_rubinFamily` (⟸), the generalized-theta classification
`choosable_two_gtheta_iff` (arbitrary arity), the dumbbell case `not_choosable_two_of_dumbbell`,
Rubin's steps 4–6 (`rubin_structure`) and the core extraction (`hasCore`). It is a theorem from
1980; none of the mathematics is ours.

Kirov–Naimi's Theorem 2 is stated in `ListColoring/Theorem2.lean` with `RubinTheorem` as its first
explicit argument and the core alternatives as **real definitions** rather than abstract
propositions; `ListColoring.ecc_two_iff` supplies that argument, so Theorem 2 now assumes
nothing beyond connectivity. (The two live in different files only because everything Rubin's
theorem is proved from imports `ListColoring/Theorem2.lean`.)

## Beyond the paper: the cactus classification

`Cacti/` proves a result that is not in Kirov–Naimi and, as far as we know, not in the literature:
**the complete enumerative-chromatic-choosability spectrum of a cactus.** A *cactus* is a connected
graph in which any two cycles sharing an edge are the same cycle.

> A cactus is enumeratively chromatic-choosable — at *every* list size — iff it has at most one
> cycle or contains an odd cycle. (`ListColoring.isCactus_ecc_iff`)

The proof, in outline. Fix a root `r`. Both sides of `colConst k ≤ col L` are statements about the
*rooted profile* at `r` — the count of colourings per colour of `r` — so the goal is
`k·A ≤ ∑_c x_c`, where `A` is the uniform profile. That sum is what a cut vertex fails to respect,
so the induction over the block structure carries a pointwise bound on the profile instead and
converts to the sum only at the root, by an inequality of arithmetic-geometric type. The recursion
has one hard case: a cactus with no cut vertex is a single cycle.

Which pointwise bound depends on the list size, and that is the whole difficulty:

| | |
|---|---|
| `k ≥ 4` | the pair bound `A² ≤ x_c·x_d`. Peeling a block costs a factor, and the slack `k - 3 ≥ 1` pays for it |
| `k = 3` | the slack is exactly zero and the pair bound is **false**. GM dominance `A³ ≤ ∏_c x_c` replaces it, with every step tight — equality at the uniform configuration — so nothing anywhere may be discarded |
| `k = 2` | not a counting argument at all: an odd cycle makes both counts zero, and a cactus with two even cycles has none of the cores Theorem 2 allows |

The cycle blocks are where the three cases differ, and they split by parity. An odd cycle admits a
*balanced core* — a subfamily of colourings hitting every vertex-colour pair exactly `A` times —
at every list size, so odd cycles never need anything heavier. An even cycle admits none. Above `3`
a transfer matrix handles it; at `3` nothing so cheap works, which is why `Cacti/RefTensor.lean`
through `Cacti/LargeBranch.lean` exist: a tensor capacity argument over the cycle's word model,
split into `C₄`, `C₆` and every longer cycle.

The book's [*Beyond the Paper: Cacti*](https://rkirov.github.io/enumerative-chromatic-choosability/) chapter is a
guide to all of this that assumes only the chapters before it. `Cacti/Examples.lean` pins the definition down on three
graphs — `K₄` refused, a triangle accepted, and the bowtie accepted while having two cycles, which
is what keeps the classification from being a statement about unicyclic graphs.

This is the result of a 2026 AI research collaboration on this repository, not of the paper; the
working notes are in `ai_research_notes/`. `Cacti/` imports `ListColoring/` and is never imported
by it.

## Beyond the paper: ladders

`Ladder/` settles the height-two case of Kirov–Naimi §6's **Question 1** — *is a Cartesian product
of two enumeratively chromatic-choosable graphs one?* — for paths, which is the case the
`ai_research_notes/` grid conjecture is about:

> Every `2 × (n+1)` grid is enumeratively chromatic-choosable at every list size `k ≥ 3`
> (`ListColoring.ecc_boxProd_pathG_one`), and the count it is tight against is
> `k(k-1)(k² - 3k + 3)ⁿ` (`ListColoring.colConst_boxProd_pathG_one`).

Paths are chordal, hence qualify at every list size, so a positive answer to Question 1 would have
given every rectangular grid outright. **Question 1 itself is false** (recorded 2026-11-09): `K₃`
times the star with six leaves has a 3-list assignment with no colouring, although both factors are
chordal — the standard example of a Cartesian product that is not chromatic-choosable
(Borowiecki–Jendrol'–Král'–Miškuf 2006; Kaul–Mudrock, arXiv:1811.02420), formalized in
`ProductCounterexample/` and recorded as `ListColoring.OpenProblem.not_question1`. The grid case is
therefore a conjecture in its own right, not an instance of an open question; only height two is
settled in `Ladder/`.

The proof is a transfer matrix on rungs. Grade the colourings of the first `j` columns by the
colours `(a,b)` of the last rung; adding a column replaces that vector by
`N'(c,d) = ∑_{a ≠ c, b ≠ d} N(a,b)`. What has to be shown is that each column multiplies the total
by at least `λ_k = k² - 3k + 3`, the number of successors a rung has under uniform lists. It does
not, pointwise: one state can be short by exactly one. The invariant

> **(I)** for every state `(a,b)`: `rowMass(a) + colMass(b) ≤ total`

pays for that deficit, and the work is showing the transfer preserves it.

`k ≥ 3` is sharp and enters at exactly one place, `Ladder.inv_ones`: the first rung's all-ones
vector satisfies (I) iff `2k ≤ k² - k`. At `2` the `2 × 3` grid really does fail.

Two things make the formal proof shorter than the pen-and-paper argument it started from. The
count of successors is itself a count of *states of two shortened lists*, which turns the whole
analysis into arithmetic and replaces a 1,200,000-configuration finite check by
`Ladder.deficient_structure`. And the mass off a state's row and column is an instance of the same
`ext`-weighted sum one list size down, so the lemma that buys the factor `λ_k` also proves the
transfer preserves (I) — no separate argument, and no `k = 3` / `k ≥ 4` split. The bridge needs no
ladder graph of its own: the induced subgraph of `pathG 1 □ pathG (n+1)` on the older columns *is*
`pathG 1 □ pathG n`.

Also a 2026 AI research collaboration result, not the paper's; notes in `ai_research_notes/`.
`Ladder/` imports `ListColoring/` and is imported by nothing — in particular not by
`OpenProblems.lean`, which stays imported by nothing at all.

## Beyond the paper: height three

`Grid3/` settles the height-three case of Question 1 for paths at every list size `k ≥ 3`:

> Every `3 × (n+1)` grid is enumeratively chromatic-choosable at every list size `k ≥ 3`
> (`ListColoring.ecc_boxProd_pathG_two_of_three`; `ecc_boxProd_pathG_two_of_four` is the `k ≥ 4`
> case), and the count it is tight against is
> `Fne k n · k(k-1)² + Dp k n · k(k-1)` (`ListColoring.colConst_boxProd_pathG_two`), where
> `Fne`, `Dp` are the integer sequences `Fne (i+1) = ene·Fne i + gam·Dp i`,
> `Dp (i+1) = Fne i + del·Dp i` of `Grid3/Transfer.lean` — `12, 54, 246, 1122, 5118, …` at `k = 3`.

Height three is different in kind from height two: the uniform count is not geometric (its
transfer has two eigenvalues), so no scalar per-column invariant can be tight, and the ladder's
proof does not extend. What replaces it is an exact **telescoping identity**: the list count minus
the uniform count is an initial term plus one term per seam, "the actual seam minus the uniform
pattern transfer, applied to the uniform future counts of the remaining columns". At height three
the states have two equality patterns, and every horizon reduces to two integer inequalities per
seam — the note's `(H1)`, and a Perron-growth inequality made integral by replacing `κ - 1` with
`1/cc`, `cc = (k-2)(k²-3k+3)`, which is what the future counts allow at every horizon.

Both inequalities are linear in the state vector, and the vector at a seam is a nonnegative
combination of the successor indicators of the states one column back, so both are checked
pointwise: for one state and three consecutive columns of lists. Fibred over the middle colour,
each is a sum of per-colour terms that do not depend on the middle list at all, and a **pair
lemma** — any two distinct colours have nonnegative sum — closes it. The pair lemma rests on a
pointwise bound on each state's deficiency, exact at uniform, and on an integer inequality whose
threshold is exactly `(k-2)(k-3) ≥ k + 1`: a colour can be *bad* only when it is the unique colour
of the next middle list missing from the next top (or bottom) list, and then every other colour
carries a surplus `(k-2)·z·(x-1) - 1` that pays for it.

`k = 4` needs two columns of lookback: the one-column pointwise form is false there
(`Grid3.not_depthOK_four_one`), while `Grid3/DepthTwo.lean` reduces the theorem to two explicit
finite local predicates on four consecutive columns, and `Grid3/Four/` proves them. The pair lemma
becomes *conditional*: the pair sum is at least `1`, or at least `-1` in two explicit Bad
configurations — a punctured bottom (or top) list equal to the next `T ∩ M` (resp. `M ∩ B`), with
one irregular middle colour — and it is proved, together with a regular-colour lemma, by LP
certificates over the 31 Venn atoms of the five lists involved, generated by
`ai_research_notes/cx/eig/gen6.py` and checked by `linear_combination` (`Grid3/Four/ArithPair/`,
one module per size-and-membership pattern, with the case split on membership bits replaced by
McCormick product facts). Over a column a Bad colour costs exactly one, and the depth-two
accounting (`Grid3/Four/Depth.lean`) injects each Bad state two columns back into a state with
surplus at least one, so the seam slack stays nonnegative.

`k = 3` cannot use this route: the Perron-growth inequality is false on actual chains. `Grid3/Three/`
proves it by an entropy argument instead. A list assignment with at least one nonuniform column
carries a Markov chain on column states whose column laws are the *signature laws* of the 39
column types and whose seam kernels are certified couplings; the chain's entropy is at least
`log 12 + n·log ρ` with `ρ = (5 + √17)/2`, and at most the log of the number of list colourings,
which is the inequality. The couplings are 22,157 records, one per row-reflection orbit of the
43,736 maximal seam keys, each checked by `decide +kernel` on a packed big-`Nat` literal
(`Grid3/Three/Cert/Data/`), with a kernel-checked enumeration proving that every valid maximal
key, or its reflection, has a record (`Grid3/Three/Cert/Keys/`); an arbitrary assignment is
canonicalized onto those records column by column
(`Grid3/Three/{Column,Seam,ColourMaps,Transport}.lean`), a seam whose record is the reflected
one is built between the reflected columns and carried back (`Grid3/Three/Reflect.lean`, the
column laws being reflection-equivariant), the uniform-to-uniform seam is the Parry
kernel with entropy exactly `log ρ` (`Grid3/Three/Cert/Parry.lean`), and the all-uniform
assignment is handled by a direct injection (`Grid3/AllU.lean`). See `Grid3/Three/README.md`.

Also a 2026 AI research collaboration result. `Grid3/` imports `ListColoring/` and is imported by
nothing.

## Beyond the paper: 2-degeneracy is not enough, and exact thresholds for `K₂,ₙ`

`TwoDegenerate/` refutes the tempting grid generalization that every 2-degenerate graph is
enumeratively chromatic-choosable at every list size `k ≥ 4`. The complete bipartite graph
`K₂,₂₆` is 2-degenerate, but an explicit four-list assignment has

```text
 9,925,029,789,650 list colorings
10,168,268,619,684 constant-list colorings.
```

The general `K₂,n` construction comes from Kaul et al., *Bounding the List Color Function
Threshold from Above* (2023). Their Theorem 7(ii) proves failure for `n ≥ 27` and leaves `n = 25,26`
open. Re-evaluating their balanced-list formula gives the `n = 26` witness above, closing that case
negatively. `TwoDegenerate/Counterexample.lean` proves a general 16-fibre counting formula, checks
the two exact counts in the kernel, and verifies an explicit 2-degeneracy ordering.

More completely, for list sizes three, four and five the thresholds are now exact:

> `K₂,ₙ` is enumeratively chromatic-choosable at 3, 4, 5 exactly when `n ≤ 11`, `n ≤ 25`,
> `n ≤ 43` (`SimpleGraph.TwoDegenerate.completeBipartite_two_eccAt_{three,four,five}_iff`).

Kaul et al.'s Theorem 7 proves these except at `K₂,₁₁` (list size 3) and `K₂,₂₅`, `K₂,₂₆` (list size
4), which the paper states are unknown; here `K₂,₁₁` and `K₂,₂₅` are ECC and `K₂,₂₆` is not. The
positive side reduces an arbitrary list assignment, by pushing the right-hand lists into the union
of the two hub lists and grouping them by type, to one inequality per overlap of the hub lists: a
sum of products of powers over multiplicities summing to `n`. Each is closed by a kernel-checked
branch-and-bound certificate whose nodes are weighted AM–GM bounds with integer weights. Near each
threshold the convex relaxation falls below the constant count, so integrality is essential there.
The negative side is Kaul et al.'s Lemma 11 family with an induction on `n / 4`, in place of their
appeal to a companion paper for large `n`. `TwoDegenerate/README.md` has the details, a comparison
with the paper's proofs, the generator, and the remaining research direction.

### Monotonicity in n and the square-root bound

For fixed k, ECC for `K₂,ₙ₊₁` implies ECC for `K₂,ₙ`. This proves Conjecture 8 of
[Kaul et al.](https://arxiv.org/pdf/2207.04831). For every k ≥ 2, ECC also
persists as the list size increases. For k ≥ 6 let C = 4 log(2)(k−1)².
ECC holds for n ≤ C−7 and fails for n ≥ C+7, so the first failing width
is **4 log(2)(k−1)² + O(1)**.

[The Lean statements](TwoDegenerate/K2nSqrt/Monotonicity.lean) are
`SimpleGraph.TwoDegenerate.completeBipartite_two_eccAt_of_succ`,
`…completeBipartite_two_eccAt_mono` and `…completeBipartite_two_eccAt_window`. The proof interpolates between two widths
in the ratio of ordinary fibre counts. When the hubs overlap, appending one of
their lists extends a counterexample. A single periodic witness handles larger
widths. See the [proof guide](TwoDegenerate/K2nSqrt/README.md).

## Beyond the paper: outerplanar graphs and ears on edges

`Outerplanar/` proves that a graph built from nothing by adding, one at a time, a vertex with at
most one earlier neighbour or an *ear on an edge* — a path of new vertices joined to two **adjacent**
earlier vertices — is `k`-ECC for every `k ≥ 4` (`Outerplanar.ecc_of_earBuilt_of_four_le`), and
`3`-ECC when every ear has at least two vertices, i.e. no ear closes a triangle
(`Outerplanar.ecc_three_of_earBuilt`). These are the graphs each of whose blocks is an edge or an
edge-retaining 2-sum of cycles: all outerplanar graphs, 2-trees, books of cycles. Mathlib has no
planarity, so the outerplanar case is formal for polygon dissections — the outerplanar graphs with a
Hamiltonian cycle (`Outerplanar.ecc_of_isDissection`, `ecc_three_of_isDissection`) — and, for
`k ≥ 4`, for every graph given by a block decomposition into polygon dissections, cut vertices
included (`Outerplanar.ecc_of_blocks_of_four_le`, via `earBuilt_of_blockDecomp` in
`Outerplanar/FourBlocks.lean`). In the vocabulary of the literature these are threshold
statements, `τ(G) ≤ 4` and `τ(G) ≤ 3`. At three colours one triangle is allowed: a graph built in the
same way from a triangle instead of from nothing, with ears of at least two vertices, is `3`-ECC
(`Outerplanar.ecc_three_of_triangle_seed`). More generally the seed may be any 2-tree — an edge, then
vertices joined to the two ends of an existing edge — so all triangles may lie in one triangulated
region (`Outerplanar.ecc_three_of_twoTree_seed`; the seed carries six list colourings using every
colour of every list twice).

**Every outerplanar graph is `3`-ECC**, triangles included: `P(G, L) ≥ P(G, 3)` for every assignment
`L` of 3-element lists. Formally: every graph with a block decomposition into polygon dissections is
`3`-ECC (`Outerplanar.Full.ecc_three_of_blocks_full`), and in particular every polygon dissection is
(`Outerplanar.Full.ecc_three_of_isDissection_full`, claimed in the comparator). Together with the
`k ≥ 4` theorem: **every outerplanar graph is `k`-ECC for every `k ≥ 3`**, i.e. `τ(G) ≤ 3`
(`Outerplanar.ecc_of_blocks_of_three_le`, for any block decomposition, cut vertices included;
claimed in the comparator). The threshold is sharp: two 4-cycles sharing a vertex are not `2`-ECC
(Kirov–Naimi, Theorem 2). More generally, **every graph with no `K₂,₃` minor is `k`-ECC for every
`k ≥ 3`** (`Outerplanar.ecc_of_not_K23`, claimed in the comparator). It is stated with graph minors
(branch sets, `Outerplanar/Minor/Defs.lean`), so it assumes no planarity, and it contains the
outerplanar graphs, which are exactly the graphs with no `K₄` and no `K₂,₃` minor
(Chartrand–Harary). Two new ingredients go into it:
* the clique lemma (`Outerplanar/CliqueLemma.lean`), which lets a complete block hanging at a
  vertex be absorbed by relabelling bijections and AM–GM;
* the existence lemma (`Outerplanar/Minor/Lobe.lean`): without a `K₂,₃` minor, a graph of minimum
  degree two has an ear on an edge or a hanging `K₄`, found by a minimum separation and a shortest
  chordless walk.
These give a block decomposition into polygon dissections and complete graphs
(`Outerplanar.blockDecompK_of_not_K23`). The outerplanar proof (agy,
2026-11-28 interactive session; source of record
`ai_research_notes/OUTERPLANAR_FULL_3ECC_2026-11-28.md`, refereed in the R10–R15 rounds) carries a
four-state invariant on the normalised pair profile of each edge — dominant, dominant with one
exceptional cell, a "weak" state, and a lower bound on the product over every six-family of
colourings (Bradshaw–Masařík–Stacho, J. Graph Theory 2022) — and shows it is closed under gluing a
face of every length along an edge and under cut vertices. About 8,700 integer Gibbs certificates
and exact finite checks, all evaluated by the kernel, close the triangles and squares
(`Outerplanar/Full/SqData/`, `SqXData/`) and the short cases of long faces (`LongWData/`,
`LongOneSData*`, `LongEvenData*`). Transfer-matrix bounds cover the rest of the long faces. The planar analogue fails: `K₂,₁₂` is
planar and not `3`-ECC.

The adjacency of the two attachment vertices is what separates this class from the series-parallel
graphs, where `K₂,₁₂` already fails at three colours (`TwoDegenerate/`). The proof carries, for a
piece rooted at an edge, the invariant that its pair profile dominates a rank-one matrix with
normalised factors (by Egerváry's theorem, formalized in `Outerplanar/Egervary.lean`, the same as
a bound on every fixed-point-free bijection between the two lists). Closure under attaching a
cycle reduces to a capacity lemma for partial covers of a cycle (`Outerplanar.cl_four_le`,
`cl_three`), proved by induction on the number of colours: remove one cut thread and compare with
the cover whose monodromy is a derangement. The lemma is false for three colours on the digon,
which is why triangles need the separate argument of `Outerplanar/Full/`. Source of record:
`ai_research_notes/OUTERPLANAR_PROOF_DRAFT_2026-11-09.md`. A result of the 2026-11 AI research
collaboration, not of the paper; cacti (`Cacti/`) and ladders (`Ladder/`) are special cases, and
Chi et al. (arXiv:2605.10861) classify theta graphs, which overlaps the case of two cycles sharing
an edge.

## Beyond the paper: which minor-closed classes have a uniform threshold

`Outerplanar/Wecc/Dichotomy/` answers this for every minor-closed class of finite graphs: **the class
is `k`-ECC for all large `k`, with one threshold for the whole class, iff it excludes some `K₂,ₜ` as a
minor** (`uniform_iff`, claimed in the comparator). A single `k ≥ 2` at which the whole class is
`k`-ECC already suffices (`uniform_tfae`), and `2` is best possible, since every graph is `1`-ECC.

* Necessity: `K₂,ₙ` with `n ≥ 4(k-1)²` is not `k`-ECC for `k ≥ 6` (`Outerplanar/Minor/ECCObstruction.lean`,
  from the lists of Kaul et al., arXiv:2207.04831, Lemma 11); for `k = 2, 3, 4, 5` the obstructions are
  `K₂,₄`, `K₂,₁₂`, `K₂,₂₆`, `K₂,₄₄`.
* Sufficiency, for weighted `k`-ECC: a graph without a `K₂,ₜ` minor has a tree decomposition in which
  the size of the bags and the number of bags containing a given pair are bounded in `t`
  (`Decomp/Main.lean`); such a decomposition gives weighted `k`-ECC for all large `k`
  (`wecc_of_treeDec`, `Cavity.lean`).

The threshold `dichK t` is an explicit polynomial, far from sharp (about `4·10⁵³` at `t = 4`), and
says nothing about small `k`. A result of the December 2026 AI research collaboration; credits and
related literature are in `provenance.md`.

### Classes closed under topological minors

The same holds for the larger family of classes closed under topological minors: **such a class is
`k`-ECC for all large `k`, with one threshold for the whole class, iff it excludes some `K₂,ₜ` as a
topological minor** (`topMinorClosed_iff`, `Outerplanar/Wecc/Dichotomy/Top/TopMinor.lean`; claimed in
the second comparator run, `comparator/thresholds.json`, with the thresholds below). Weighted `k`-ECC and a single `k ≥ 2` can be added as in the minor-closed case
(`topMinorClosed_tfae`). This covers, for example, all graphs of maximum degree at most `Δ`.

**The threshold is at most quadratic in `t`:** a graph without `K₂,ₜ` as a topological minor is weighted `k`-ECC
for every `k ≥ (2688000000·(t+1))²` (`wecc_of_not_isTopMinor`), about `2·10²⁰` at `t = 4`. The same
holds for ordinary minors (`wecc_of_not_isMinor`), where a better bound is given below.

**The exact order is `t² / log t`** (`threshold_top`, `Top/Sharp.lean`). *Upper bound:* a graph without `K₂,ₜ` as a
topological minor is weighted `k`-ECC if `k ≥ 10⁶⁰` and `k log k ≥ 4·10⁸·(t+1)²` (`wecc_of_not_isTopMinor_log`). The
argument is by Codex, in [LogTopological.md](Outerplanar/Wecc/LogTopological.md). The constant only serves the
order of growth; for moderate `t` the quadratic bound above is better. *Lower bound:* if `k ≥ 20` is divisible by four and `200 k log k ≤ t²`, some
graph without `K₂,ₜ` as a topological minor is not `k`-ECC (`exists_not_eccAt_of_log`, `Top/Ordered.lean`;
[TopologicalLowerBound.md](Outerplanar/Wecc/TopologicalLowerBound.md)). In the example every pair of
about `t/2` core vertices is joined by about `t/2` paths of length two. With equal lists the colourings
with a core of a single colour are too many, and suitable lists prevent them.

**For ordinary minors** only a linear lower bound is known: a threshold `K ≥ 1` valid for all graphs
without a `K₂,ₜ` minor has `t ≤ 2K + 2` (`le_threshold`, `Top/Lower.lean`). The example is the complete
multipartite graph `K₄,₂,…,₂` with an even number `k` of parts. It is not `k`-choosable
(Enomoto–Ohba–Ota–Sakamoto 2002), and its `2k + 2` vertices are too few for `K₂,ₜ` with `t ≥ 2k + 1`.

**The threshold for ordinary minors is linear:** a graph without a `K₂,ₜ` minor is weighted `k`-ECC for every
`k ≥ 10¹³·(t+1)` (`wecc_of_not_minor_linear`, `Top/Linear.lean`). With the lower bound above the threshold has
order `t` (`threshold_linear`). By the previous example no such bound holds for topological minors. The bound
was proposed by Codex; the proof is by Claude, in
[LinearThreshold.md](Outerplanar/Wecc/LinearThreshold.md). It turns the given lists into equal ones one colour
at a time. An earlier bound, for `k ≥ 10¹⁰·(t+1)·(1 + log(t+1))` (`wecc_of_not_minor_explicit`,
`Top/Minor.lean`; Codex, [ConnectedBoundary.md](Outerplanar/Wecc/ConnectedBoundary.md)), has a smaller
constant: about `1.3·10¹¹` at `t = 4`.

The proof of the quadratic bound averages out the vertices one at a time, in an order in which every vertex is cut off from the
later ones by at most `2t + 2` vertices, and controls finite differences of the logarithm of the
remaining density. The argument is by Codex, in
[QuadraticTopological.md](Outerplanar/Wecc/QuadraticTopological.md). The first proof of the
classification, also by Codex, is in
[TopologicalDichotomy.md](Outerplanar/Wecc/TopologicalDichotomy.md).

### Graphs with no `K₂,₄` minor

**Every graph with no `K₂,₄` minor is `k`-ECC, and weighted `k`-ECC, for every `k ≥ 7`** (`ecc_of_not_K24`,
`wecc_of_not_K24`, `Outerplanar/Wecc/VertexRemoval/K24/Theorem.lean`; claimed in the second comparator run). The
general bounds above give only astronomically large `k` at `t = 4`. The proof
([VertexRemoval.md](Outerplanar/Wecc/VertexRemoval.md)) is an induction with two parts, by Claude; the case
`k = 7` of the first part is by Codex ([VertexRemovalSeven.md](Outerplanar/Wecc/VertexRemovalSeven.md)):

* **Removing a vertex** (`wecc_of_removable`): weighted `k`-ECC passes to `G` from `G - z`, and from the graphs
  obtained by also identifying two non-adjacent neighbours of `z`, if `z` has degree at most 2 and `k ≥ 6`, or
  degree 3 and `k ≥ 7`. All but at most two pairs of neighbours of `z` must be adjacent, and in each
  other pair one of the two has at most two neighbours besides `z`.
* **A removable vertex exists** (`stuck_iso`): if every hanging block has been removed, the only graphs without a
  removable vertex are `K₅` and `K₃,₃`. This uses Menger's theorem and minimal separations.

The cases `3 ≤ k ≤ 6` are open in Lean; see [Open questions](#open-questions). For `k = 2` the statement
is false: two 4-cycles sharing a vertex have no `K₂,₄` minor and are not `2`-ECC.

### Smaller `k` for special graphs

Some families with no `K₂,₄` minor are done for fewer colours, all in the weighted form:

* In Lean: theta graphs (`wecc_theta`) and `K₃,₃` (`wecc_K33`), and also `K₂,₄` itself (`wecc_K24`), for `k ≥ 4`; and wheels with every rim
  edge replaced by a path, for `k ≥ 5` (`Outerplanar/Wecc/WheelSmall.lean`). The last one is not part of the default
  build, because its certificates take about 1.5 hours to check; the case `k ≥ 9` is in the build
  (`wecc_wheelStrips_of_nine`).
* On paper only, **not in Lean**: a proof of the whole theorem at `k = 6`
  ([VertexRemovalSix.md](Outerplanar/Wecc/VertexRemovalSix.md), by Codex). Claude checked its new steps and reran its
  finite checks, but it also uses the published classification of the 3-connected graphs without a `K₂,₄` minor and
  a list of earlier proofs, some of them unreviewed or only in local notes.
* On paper only, **neither reviewed nor in Lean**: wheels with any set of rim edges replaced by strips, `k ≥ 5`
  ([PartialWheels.md](Outerplanar/Wecc/PartialWheels.md)), and some small exceptional graphs, `k ≥ 4`
  ([StarStrips.md](Outerplanar/Wecc/StarStrips.md), [PlusCores.md](Outerplanar/Wecc/PlusCores.md), by Codex). No Lean
  theorem uses them.

## Open questions

* **No `K₂,₄` minor, `3 ≤ k ≤ 6`.** Numerical experiments suggest that `3` colours are enough, as for `K₂,₃`. At
  `k = 6` there is the paper proof just mentioned. The vertex-removal step is proved for degree 2 at `k = 6`, but not for degree 3.
* **The constants for `K₂,ₜ`.** The orders `t` and `t²/log t` are right, but the factors `10¹³` and `10⁶⁰` come from the proofs
  and are far from the lower bounds.
* **Grids.** `k = 3` at height four, `k = 3, 4` at height five, `3 ≤ k ≤ 5` at height six, and `3 ≤ k ≤ 6` from height seven
  on. No counterexample is known.

## Standard of proof

* No `sorry`, `admit`, or `native_decide` anywhere in `ListColoring/`, `Cacti/`,
  `NonPersistence/`, `ProductCounterexample/`, `Ladder/`, `Outerplanar/`, `TwoDegenerate/`, `Grid3/`
  or `GridGen/`,
  checked by CI.
  The one `sorry` in the repository is in `OpenProblems.lean`, which is a **separate
  `lean_lib`** for exactly that reason: nothing imports it, so no theorem can rest on an unproved
  statement. It is the paper's remark that `P₂ □ P₃` is not ECC at `2` — known, a corollary of
  Theorem 2, and not formalized. Both of §6's questions are now refuted there with proofs.
* Every headline result depends on exactly the three standard Lean axioms — `propext`,
  `Classical.choice`, `Quot.sound` — enforced by the comparator's `permitted_axioms`.
* Statements were checked by brute-force evaluation *before* being proved, which repeatedly caught
  indexing and orientation errors that would not have surfaced as type errors. See the
  "Specs verified numerically" section of `plan.md`. The sweeps that cost minutes of evaluation live in `Checks/`, a library that is not a default build target; CI builds it separately (`lake build Checks`).
* CI runs the real [leanprover/comparator](https://github.com/leanprover/comparator) against
  `comparator/Challenge.lean`, which claims **forty-five keystone theorems** — ten from the
  paper, three of the cactus classification, two of Zhang–Dong's non-persistence theorem, the
  clique-times-star refutation of Question 1, four
  ladder and height-three results, five maximum-degree results (the `⌈5.67Δ⌉` bound in two forms,
  subcubic graphs at `11`, maximum degree four at `16`, and the equality case), five on `K₂,ₙ`
  (`K₂,₂₆` not ECC at four, `K₂,₂₅` ECC at four, and the exact thresholds at list sizes three,
  four and five), two for `τ(K₂,ₙ) = O(√n)`, height-four grids at `k ≥ 4`, height-five grids at `k ≥ 5`, height-six grids at `k ≥ 6`, every grid at
  `k ≥ 7`, five on graphs built by pendant vertices and ears on edges (`k ≥ 4`, triangle-free and
  2-tree-seeded at `k = 3`, and the two polygon-dissection forms), two for outerplanar graphs at `k ≥ 3`, graphs with
  no `K₂,₃` minor at `k ≥ 3`, and the dichotomy for minor-closed classes — superseded statements are not claimed —
  and the definitions needed to state them — deliberately not the whole library, so that what is certified is legible.
  That checks three things an axiom audit cannot: that the statements really are the ones claimed,
  that only the permitted axioms are used, and that every proof replays through Lean's kernel
  from a `lean4export` export. (lean-eval's second, independent `nanoda` replay is not run: with
  the k = 3 certificate the export is close to 1 GB and a second sequential replay does not fit
  CI's six-hour limit.) It is CI-only — it builds three external tools.
* A **second comparator run** (`comparator/thresholds.json`, CI job `thresholds`) has its own challenge,
  `comparator/ChallengeThresholds.lean`, because the first one is close to a verifier's size limit. It claims
  ten theorems: the topological dichotomy, the linear and the `t log t` threshold for `K₂,ₜ` minors, the
  quadratic and the `t² / log t` threshold for topological minors, the two theorems on the exact order, that
  weighted `k`-ECC implies `k`-ECC, and the two theorems on graphs without a `K₂,₄` minor.
  Its config lists no `definition_names`, so all definitions behind these statements are compared in full.
* Every displayed statement in the companion book is an `example` discharged against the real
  theorem, so the prose cannot drift from the proofs. The five exceptions, whose proofs take hours of
  kernel evaluation, are marked in the text and checked by the comparator.

## Design decisions

The two that shaped everything else:

**Colorings are counted as a `Finset (V → ℕ)`, not via Mathlib's bundled `SimpleGraph.Coloring`.**
The bundled type has no `Fintype` instance at this revision, and it fixes a single color type for
the whole graph, which is exactly wrong when lists vary per vertex. `G.Coloring` survives only as a
bridge to `Colorable` / `chromaticNumber`.

**Kirov–Naimi does not need the chromatic polynomial.** The natural reading of the literature
suggests a dependency on deletion–contraction and Whitney's broken-cycle theorem, but the paper
needs the *number* of colorings, never the polynomial. Dropping that layer kept edge contraction —
absent from Mathlib — off the critical path. The polynomial is nevertheless built here, separately,
in `ListColoring/ChromaticPolynomial.lean` via the Whitney subset expansion, so that
`ecc_iff_listColorFunction_eq_eval` can say `P_ℓ(G,n) = P(G,n)` with a genuine polynomial on
the right. Likewise Kostochka–Sidorenko needs only a simplicial elimination ordering, so **Dirac's
theorem is not on its critical path** — though it is proved here anyway, as
`isChordal_iff_exists_cliqueTower`.

See `plan.md` for what mechanization turned up: hypotheses that proved load-bearing, hypotheses that
proved unnecessary, and the places where a naive formalization diverges from a correct informal
argument.
