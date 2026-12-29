import VersoManual
import Book.Papers
import ListColoring
import Cacti
import NonPersistence
import Ladder
import ProductCounterexample
import GridGen.PeelDegree
import GridGen.MaximumDegree
import GridGen.PolymerStability
import GridGen.Gauge.Seven.Assemble7
import TwoDegenerate.K2nSqrt.Monotonicity
import Outerplanar.Statements
import Outerplanar.Wecc.Dichotomy.Main
import Outerplanar.Wecc.Dichotomy.Top.Linear
import Outerplanar.Wecc.Dichotomy.Top.Sharp
import Outerplanar.Wecc.VertexRemoval.K24.Theorem

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open Book

set_option pp.rawOnError true
set_option maxHeartbeats 1000000

#doc (Manual) "Reading `Challenge.lean`" =>

%%%
tag := "readingchallenge"
%%%

Source:
[comparator/Challenge.lean](https://github.com/rkirov/enumerative-chromatic-choosability/blob/main/comparator/Challenge.lean),
[comparator/config.json](https://github.com/rkirov/enumerative-chromatic-choosability/blob/main/comparator/config.json),
[comparator/Submission.lean](https://github.com/rkirov/enumerative-chromatic-choosability/blob/main/comparator/Submission.lean).

Everything up to here has been exposition. This chapter is a guide to a single file, and the file is
the point: `comparator/Challenge.lean` is the *statement surface* of the development — what is
claimed, stated exactly as the library states it, with the proofs removed.

If you have read Part I, you can now read the first eight sections of that file top to bottom. They
are the eight chapters you have just read, in the same order. The later sections state results beyond
the paper, which have chapters of their own in Part II.

# What the file is for

The comparator is a checking harness. It takes two Lean modules — a *challenge* file containing
statements and a *submission* file containing proofs — and verifies that the submission proves
declarations with the same names and the same types, using only permitted axioms. `Challenge.lean`
is the first of those; the second is `Submission.lean`, which contains no mathematics at all:

> The comparator matches the placeholder statements of `Challenge.lean` against declarations of the
> same fully-qualified names in this module's environment. \[…\] importing the libraries is the whole
> submission — no re-export shim is needed, and none is wanted: a shim would put a second declaration
> between the comparator and the thing that was actually proved.

So `Challenge.lean` is a specification and `Submission.lean` is a list of imports. What sits between
them is the library, and this book.

Compiling `Challenge.lean` on its own is *expected* to report "declaration uses `sorry`". That is
not a defect; the file exists to state, not to prove.

# The claims

`config.json` lists what is claimed under the key `theorem_names`: forty-five theorems. The first
fifteen are displayed below with the library theorem that discharges each, in the file's own order. Of
these, the first ten are Kirov and Naimi's paper and what it quotes. The next three are the cactus
classification, which is not from the paper at all ({ref "cacti"}[Beyond the Paper: Cacti]). The next
two are not from the paper either, and are not this repository's: they are Zhang and Dong's answer
{citep zhangDongPersistence}[], in August 2026, to a question the paper itself left open.

The remaining thirty go beyond the paper, and are listed in a table after these.

*One: the chromatic polynomial evaluates to the colouring count* —
{ref "polynomial"}[the chromatic polynomial chapter].

```lean
open SimpleGraph in
example {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) :
    (G.chromaticPolynomial).eval (n : ℤ) = (G.colConst n : ℤ) :=
  eval_chromaticPolynomial G n
```

*Two: $`P_\ell(G,n) = P(G,n)` is enumerative chromatic-choosability at `n`* — {ref "lists"}[the
lists chapter].

```lean
open SimpleGraph in
example {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (n : ℕ) :
    G.ECCAt n ↔
      (G.listColorFunction n : ℤ) = (G.chromaticPolynomial).eval (n : ℤ) :=
  ecc_iff_listColorFunction_eq_eval n
```

*Three and four: $`K_{n,n^n}` is `n`-colourable but not `n`-choosable* — the Erdős–Rubin–Taylor
separation {citep erdosRubinTaylor}[], again {ref "lists"}[the lists chapter]. The two are claimed
together because either alone would miss the point, which is the gap between them.

```lean
open SimpleGraph SimpleGraph.ERT in
example (n : ℕ) : ¬ (K n).Choosable n := not_choosable n
```

```lean
open SimpleGraph SimpleGraph.ERT in
example (n : ℕ) (hn : 2 ≤ n) : (K n).Colorable n := colorable n hn
```

*Five: the paper's §5 separation* — for every `k ≥ 2`, a graph that is `k`-choosable but not
enumeratively chromatic-choosable at `k`. The smallest instance is in {ref "lists"}[the lists
chapter]; the construction is {ref "notchoosable"}[a Part II chapter].

```lean
open SimpleGraph in
example {k : ℕ} (hk : 2 ≤ k) :
    ∃ (V : Type) (iF : Fintype V) (iD : DecidableEq V) (G : SimpleGraph V)
      (iA : DecidableRel G.Adj), @Choosable V iF iD G iA k ∧ ¬ @ECCAt V iF iD G iA k :=
  KN5.exists_choosable_not_ecc_of_two_le hk
```

*Six: Kostochka–Sidorenko* — {ref "chordal"}[the chordal chapter]. Dirac's theorem {citep dirac}[]
— chordal ⟺ a simplicial elimination ordering, the reason this claim can say "chordal" — is
proved in the library and displayed in that chapter, but it is scaffolding for a statement rather
than a list-colouring result, so it is not claimed.

```lean
open SimpleGraph in
example {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsChordal) (n : ℕ) :
    G.ECCAt n :=
  ecc_of_isChordal G hG n
```

*Seven: Theorem 1 of Kirov–Naimi* {citep kirovNaimi}[] — {ref "theorem1"}[the cycles chapter].
Stated on Mathlib's `SimpleGraph.cycleGraph`, so the claim involves no graph construction of this
development; the form on the development's own `closePath`, which the proof machinery runs on, is
{name ListColoring.ecc_closePath_of_two_le}`ecc_closePath_of_two_le`.

```lean
open SimpleGraph in
example {n m : ℕ} (hn : 3 ≤ n) : (cycleGraph n).ECCAt (m + 2) :=
  ecc_cycleGraph_of_three_le hn
```

*Eight: Rubin's theorem* {citep erdosRubinTaylor}[] —
{ref "twochoosable"}[the `2`-choosability chapter]. Like Theorem 1, it is claimed on Mathlib's
graphs: a single vertex is `⊥` on `Fin 1`, a cycle is `cycleGraph n`, and $`\theta_{2,2,2m}` is
`thetaGraph m`, the cycle $`C_{2m+2}` with one extra vertex joined to `0` and `2`. The forms on
the development's own path-built models are {name ListColoring.rubinTheorem}`rubinTheorem` and
{name ListColoring.ecc_two_iff}`ecc_two_iff` in the library, and the claimed statements are proved
from them by transporting `CoreIs` along the isomorphisms of the cores.

```lean
open SimpleGraph in
example {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) :
    G.Choosable 2 ↔
      CoreIsVertex G ∨ CoreIsEvenCycle G ∨ CoreIsTheta G :=
  rubinTheorem G hconn
```

*Nine: Theorem 2 of Kirov–Naimi* — {ref "twoecc"}[the enumerative chromatic-choosability at `2`
chapter]. It carries no hypothesis beyond connectivity.

```lean
open SimpleGraph in
example {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) :
    G.ECCAt 2 ↔
      CoreIsVertex G ∨ CoreIsCycle G ∨ CoreIsK23 G ∨
        HasOddCycle G :=
  ecc_two_iff G hconn
```

*Ten: Donner's theorem* {citep donner}[] — {ref "threshold"}[the threshold chapter].

```lean
open SimpleGraph in
example {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ N, ∀ k, N ≤ k → G.ECCAt k :=
  exists_ecc_forall_ge G
```

*Eleven: every cactus is enumeratively chromatic-choosable at every list size above two* —
{ref "cacti"}[the cacti chapter]. The library proves the `k = 3` and `k ≥ 4` halves separately,
by different invariants; the surface claims their union.

```lean
open SimpleGraph ListColoring in
example {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 3 ≤ k) (hG : IsCactus G) :
    G.ECCAt k :=
  isCactus_ecc_of_three_le G hk hG
```

*Twelve: the cactus classification at `2`* — a cactus is enumeratively chromatic-choosable at `2`
exactly when it has at most one cycle or contains an odd cycle. The odd cycle is the same
predicate claim nine is stated with.

```lean
open SimpleGraph ListColoring in
example {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsCactus G) :
    G.ECCAt 2 ↔ HasAtMostOneCycle G ∨ SimpleGraph.HasOddCycle G :=
  isCactus_ecc_two_iff G hG
```

*Thirteen: the whole spectrum of a cactus* — the two above, and the observation that below `2` the
property is vacuous.

```lean
open SimpleGraph ListColoring in
example {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsCactus G) :
    G.ECC ↔ HasAtMostOneCycle G ∨ SimpleGraph.HasOddCycle G :=
  isCactus_ecc_iff G hG
```

*Fourteen: equality does not persist* — for every `k ≥ 3` and every bound, a graph larger than
that bound which is `k`-colourable and enumeratively chromatic-choosable at `k`, and not at
`k + 1`. Unboundedly many vertices, so infinitely many graphs.

```lean
open SimpleGraph in
example (k : ℕ) (hk : 3 ≤ k) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      N < Fintype.card V ∧ G.Colorable k ∧ G.ECCAt k ∧ ¬ G.ECCAt (k + 1) :=
  ZhangDong.exists_ecc_not_ecc_succ k hk N
```

*Fifteen: the paper's own Question 2, answered* — Kirov and Naimi ask, in their §6, whether an
`n`-colourable `n`-monophilic graph must be `(n+1)`-monophilic. `ZhangDong.Persistence` is that
question stated as a proposition, and claim fourteen refutes it.

```lean
example : ¬ ZhangDong.Persistence :=
  ZhangDong.not_persistence
```

*Sixteen to forty-five.* These are explained in three chapters of Part II, where most of them are
displayed.

:::table +header (align := left)
*
  * Claims
  * What they say
  * Chapter
*
  * 16, 17
  * {name ListColoring.ecc_boxProd_pathG_one}`ecc_boxProd_pathG_one`, {name ListColoring.colConst_boxProd_pathG_one}`colConst_boxProd_pathG_one`: ladders at `k ≥ 3`, and their count for equal lists
  * {ref "grids"}[Grids]
*
  * 18, 19
  * `colConst_boxProd_pathG_two`, `ecc_boxProd_pathG_two_of_three`: the same for grids of height three
  * {ref "grids"}[Grids]
*
  * 20 to 24
  * {name SimpleGraph.eccAt_of_maxDegree_bound}`eccAt_of_maxDegree_bound` and four more: bounded degree, with the case of equality
  * {ref "maxdegree"}[Bounded Degree]
*
  * 25 to 31
  * {name SimpleGraph.TwoDegenerate.completeBipartite_two_eccAt_three_iff}`completeBipartite_two_eccAt_three_iff` and six more: $`K_{2,n}` at three, four and five colours, and for `n ≤ k²` from `k = 300` on
  * {ref "minors"}[Excluding K₂,ₜ]
*
  * 32 to 34
  * `ecc_boxProd_pathG_three`, `ecc_boxProd_pathG_four`, `ecc_boxProd_pathG_five`: grids of heights four, five and six
  * {ref "grids"}[Grids]
*
  * 35
  * {name ListColoring.ecc_boxProd_pathG_of_seven}`ecc_boxProd_pathG_of_seven`: every grid at `k ≥ 7`
  * {ref "grids"}[Grids]
*
  * 36
  * {name ProductCounterexample.not_productQuestion}`not_productQuestion`: the paper's Question 1 has the answer no
  * {ref "grids"}[Grids]
*
  * 37 to 41
  * {name Outerplanar.ecc_of_earBuilt_of_four_le}`ecc_of_earBuilt_of_four_le` and four more: graphs built by ears, at `k ≥ 4`, and at `k = 3` under conditions on triangles
  * {ref "minors"}[Excluding K₂,ₜ]
*
  * 42 to 44
  * `Full.ecc_three_of_isDissection_full`, `ecc_of_blocks_of_three_le`, `ecc_of_not_K23`: outerplanar graphs, and all graphs with no $`K_{2,3}` minor, at `k ≥ 3`
  * {ref "minors"}[Excluding K₂,ₜ]
*
  * 45
  * {name Outerplanar.Wecc.Dichotomy.uniform_iff}`uniform_iff`: which minor-closed classes have a uniform list size
  * {ref "minors"}[Excluding K₂,ₜ]
:::

The names not set as links belong to the theorems whose proofs are too long to check while building
this book. The comparator does check them.

# The second file

There is a second challenge file,
[comparator/ChallengeThresholds.lean](https://github.com/rkirov/enumerative-chromatic-choosability/blob/main/comparator/ChallengeThresholds.lean),
with its own configuration
[comparator/thresholds.json](https://github.com/rkirov/enumerative-chromatic-choosability/blob/main/comparator/thresholds.json),
because the first one had grown long enough. It can be read on its own: it repeats the vocabulary and
claims ten theorems, all explained in {ref "minors"}[Excluding K₂,ₜ].

* {name Outerplanar.Wecc.WECC.eccAt}`WECC.eccAt`: the weighted property implies the plain one.
* {name Outerplanar.Wecc.Dichotomy.topMinorClosed_iff}`topMinorClosed_iff`: which classes closed under
  topological minors have a uniform list size.
* {name Outerplanar.Wecc.Dichotomy.wecc_of_not_isTopMinor}`wecc_of_not_isTopMinor`,
  {name Outerplanar.Wecc.Dichotomy.wecc_of_not_isTopMinor_log}`wecc_of_not_isTopMinor_log` and
  {name Outerplanar.Wecc.Dichotomy.threshold_top}`threshold_top`: the list size when $`K_{2,t}` is
  excluded as a topological minor.
* {name Outerplanar.Wecc.Dichotomy.wecc_of_not_minor_linear}`wecc_of_not_minor_linear`,
  {name Outerplanar.Wecc.Dichotomy.wecc_of_not_minor_explicit}`wecc_of_not_minor_explicit` and
  {name Outerplanar.Wecc.Dichotomy.threshold_linear}`threshold_linear`: the same for ordinary minors.
* {name Outerplanar.Wecc.VertexRemoval.K24.wecc_of_not_K24}`wecc_of_not_K24` and
  {name Outerplanar.Wecc.VertexRemoval.K24.ecc_of_not_K24}`ecc_of_not_K24`: graphs with no $`K_{2,4}`
  minor, from seven colours on.

# The sections

```
### 1. Colouring a graph
### 2. The chromatic polynomial
### 3. Lists instead of a palette
### 4. Chordal graphs and Kostochka–Sidorenko
### 5. Theorem 1: every cycle is enumeratively chromatic-choosable at `n`
### 6. 2-choosability: Rubin's theorem
### 7. Enumerative chromatic-choosability at `2`: Theorem 2
### 8. Every graph, eventually
### 9. Cacti
### 10. Non-persistence
### 11, 12. Ladders and height-three grids
### 13, 14. Bounded degree
### 15, 16. The complete bipartite graphs `K₂,ₙ`
### 17 to 20. Grids of heights four to six, and every grid
### 21. A clique times a star: Question 1 is false
### 22. Outerplanar graphs, and graphs with no `K₂,₃` minor
### 23. Minor-closed classes
```

:::table +header (align := left)
*
  * Section of `Challenge.lean`
  * Chapter
  * Claims
*
  * §1 Colouring a graph
  * {ref "colouring"}[Colouring a Graph]
  * none — vocabulary only
*
  * §2 The chromatic polynomial
  * {ref "polynomial"}[The Chromatic Polynomial]
  * 1
*
  * §3 Lists instead of a palette
  * {ref "lists"}[Lists Instead of a Palette], {ref "notchoosable"}[Colorable but Not Choosable]
  * 2, 3, 4, 5
*
  * §4 Chordal graphs
  * {ref "chordal"}[First Answers: Chordal Graphs]
  * 6
*
  * §5 Theorem 1
  * {ref "theorem1"}[Theorem 1: Cycles]
  * 7
*
  * §6 Rubin's theorem
  * {ref "twochoosable"}[Which Graphs Are 2-Choosable?]
  * 8
*
  * §7 Theorem 2
  * {ref "twoecc"}[Which Graphs Are Enumeratively Chromatic-Choosable at 2?]
  * 9
*
  * §8 Every graph, eventually
  * {ref "threshold"}[Every Graph, Eventually]
  * 10
*
  * §9 Cacti
  * {ref "cacti"}[Beyond the Paper: Cacti]
  * 11, 12, 13
*
  * §10 Non-persistence
  * no chapter; the source is arXiv:2608.19773 and the Lean is `NonPersistence/`
  * 14, 15
*
  * §§11–12, 17–21 Grids and products
  * {ref "grids"}[Beyond the Paper: Grids]
  * 16 to 19, 32 to 36
*
  * §§13–14 Bounded degree
  * {ref "maxdegree"}[Beyond the Paper: Bounded Degree]
  * 20 to 24
*
  * §§15–16, 22–23 $`K_{2,n}` and minors
  * {ref "minors"}[Beyond the Paper: Excluding K₂,ₜ]
  * 25 to 31, 37 to 45
:::

One section carries no claim: §1 defines the vocabulary every later statement is written in —
`col`, `colConst`, `IsProperColoring` — and claims nothing about it. The machinery behind
Theorem 1 — the nesting lemma for a bridge, the strict monotonicity of the count on a path, the
two parts of Lemma 3 — has no section at all; {ref "paths"}[Paths], {ref "swapping"}[Swapping]
and {ref "cycles"}[Cycles] in Part II are where it lives.

# Conventions

*Every definition carries its real body.* Every theorem has `sorry` for a proof — that is what
makes it a challenge file rather than a library. Definitions, by contrast, are given in full, down
to the tactic-proved `symm` and `loopless` fields of the two pendant attachments and the adjacency
matches (`addPendantAdj`, `addPendantPairAdj`) they are built on, so the file reads as a complete
specification; the comparator never inspects the body of a listed definition, so nothing is given
away. Only three decidability instances are `sorry`, and a `Decidable` instance is a subsingleton:
which one is used cannot change any count.

*`config.json` names what is claimed.* Two lists. `theorem_names` is the forty-five above.
`definition_names` lists definitions that the comparator matches by name and type only. Every other
constant reachable from the statements — the ear construction, the block decomposition and the notion
of a minor among them — has to be identical in the challenge and in the library, body and all. For the
listed ones the reader compares the bodies, which is why the file gives them in full. The second file
lists none, so there everything is compared.

*Instances are in the list because the surface needs them.* A count of colourings needs decidable
adjacency, and Mathlib does not supply it for every graph in the statements. The six listed instances
are for complete bipartite graphs (two, one of them for `K n`), for the pendant pair and the theta
graph, for paths, and for Cartesian products.

*Two declarations appear without being listed*, because a *body* rather than a statement needs them:
the decidability of `IsProperColoring`, so that `colorings` can be written as a `Finset.filter`, and
the decidability of adjacency in `fromEdgeSet`, so that `compCount` can count components.

*Permitted axioms.* `config.json` also fixes `permitted_axioms` to Lean's three standard ones —
`propext`, `Quot.sound` and `Classical.choice`. In particular `sorryAx` is not among them, which is
what rules out an incomplete proof on the submission side.

# Where Lean fought the teaching order

Two places, both worth noticing because they are the only ones.

`ListAssignment` and `constList` are declared in §1, although conceptually they belong to §3. The
reason is that `col` is defined on a list assignment and the palette count `colConst` is its special
case — so the general notion has to exist before the special one can be named, even though the book
introduces them the other way round.

The chromatic polynomial sits at §2, before lists are introduced, which pulls `compCount` and the
`fromEdgeSet` decidability instance forward with it. That is the order the definitions force: §3's
reformulation of enumerative chromatic-choosability as $`P_\ell = P` mentions the polynomial.

Neither is a distortion of the story. But they are a reminder that a Lean file is a dependency order
first and a narrative second, and that the two coincide less often than one would like.

# What is in the library and not in the file

A great deal. The two files claim fifty-five theorems; the library proves many hundreds. Everything
discussed in this book that is not claimed — Kirov and Naimi's Lemmas 1 through 6, the three regimes,
the explicit threshold $`n > 2^{|E|}`, the counts $`A_k` and $`B_k` and their closed forms,
Dirac's theorem and Dirac's lemma, Theorem 1 on the development's own `closePath`, Rubin's easy
direction family by family, the classification of `2`-choosable generalized theta graphs at every
arity, the dumbbell, the six cases of Rubin's steps 5 and 6, the witness assignments for the theta
graphs — is in the library.

Of the first ten claims, two pin down what the subject is, five are the four named theorems of the
literature the development stands on — the Erdős–Rubin–Taylor separation being one result in two
statements — and three are the results the paper's abstract advertises. Fourteen and fifteen are
Zhang and Dong's. Most of the others were proved in the course of this project, with the exceptions
that the chapters name. A theorem that has been superseded by a stronger one is not claimed any more.
Reading the files is reading those statements and the vocabulary they need. Reading this book is
everything else.
