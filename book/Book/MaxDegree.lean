import VersoManual
import Book.Papers
import GridGen.PeelDegree
import GridGen.MaximumDegree
import GridGen.PolymerStability

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open Book

set_option pp.rawOnError true
set_option maxHeartbeats 1000000

#doc (Manual) "Beyond the Paper: Bounded Degree" =>

%%%
tag := "maxdegree"
%%%

Source: `PolymerCertificate.lean`, `MaximumDegree.lean`, `PeelDegree.lean` and
`PolymerStability.lean` in
[`GridGen/`](https://github.com/rkirov/enumerative-chromatic-choosability/tree/main/GridGen), whose
README has the full argument and the table of certificates.

{ref "threshold"}[Every Graph, Eventually] proved that a given graph is enumeratively
chromatic-choosable at every large enough list size, where "large enough" depends on the number of
edges. That is a statement about one graph at a time. For an infinite family — all grids, all cubic
graphs — it says nothing, because the bound runs off to infinity with the size of the graph.

This chapter and the two after it are about *uniform* statements: one list size that serves a whole
infinite family. They are results of the 2026 research collaboration on this repository, not of Kirov
and Naimi's paper, and `provenance.md` records who contributed what. From here on `k` is the list
size, and *`k`-ECC* is short for "enumeratively chromatic-choosable at `k`".

# The theorem

The first uniform statement needs only a bound on the degrees. Every finite graph of maximum degree
$`\Delta` is `k`-ECC as soon as $`k \ge 5.67\,\Delta`, however many vertices it has:

```lean
open SimpleGraph in
example {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 567 * G.maxDegree ≤ 100 * k) : G.ECCAt k :=
  eccAt_of_maxDegree_bound G hk
```

The hypothesis is written with integers so that it is exact. For small degrees a more careful form of
the same argument does better. Subcubic graphs are done from eleven colours and graphs of maximum
degree four from sixteen, where the bound above would ask for eighteen and twenty-three:

```lean
open SimpleGraph in
example {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 3) {k : ℕ} (hk : 11 ≤ k) : G.ECCAt k :=
  eccAt_of_degree_le_three_eleven G hdeg hk
```

```lean
open SimpleGraph in
example {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 4) {k : ℕ} (hk : 16 ≤ k) : G.ECCAt k :=
  eccAt_of_degree_le_four_sixteen G hdeg hk
```

# When equality holds

Being `k`-ECC says that equal lists are *a* minimum. Under the uniform bound they are the only one.
On a connected graph, an assignment of `k`-element lists attains the minimum exactly when all its
lists are the same:

```lean
open SimpleGraph in
example {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {D k : ℕ} (hdeg : ∀ v, G.degree v ≤ D) (hk : 567 * D ≤ 100 * k) (hG : G.Connected)
    {L : ListAssignment V} (hL : IsNListAssignment L k) :
    G.col L = G.colConst k ↔ ∃ s : Finset ℕ, ∀ v, L v = s :=
  col_eq_colConst_iff_constant_of_degree_bound G hdeg hk hG hL
```

This fails for small lists: {ref "findings"}[the findings chapter] mentions the 72 non-constant
assignments of two-element lists on the four-cycle that also reach the minimum. Uniqueness is proved
here only under the uniform bound, not for the sharper thresholds `11` and `16`.

# How the proof goes

The eventual-agreement theorem compared two subset expansions term by term and paid for the
exponentially many terms with an exponential threshold. The proof here starts from the same expansion
and organizes it better.

*Group by components.* A set of edges splits the vertices into connected blocks. Collecting the terms
of Whitney's expansion with the same blocks writes the count as a sum over partitions of the vertex
set, in which a block $`S` carries a signed number that depends only on the graph and a factor that
depends only on how many colours the lists on $`S` have in common.

*Interpolate.* If the lists on $`S` have $`k - d(S)` colours in common, replace that factor by
$`k - t\,d(S)` for $`t` between `0` and `1`. At $`t = 0` the sum is the count for equal lists, at
$`t = 1` it is the count for the given lists. It is enough that the sum does not decrease with $`t`.

*Control the signs.* The signed number attached to a block has the sign of $`(-1)^{|S|-1}`, and its
size is at most the number of spanning trees of the block. So an edge always helps, and only blocks
with an odd number of vertices, at least three, can hurt the derivative. Each of these is charged to
the edges of its spanning trees.

*Count trees.* In a graph of maximum degree $`\Delta` the number of trees of a given size through a
vertex is bounded by a branching count in $`\Delta`. When $`k` is a large enough multiple of
$`\Delta`, the edges win.

All the numbers enter through one short certificate, a triple of rational numbers satisfying three
inequalities; the library proves the implication once and checks the certificate for each instance.
The two sharper thresholds use the remark that the argument only ever deletes a vertex that has
already lost a neighbour, which lowers the effective degree by one.

# What was known

The ingredients are mostly not new. The bound on real chromatic roots by Dong and Koh
{citep dongKoh}[] has the same constants, and the positivity half of the proof should be credited to
them. The interpolation, and the idea of charging blocks to the edges of their trees, are in Zhang and
Dong's paper {citep zhangDongDegree}[], which proves the theorem for $`k \ge 23.41\,\Delta`; the tree
inequality goes back to Wang, Qian and Yan {citep wangQianYan}[]. What is added here is that Dong and
Koh's constants survive the passage from positivity to the comparison with arbitrary lists.

Degree is a blunt instrument, though. A grid has maximum degree four, so this chapter gives sixteen
colours for every grid; {ref "grids"}[the next chapter] brings that down to seven. And a star has
unbounded degree and is `k`-ECC for every `k`. {ref "minors"}[The chapter after it] asks what the
right parameter is.
