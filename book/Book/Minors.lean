import VersoManual
import Book.Papers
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

#doc (Manual) "Beyond the Paper: Excluding K₂,ₜ" =>

%%%
tag := "minors"
file := "Beyond-the-Paper___-Excluding-K2t"
%%%

Source: [`TwoDegenerate/`](https://github.com/rkirov/enumerative-chromatic-choosability/tree/main/TwoDegenerate)
for the graphs $`K_{2,n}`, and
[`Outerplanar/`](https://github.com/rkirov/enumerative-chromatic-choosability/tree/main/Outerplanar)
for everything else; the results for all $`t` and for $`K_{2,4}` are in its folder `Wecc/`.

Which classes of graphs are enumeratively chromatic-choosable from one list size on? Bounded degree is
enough ({ref "maxdegree"}[Bounded Degree]), but it is not necessary: chordal graphs have the property
at every list size and may have any degree. This chapter gives the answer for classes closed under
taking minors. A single family of graphs is responsible for every failure.

# The graphs that go wrong

The complete bipartite graph $`K_{2,n}` has two *hubs* and `n` further vertices, each adjacent to both
hubs and to nothing else. Once the hubs have colours `a` and `b`, each of the others chooses freely
from what is left of its list. With equal lists that makes $`k - 1` choices if $`a = b` and $`k - 2`
otherwise. When `n` is large almost all colourings therefore have $`a = b`, and there are about
$`k(k-1)^n` of them.

Now give the hubs lists with only $`k - 2` colours in common, say $`p, p'` private to the first hub and
$`q, q'` private to the second. Give each of the `n` vertices the common colours, one of $`p, p'` and
one of $`q, q'`, and use the four combinations equally often. There are now only $`k - 2` ways for the
hubs to agree. In exchange there are four ways to give both hubs private colours. For each of these, a
quarter of the `n` vertices keep all their colours, a half lose one and a quarter lose two, and the
number of continuations is

$$`\bigl(k\,(k-1)^2\,(k-2)\bigr)^{n/4} = (k-1)^n \Bigl(1 - \frac{1}{(k-1)^2}\Bigr)^{n/4}.`

Two terms $`(k-1)^n` have been traded for four of these. That is a loss as soon as the last factor is
below one half, which happens when `n` is about $`4 \log 2 \cdot (k-1)^2`.

This family of lists is from Kaul et al. {citep kaulAbove}[], and it is essentially the worst there is.
For small lists the thresholds are exact:

```lean
open SimpleGraph SimpleGraph.TwoDegenerate in
example (n : ℕ) : (completeBipartiteGraph (Fin 2) (Fin n)).ECCAt 3 ↔ n ≤ 11 :=
  completeBipartite_two_eccAt_three_iff n
```

```lean
open SimpleGraph SimpleGraph.TwoDegenerate in
example (n : ℕ) : (completeBipartiteGraph (Fin 2) (Fin n)).ECCAt 4 ↔ n ≤ 25 :=
  completeBipartite_two_eccAt_four_iff n
```

```lean
open SimpleGraph SimpleGraph.TwoDegenerate in
example (n : ℕ) : (completeBipartiteGraph (Fin 2) (Fin n)).ECCAt 5 ↔ n ≤ 43 :=
  completeBipartite_two_eccAt_five_iff n
```

Kaul et al. had proved all of this except for $`K_{2,11}` with three colours and for $`K_{2,25}` and
$`K_{2,26}` with four. For larger `k` the first failure is where the computation above puts it, up to
a bounded error:

```lean
open SimpleGraph SimpleGraph.TwoDegenerate in
example {k : ℕ} (hk : 6 ≤ k) :
    ∃ N : ℕ, 4 * Real.log 2 * ((k : ℝ) - 1) ^ 2 - 7 < N ∧
      (N : ℝ) < 4 * Real.log 2 * ((k : ℝ) - 1) ^ 2 + 8 ∧
      ∀ n, (completeBipartiteGraph (Fin 2) (Fin n)).ECCAt k ↔ n < N :=
  completeBipartite_two_eccAt_window hk
```

So the list size needed for $`K_{2,n}` grows like $`\sqrt n`, as Kaul et al. had conjectured
{citep kaulThreshold}[]. In particular no single `k` serves all the graphs $`K_{2,n}`, although they are
planar, and although every subgraph of one of them has a vertex of degree at most two.

# Minors

A *minor* of a graph is what can be obtained by deleting vertices and edges and contracting edges. The
development uses the equivalent description by *branch sets*: disjoint connected sets of vertices of
`G`, one for each vertex of `H`, with an edge of `G` between two of them whenever the vertices of `H`
are adjacent.

```lean
open SimpleGraph in
example {V W : Type} (H : SimpleGraph W) (G : SimpleGraph V) :
    Outerplanar.IsMinor H G ↔
      ∃ B : W → Set V, (∀ w, (B w).Nonempty) ∧ (∀ w w', w ≠ w' → ∀ x ∈ B w, x ∉ B w') ∧
        (∀ w, ∀ x ∈ B w, ∀ y ∈ B w, ∃ p : G.Walk x y, ∀ z ∈ p.support, z ∈ B w) ∧
        ∀ w w', H.Adj w w' → ∃ x ∈ B w, ∃ y ∈ B w', G.Adj x y := Iff.rfl
```

A class of graphs is *minor-closed* if it contains the minors of its members. Forests, planar graphs
and graphs of bounded tree-width are examples. If a minor-closed class contains graphs with a
$`K_{2,t}` minor for every $`t`, then it contains every $`K_{2,t}`, and by the previous section it has
no uniform list size. The theorem is that nothing else can go wrong:

```lean
open SimpleGraph Outerplanar in
example {C : ∀ {V : Type}, SimpleGraph V → Prop} (hc : FiniteMinorClosed C) :
    (∃ k₀, ∀ k ≥ k₀, ClassECCAt C k) ↔
      ∃ t : ℕ, ∀ {V : Type} [Fintype V] {G : SimpleGraph V}, C G →
        ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G :=
  Wecc.Dichotomy.uniform_iff hc
```

`ClassECCAt C k` says that every finite graph in the class `C` is `k`-ECC. So a minor-closed class is
`k`-ECC for all large `k`, with one threshold for the whole class, exactly when it excludes some
$`K_{2,t}`. Planar graphs are not such a class. Outerplanar graphs are.

The same is true for *topological* minors, where `H` must appear as a subdivision: its vertices are
vertices of `G`, and its edges are paths that meet only at their ends.

```lean
open SimpleGraph Outerplanar Outerplanar.Wecc.Dichotomy in
example {C : ∀ {V : Type}, SimpleGraph V → Prop} (hc : TopMinorClosed C) :
    (∃ k₀, ∀ k ≥ k₀, ClassECCAt C k) ↔
      ∃ t : ℕ, ∀ {V : Type} [Fintype V] {G : SimpleGraph V}, C G →
        ¬ IsTopMinor (completeBipartiteGraph (Fin 2) (Fin t)) G :=
  topMinorClosed_iff hc
```

This is the more general theorem, since there are more classes closed under topological minors. The
graphs of maximum degree at most $`\Delta` are one, so it contains the qualitative part of
{ref "maxdegree"}[Bounded Degree].

# How many colours

How large must `k` be for graphs without a $`K_{2,t}` minor? The right order is $`t`:

```lean
open SimpleGraph Outerplanar Outerplanar.Wecc.Dichotomy in
example (t : ℕ) :
    (∀ k ≥ 10 ^ 13 * (t + 1), ClassECCAt
      (fun G => ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G) k) ∧
    ∀ K ≥ 1, (∀ k ≥ K, ClassECCAt
      (fun G => ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G) k) → t ≤ 2 * K + 2 :=
  threshold_linear t
```

The first half says that $`10^{13}(t+1)` colours are enough, the second that fewer than about
$`t/2` are not. For topological minors the order is a different one:

```lean
open SimpleGraph Outerplanar Outerplanar.Wecc.Dichotomy in
example {t : ℕ} (ht : 2 ≤ t) :
    (∀ k : ℕ, 10 ^ 60 * (t : ℝ) ^ 2 / Real.log t ≤ k → ClassECCAt
      (fun G => ¬ IsTopMinor (completeBipartiteGraph (Fin 2) (Fin t)) G) k) ∧
    ∀ K ≥ 1, (∀ k ≥ K, ClassECCAt
      (fun G => ¬ IsTopMinor (completeBipartiteGraph (Fin 2) (Fin t)) G) k) →
        (t : ℝ) ^ 2 / (13000 * Real.log t) ≤ K :=
  threshold_top ht
```

The constants $`10^{13}` and $`10^{60}` are what the proofs give, and are certainly far from the truth.
For the smallest values of $`t` one can do much better, and that is the subject of the rest of the
chapter.

# Excluding K₂,₃: outerplanar graphs

A graph is outerplanar if it can be drawn in the plane without crossings and with all vertices on the
outer face. By a theorem of Chartrand and Harary these are the graphs with neither $`K_4` nor
$`K_{2,3}` as a minor. For them, and more generally whenever $`K_{2,3}` is excluded, three colours are
enough:

```lean
open SimpleGraph Outerplanar in
example : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ},
    3 ≤ k → ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin 3)) G → G.ECCAt k
```

*This block is only a statement*, like the four in {ref "grids"}[the chapter on grids], and for the same
reason. The theorem is `Outerplanar.ecc_of_not_K23`. Its proof for three colours rests on about 8,700
finite certificates, and checking them takes over an hour; the comparator does that. The bound `3` is
best possible, because two four-cycles sharing a vertex are not `2`-ECC, by Theorem 2 of Kirov and
Naimi.

From four colours on there is a short proof, and it can be displayed. Build a graph from nothing by two
operations: add a vertex with at most one neighbour among the earlier ones, or add an *ear*, a path of
new vertices whose ends are joined to the two ends of an existing edge. All outerplanar graphs arise in
this way. (That sentence is not formalized, because Mathlib has no planarity; the theorem about excluded
minors above does not need it.)

```lean
open SimpleGraph Outerplanar in
example {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 4 ≤ k) (h : EarBuilt G 1 Finset.univ) : G.ECCAt k :=
  ecc_of_earBuilt_of_four_le G hk h
```

That the ear sits on an *edge* is essential. Ears on two non-adjacent vertices would produce every
$`K_{2,n}`.

The induction follows the pattern of {ref "cacti"}[the chapter on cacti]. There the pieces of the graph
met in a single vertex, and what was carried along was a lower bound for the number of colourings with
a given colour at that vertex. Here they meet in an edge, and the bound is for the number of colourings
with given colours at both ends. It says that these numbers, as a matrix, are at least a product of a
function of one colour and a function of the other. With three colours that is no longer true, and the
long proof replaces it by a condition with four different states.

# Excluding K₂,₄: removing one vertex

For the next graph the theorem starts at seven colours:

```lean
open SimpleGraph Outerplanar in
example {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} (hk : 7 ≤ k)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin 4)) G) : G.ECCAt k :=
  Wecc.VertexRemoval.K24.ecc_of_not_K24 hk G h
```

The proof is an induction on the number of vertices: find a vertex `z` that can be removed, and
compare `G` with smaller graphs. It is worth following, because it shows why the statement has to be
strengthened first.

*Weights.* Fix colours for all vertices except `z`. The number of colours left for `z` depends on the
colours of its neighbours. So removing `z` does not leave a plain counting problem for `G - z`, but one
in which every colouring has a weight. The induction is therefore about weighted colourings. Give each
colour `c` at each vertex `v` a positive weight, let a colouring count with the product of its weights,
and ask that the total be at least the number of `k`-colourings times the product over the vertices of
the *geometric means* of the weights:

```lean
open SimpleGraph Outerplanar Outerplanar.Wecc in
example {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] (k : ℕ) :
    WECC H k ↔
      ∀ L : W → Finset ℕ, (∀ v, (L v).card = k) →
        ∀ ω : W → ℕ → ℝ, (∀ v, ∀ c ∈ L v, 0 < ω v c) →
          (H.colConst k : ℝ) * ∏ v, gmean (L v) (ω v)
            ≤ ∑ f ∈ H.colorings L, ∏ v, ω v (f v) := Iff.rfl
```

With all weights equal to `1` this is `k`-ECC. The weighted property is really stronger, and it is what
the theorem proves:

```lean
open SimpleGraph Outerplanar Outerplanar.Wecc in
example {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj] {k : ℕ}
    (h : WECC H k) : H.ECCAt k := h.eccAt
```

```lean
open SimpleGraph Outerplanar Outerplanar.Wecc in
example {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} (hk : 7 ≤ k)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin 4)) G) : WECC G k :=
  VertexRemoval.K24.wecc_of_not_K24 hk G h
```

*Removing a vertex.* Let `z` have degree $`s \le 3`. For equal lists the count is easy. If the
neighbours of `z` have different colours, `z` has $`k - s` choices, and there is one more for each pair
of neighbours with the same colour. So the number of colourings of `G` is $`k - s` times that of
`G - z`, plus the numbers for the graphs in which two non-adjacent neighbours of `z` have been
identified. The same decomposition works as an inequality for arbitrary lists and weights. Each part is
bounded by the induction hypothesis for its graph, which has fewer vertices, and the losses are
compared by the inequality between arithmetic and geometric means. That is the role of the geometric
means in the definition.

This needs `k ≥ 6` if `z` has degree one or two and `k ≥ 7` if it has degree three. It also needs that
at most $`s - 1` pairs of neighbours are not adjacent, and that each of these pairs contains a vertex
with at most two neighbours besides `z`. Call such a vertex `z` removable.

*Finding one.* The smaller graphs are minors of `G`, so they have no $`K_{2,4}` minor either. It remains
to show that a removable vertex exists. Isolated vertices and cut vertices are dealt with directly.
After that, using only Menger's theorem, one finds that exactly two graphs without a $`K_{2,4}` minor
have no removable vertex, $`K_5` and $`K_{3,3}`, and for these the weighted inequality is proved
separately.

For two colours the theorem is false, by the same two four-cycles as before. The cases
$`3 \le k \le 6` are open in this development. There is a proof for `k = 6` on paper, not checked by
Lean, and numerical experiments suggest that three colours are enough, as they are for $`K_{2,3}`.

# Credits

These are results of the 2026 research collaboration on this repository, in which AI systems proposed
the statements, wrote the proofs and formalized them: mostly Claude and Codex, and agy for outerplanar
graphs with three colours. What rests on earlier
work is marked in the text; the lists on $`K_{2,n}` in particular are Kaul et al.'s. As far as we could
find, the theorems of this chapter that are not credited to others are not in the literature, but the
searches were short, and for some of the results none was made.
[`provenance.md`](https://github.com/rkirov/enumerative-chromatic-choosability/blob/main/provenance.md)
has the details for each theorem.
