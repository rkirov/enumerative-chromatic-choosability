# Three groups force a loss on one pair in every triple

24 December 2026. Independent check of Claude's construction in the
workspace draft *The threshold for topological minors is at least of
order $t^2/\log t$*. The construction and the asymptotic result are
Claude's. I found no gap in the lower-bound argument. This is a shorter
counting proof with a stronger numerical condition, for formalization.
Neither this note nor the original draft is a Lean proof.

**Claim.** Let $k\ge4$ be divisible by four and $t\ge42$. If
$84 k\log k\le t^2$, a graph excluding a subdivision of $K_{2,t}$ can
fail $k$-ECC. Consequently no linear threshold can hold under this
exclusion, even for 2-degenerate graphs.

## Construction

Take three disjoint groups of $\nu$ core vertices each. For every two
distinct core vertices add $m$ new vertices adjacent just to that pair,
where $m$ is positive and even. There are no other edges. A subgraph
containing a connector has minimum degree at most two, and one without
connectors has no edges.

For $t\ge3$, both degree-$t$ poles of a subdivided $K_{2,t}$ must
be core vertices. Of its internally disjoint paths, at most $m$ use
just a connector between these poles. Every other path needs its own
additional core vertex. Thus $m+3\nu-2<t$ suffices for exclusion.

Take three disjoint sets $T_1,T_2,T_3$ each of size $k/2$, each split
into halves $T_i^0,T_i^1$. Group $i$ uses the union of the two sets
other than $T_i$. Connectors within one group use the same list.
Between groups $i,j$ take the remaining index $l$ and assign the list
$T_l\cup T_i^b\cup T_j^b$ to half the connectors for each $b=0,1$.

## Count by triples

Fix any admissible assignment of the core. Each core vertex points
to exactly one of the two other groups, the one that also contains
its chosen colour. For a pair of vertices in different groups call
the pair mixed if exactly one points to the group of the other.

Write $c_w$ for the number of choices for a connector $w$ and set
$d_w=(k-1)-c_w$. Some individual deficits can be negative.
For each core pair the sum of its connector deficits is nonnegative.

* Within a group every connector sees at least one chosen colour.
* If both point to each other, every connector sees at least one.
* If neither points to the other, their colours are distinct and
  each appears on exactly half the connector lists. The average
  number of colours seen is one.
* In a mixed pair their colours are distinct. One appears everywhere
  and the other on half the lists. The total deficit is $m/2$.

Choose one vertex from each group. The three vertices issue three
arrows in total. If no pair were mixed, each pair would receive either
zero or two arrows, impossible by parity. Each of the $\nu^3$ triples
therefore contains at least one mixed pair. Each mixed pair is in just
$\nu$ triples, so there are at least $\nu^2$ mixed pairs. Hence
$$
 \sum_w d_w\ge m\nu^2/2.
$$
This proves the original gain lemma without optimizing three parameters.

Let $M=m\binom{3\nu}{2}$. Applying $1-x\le e^{-x}$ with
$x=d_w/(k-1)$ works even for negative deficits. Thus the total number
of list colourings is at most
$$
 k^{3\nu}(k-1)^M \exp\left(-\frac{m\nu^2}{2(k-1)}\right).
$$
With identical lists there are at least $k(k-1)^M$ colourings by taking
a monochromatic core. There are strictly fewer list colourings as soon
as $m\nu\ge6 k\log k$. This is the only comparison needed. No assertion
about the typical shape of a random colouring is required.

Set $\nu=\lfloor t/6\rfloor$ and take the largest even $m\le t-3\nu+1$.
Then $m\ge t-3\nu\ge t/2$ and $\nu\ge t/7$. This proves the claim.
More precisely $m\nu=t^2/12+O(t)$, so the sufficient condition tends
to $k\log k/t^2<1/72$ with any fixed strict slack. Taking $k$ to be
the largest multiple of four at most $t^2/(168\log t)$ for sufficiently
large $t$ already gives a lower bound of order $t^2/\log t$ on the
eventual threshold. No monotonicity in $k$ is used.

## Why this is specific to subdivisions

Split the core into two nearly equal parts. Within each part add a
connector for each edge of a spanning tree to make a connected pole.
All $m\lfloor3\nu/2\rfloor\lceil3\nu/2\rceil$ cross connectors are
distinct singleton branch sets adjacent to both poles. Thus the graph
has a very large ordinary $K_{2,s}$ minor. Contracting just **one**
connected pole already creates a large family of paths from a vertex
of the other part to the contracted vertex. This is precisely the
operation used by [the ordinary-minor upper bound](ConnectedBoundary.md).
