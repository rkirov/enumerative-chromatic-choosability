# A proposed proof of the minor-closed ECC dichotomy by bounded pair multiplicity

**17 December 2026; status updated 22 December 2026.** The dichotomy is
proved in Lean: [`uniform_iff`](Dichotomy/Main.lean). The Lean proof follows
§§3–5 with small changes, drops the explicit entropy surplus, and replaces
§2 by a different, elementary construction with weaker bounds
([`Decomp/`](Dichotomy/Decomp/Main.lean)). The argument of §2 below uses
external structural theorems and is not formalized.
It does not rely on the soft-hypergraph estimates or on a fan entropy
reserve in earlier drafts. The [series-parallel argument](SeriesParallel/README.md)
gives a much better bound in its special case and is independent of this one.

## 1. Statement and intermediate theorem

For a finite simple graph G write P(G,k) for its number of ordinary
k-colourings. With a k-list at every vertex we seek a probability law μ
on proper list colourings with each vertex uniform on its own list and
H(μ) ≥ log P(G,k), using natural logarithms. Jensen on the support gives
the [weighted ECC inequality](Defs.lean) for all positive vertex weights.
Unit weights give ECC.

**Proposed decomposition theorem.** For fixed b,p ≥ 2 there is a polynomial bound K(b,p)
such that the above conclusion holds for all k ≥ K(b,p) whenever G
has a finite tree decomposition satisfying

* each bag has at most b vertices,
* each pair of distinct vertices occurs together in at most p bags.

A vertex may occur in arbitrarily many bags. All bounds are independent of
their number. In fact the entropy surplus is at least
$\sum_{xy\in E}(k-|L_x\cap L_y|)/(32k^2)$.

**Consequence.** For every t ≥ 3, excluding K₂,ₜ as a minor gives a
uniform weighted ECC threshold. Consequently a minor-closed family has
a finite uniform ECC threshold iff it excludes some K₂,ₜ. For necessity,
take k at least 6 and at least the threshold. $K_{2,4(k-1)^2}$ fails ECC at k
by the [periodic witness bound](../../TwoDegenerate/K2nSqrt/Periodic.lean),
so cannot be a minor of a family member.

The key analytic step is a relative estimate on a single edge. A balanced
Gibbs law has a two-vertex marginal equal to the edge factor times
$1+O_{b,p}(1/k)$. We need this also for the **cavity** where the factor
is omitted, including at its zeros. This allows changes in the support.
Only single-vertex uniformity is required. We never prescribe separately
chosen triple marginals.

## 2. A decomposition for graphs excluding K₂,ₜ

A tree decomposition is a tree of vertex sets covering vertices and edges,
with the bags containing each vertex connected. The bags containing both
ends of a pair are also connected, when nonempty.

### 2.1 Reduction to 3-connected graphs

Disjoint unions and gluings at cut vertices preserve the two bounds, by
joining suitable bags with a tree edge. An isolated vertex, a bridge or a
triangle needs one bag. In a 2-connected graph split at a separating pair
x,y into **all** components of G−{x,y}, each augmented by x,y and the edge
xy. Each component touches both ends, so there are at most t−1 components
by contraction. Each augmented piece is a minor (use an x-to-y path
through another component) and is 2-connected. A path after a single
vertex deletion can shortcut any excursion outside the piece by xy or
omit it. Recurse until triangles or 3-connected graphs remain. Join
the resulting decompositions for the children through bags containing xy.

For any fixed pair u,v, at a split different from {u,v} at most one
child contains both. At a split equal to {u,v}, there are at most t−1
such children and none can split again at {u,v}. Indeed after this split
each child's deletion of u,v is connected, and this property persists
in a descendant containing both. Shorten paths in the deleted graph by
the added separator edge at each subsequent split, omitting excursions
that return to the same endpoint. Thus if the leaf pieces have pair
multiplicity p₀, the result has multiplicity at most (t−1)p₀.
No extra bag is needed for a join.

### 2.2 Long fans in a 3-connected graph

For each vertex h of degree at least 18t put N = N(h). On N form J by
retaining G[N] and making the neighbours of every component of
G−(N∪{h}) into a clique. Each such component has at least three
attachments by 3-connectivity. J is connected since G−h is connected.

Every spanning tree of J has fewer than t leaves. Its nonleaves, plus
all outside components touching a nonleaf, give a connected set in G.
Indeed this realizes the tree edges between nonleaves. Every leaf touches
this set through its tree parent or the component realizing the parent
edge. This set and {h} as poles, with the leaves as singletons, prove
the assertion.

Choose a tree maximizing its leaf count ℓ. Suppress the degree-two
vertices, getting at most 2ℓ−2 vertices and 2ℓ−3 paths. Every vertex v
at distance at least three from the ends of such a path has degree two
in J. For any non-tree edge vw, the first two vertices after v on
the tree route to w have tree degree two. If w is not a leaf, add vw
and remove the first route edge, gaining a leaf. If w is a leaf, add
vw and delete the edge between the first two vertices, gaining two
leaves and losing only w. Both contradict maximality.

At distance at least four, v and both tree neighbours have degree two
in J. The neighbours cannot be adjacent in J as their degrees are
exhausted by tree edges. Thus v belongs to no attachment clique. In G
its neighbours are precisely h and the two tree neighbours.

Remove all vertices at distance at least five from both ends of each
path. For this h at most $(2\ell-2)+8(2\ell-3)<18t$ neighbours remain.
The removed segments are paths with precisely three outside neighbours
h,a,b, where a,b are the bordering path vertices. Each removed vertex
has degree three and its two neighbours along the path also have degree
three. Thus h is its unique high-degree neighbour. Even a,b have degree
three and are adjacent to h, so they cannot be removed for another hub.
All these removals can be performed simultaneously.

Replace each removed segment by ab, keeping ha and hb. The resulting
core is a minor (contract the interior towards a), with maximum degree
at most 18t. Non-hubs never gain degree. The boundary {h,a,b} is a clique.

### 2.3 Core and reattachment

The following structural results suffice here.

* By [Robertson and Seymour, Graph Minors V](https://www.sciencedirect.com/science/article/pii/0095895686900304),
  the core has treewidth bounded by some w(t) since K₂,ₜ is planar.
  For a polynomial w(t), use [Chekuri and Chuzhoy's polynomial grid-minor
  theorem](https://arxiv.org/abs/1305.6577). The t by t grid contains
  K₂,ₜ by contracting the top and third rows and keeping the t vertices
  of the second row, deleting unwanted vertices and edges.
* [Wood, On Tree-Partition-Width](https://arxiv.org/abs/math/0602507)
  gives bounded tree-partition width for bounded degree and treewidth.
  Thus the core vertices partition into parts of size at most s(t) indexed
  by a forest, edges lying within or between adjacent parts. One may take
  $s(t)=\lceil(5/2)(w(t)+1)(63t-1)\rceil$ using the degree bound 18t.

Use one bag for each part and subdivide each forest edge with the union
of its two parts. Delete unused forest edges first. Each part then has
at most 18ts neighbours, so bag size is at most 2s and pair multiplicity
at most 1+18ts. Connect components arbitrarily if needed.

Each boundary triangle lies in a bag by the subtree intersection property.
For clarity, a common node of three pairwise-intersecting subtrees is the
median of three pairwise intersection witnesses. For a removed segment,
triangulate the polygon formed by its path from a to b and the closing
edge ab. Starting at ab, peel from alternating ends of the remaining
interval. Each triangle uses the two current ends and the next vertex
on the chosen side, then discards the old end on that side. These bags
form a path starting with a bag containing ab. Each polygon vertex occurs
in at most three successive triangles. Add h to each, and attach at
the core bag containing {h,a,b}. Each pair involving h in this path
still occurs at most three times. A core pair in a new bag includes
at least one bordering vertex of degree three, so it occurs in at most
three attached paths. This gives, for example,
$b=\max(4,2s)$ and $p=(t-1)(10+18ts)$ after §2.1.

## 3. A uniform edge estimate on such a tree

All vertices now have alphabet [k]. Use the independent uniform measure
as base, writing E for its averages. On each real edge e choose a
matrix $P_e$ with row and column **averages** one, entries in $[0,1+4/k]$,
and row and column **sums** of $|P_e-1|$ at most 3. Transpose when
reversing orientation. These hypotheses include zeros and do not
require agreement of the matrices across bags beyond using the same
matrix for each occurrence of an edge.

Define
$$
 Z(P,a)=E\left[\exp\left(\sum_v a_v(X_v)\right)
                         \prod_e P_e(X_e)\right],\qquad
 F(P)=\inf_a\log Z(P,a),
$$
where each real unary function aᵥ has mean zero.

**Edge estimate.** There are minimizing fields a with uniform vertex
marginals. For every edge e=xy let
$$
 C_e(i,j)=
 {E[\exp(\sum_v a_v)\prod_{f\ne e}P_f\mid X_x=i,X_y=j]\over Z(P,a)}.
$$
The conditioning uses the independent base law. Then for **every** i,j,
$$
 |C_e(i,j)-1|\le C/k. \tag{7}
$$
Here is one explicit, very loose polynomial choice of constants:
$$
 m=b^2,\quad L=6m,\quad R=16(L+1),\quad
 A=(b+4b^3p)R,\quad C=8(A+8(L+1)),\quad k\ge (1024 C)^2.
$$

### 3.1 A small-bag estimate

Pin any subset S of a bag B. Integrate the other coordinates. Let Q
be a product of at most m edge matrices in B, with **no factor entirely
in S**. Let J be any log weight with mean zero over the free variables
for each value of the pins and with $\|J\|_\infty\le A/k$. Uniformly,
$$
 \left|\log E_{B\setminus S}(Qe^J)\right|\le 8(L+1)/k. \tag{8}
$$
Every partial product is at most $(1+4/k)^m\le e^{4m/k}\le2$.
Telescoping gives $E|Q-1|\le L/k$ since each factor differs from
one in absolute mean by at most 3/k, even with one end fixed.
Also $EJ=0$. For $|J|\le1/2$ use $|e^J-1-J|\le J^2$ and
$e^J\le2$. Hence the expectation differs from one by at most
$2L/k+A^2/k^2\le(2L+1)/k$. This proves positivity and (8).

Under the same hypotheses, varying J to J′ changes this log integral
by at most $4(L+A)\|J-J'\|_\infty/k$. Along the segment the derivative
has denominator ≥ 1/2. In its numerator subtract 1 from $Qe^J$ since
the perturbation has mean zero. Now $E|Qe^J-1|\le2(L+A)/k$.

### 3.2 Balanced messages on the tree

Write $P_B$ for the product of **all** real edge matrices contained in
B, including those shared with other bags. Use centred fields $a_{B,v}$
at each bag incidence and one raw function $r_{B\to D}$ on each oriented
separator S=B∩D, all bounded by R/k in absolute value. Unless specified,
expectations in the rest of §3.2 use the independent uniform law.

For any function f of a subset of vertices, let $P_S^* f$ be its
conditional average given S, with constant and single-coordinate
terms removed:
$$
 P_S^* f=E[f\mid S]-Ef-\sum_{v\in S}(E[f\mid v]-Ef).
$$
It has norm at most $2b\|f\|_\infty$ and vanishes if at most one variable
of f belongs to S. It has zero conditional mean given any single
coordinate. These projections obey
$P_S^*P_T^* f=P_{S\cap T}^* f$ by product averaging.

Form the actual message $g_{B\to D}$ as follows. For each bag U on the
B side of this cut take the raw function on its first directed step
toward D and apply $P_S^*$ to it. Sum these terms over U, including B.
In particular, by running intersection and the projection identity,
$$
 g_{B\to D}=P_S^*\left(r_{B\to D}+\sum_{J\sim B,\ J\ne D}g_{J\to B}\right).
$$
Indeed every variable of a source that is also in S occurs in each
separator along the route. This use of the **direct sum of projected
sources** avoids multiplying norm bounds along a long route.

Across all messages entering B, at most $b^2 p$ sources can contribute.
Each source bag must share a pair with B and lies in just one incoming
branch. Sum the multiplicity bound over pairs of B. Thus the sum of
incoming norms is at most $2b^3pR/k$.

Use these simultaneous updates.

* For $a_{B,v}$, pin just v. Integrate $P_B$ times the exponential of
  all incoming messages and all fields in B except $a_{B,v}$ itself.
  Set the new field to **minus** the centred log of that integral.
  The exponent has zero mean given v, so (8) applies.
* For B→D discard the incoming message from D. Write H for the sum
  of the other incoming messages plus all fields in B. Set the new
  raw function to the log integral in (8), with Q the product over
  edges of B not contained in S, and $J=H-E[H\mid S]$. The removed
  conditional mean is accounted for exactly by the projection identity
  when reconstructing the outgoing high-order terms.

Both exponents have norm at most A/k. The contribution from the fields
to the second exponent is just the sum outside S. Subtracting the
conditional mean at most doubles the incoming norm bound. By (8) the
updates stay in the box. For two inputs at sup distance η, the same
norm count bounds the exponent difference by $(A/R)\eta$. The derivative
estimate after (8), including a factor two for centring unary fields,
makes the simultaneous update Lipschitz with constant
$8(L+A)A/(kR)<1/2$. Iteration from zero therefore converges to a fixed
point in the closed box. No dependence on the tree depth enters.

### 3.3 Calibration, including at zeros

At that point form normalized bag densities
$$
 f_B=P_B M_B,\qquad
 M_B={\exp(\sum_{v\in B}a_{B,v}+\sum_{D\sim B}g_{D\to B})\over Z_B}.
$$
The vertex updates make all one-coordinate marginals identically one.
For adjacent B,D and separator S define the positive reduced marginal
$$
 M_S^{(B)}=E_{B\setminus S}[(P_B/P_S)M_B],
$$
where a quotient of products here and below means **omit** the indicated
factors, never divide at zeros. The actual marginal is $P_S M_S^{(B)}$.
The projection $P_S^*$ of its reduced log is precisely $g_{B\to D}+g_{D\to B}$
by the message update. Thus the two reduced logs differ only by a
constant and single-coordinate functions.

The actual marginals are equal. Indeed their log ratio on their common
support has the same expectation under both by uniformity of all singles.
The sum of the two relative entropies is zero. Moreover the reduced
functions are equal **on the entire cube**. To compare any two colours
at a coordinate, extend them by the same choices on the other coordinates
so both configurations are in the support. Greedy extension works since
each fixed colour rules out at most three colours per neighbour and
k > 6b. The unary difference at this coordinate must therefore be
constant. Repeating shows that the full log difference vanishes.
Write the common reduced function as $M_S$.

### 3.4 Exact global cancellation

On the whole cube put
$$
 M=\prod_B M_B\bigg/\prod_{BD}M_{B\cap D},
$$
with one denominator per tree edge. This uses only strictly positive
functions. The high components of the logarithm cancel identically because
each directed message occurs once in the numerator and once in the
denominator. Hence $\log M$ is a constant plus centred vertex fields a.

For any chosen edge e replace $P_e$ by **any** nonnegative matrix U,
keeping M fixed. In each bag and separator make the same substitution
in its edge product. For any leaf bag the identity
$$
 E_{B\setminus S}\left[
       \left(\prod_{f\subseteq B,\, f\not\subseteq S} P_f\right)
       M_B/M_S\right]=1
$$
holds pointwise for the original matrices by §3.3. Root the tree at a
bag containing e. Then e never belongs to the displayed product in a
nonroot bag, by connectedness of its occurrence subtree. Thus stripping
leaves gives the same identity after replacement. At each stripping
step the vertices outside S are exclusive to that leaf in the remaining
tree, and these are exactly the factors lost. This proves
$$
 E\left[M U(X_e)\prod_{f\ne e}P_f\right]
   = E_{B_0}\left[M_{B_0} U(X_e)
                    \prod_{f\subseteq B_0,\,f\ne e}P_f\right], \tag{9}
$$
where $B_0$ is the root. With no replacement the density $M\prod P_e$
is normalized and has marginals $f_B$ by the same argument rooted at
any bag (also for an edgeless graph). Its uniform singles imply that a
minimizes $\log Z$ by Jensen under this law. The constant in $\log M$
is consequently $-F(P)$.

Taking U to be each single-cell indicator in (9) identifies the global
cavity with the root-bag cavity everywhere. Pin both ends in the root,
omit e, and pull out all exponent components wholly supported on these
pins, at total cost at most A/k in log scale. Apply (8) to the rest,
and to $Z_{B_0}$ with no pins. Thus
$|\log C_e|\le(A+16(L+1))/k$, giving (7).

### 3.5 Change of one edge

If P′ differs only at e, insert the minimizing fields for P in the
variational upper bound for P′. Using (7) and the equal means,
$$
 F(P')-F(P)\le
 \log(1+E[(P'_e-P_e)C_e])
 \le (C/k) E|P'_e-P_e|.
$$
Reverse the comparison and change the edges one at a time. All mixed
systems satisfy exactly the same local hypotheses. We get
$$
 |F(P')-F(P)|\le (C/k)\sum_e E|P'_e-P_e|. \tag{10}
$$

## 4. Simultaneous labels with small total discrepancy

Fix an order on the union of the lists. Independently for each actual
colour sample a uniform random ordering of the k labels. In every list,
process its colours in the fixed order, assigning each the first still
free label in its own ordering. The same colour uses the same ordering
in every list.

For lists differing by one exchange, the free sets in the two runs
are equal initially. From the first exceptional colour until the
second they are nested and differ by one element. After the second
they have equal size and differ by at most one exchange. These
invariants follow because a common colour uses the same first choice
when the first free label of the union belongs to both sets. Otherwise
one run removes an exclusive label, and the other removes either a
common or an exclusive one. Equal-size free sets differing by one
exchange can thus never get farther apart. In the nested phase only
the larger set has an exclusive label. At the second exceptional
colour only the larger free set is used.

At each common colour the conditional probability of a different label
is at most 2 divided by the number of free labels in the first run.
The random ordering of this colour is still fresh. Those denominators
are distinct positive integers at most k. Thus the expected number of
differing positions in the inverse label-to-colour arrays is at most
$1+2H_k$, with $H_k=\sum_{j=1}^k1/j$. For arbitrary lists use a chain
of δ single exchanges and the Hamming triangle inequality with the same
random orderings throughout. Summing over real edges yields a deterministic
labelling with total Hamming distance
$$
 \sum_e d_e\le(1+2H_k)D,\quad
 D=\sum_e\delta_e,\qquad H_k\le 2\sqrt{k}. \tag{11}
$$
The last estimate follows by comparison with the integral of $x^{-1/2}$.
No consistent labelling of every shared colour is required.

## 5. Turning the estimate into an entropy surplus

Write $a=k/(k-1)$ and $P^0_e=a\,1[i\ne j]$. In the ordinary system
zero fields minimize by colour symmetry and Jensen, so
$$
 F(P^0)=\log P(G,k)-|V|\log k+|E|\log a .
$$
Using the labels from §4, on each oriented edge match identical actual
colours and complete this to a bijection arbitrarily. It moves at most
dₑ indices. Transport $P^0_e$ to this matching. In local coordinates
where the matching is diagonal, for each of the δₑ indices i where the
actual colours differ, add $\varepsilon=1/16$ on the diagonal and
distribute a compensating switch **uniformly** over all ordered choices
of j,l distinct from i and each other. For each choice add
$\varepsilon/((k-1)(k-2))$ at (j,l) and subtract the same amount at
(i,l) and (j,i). Each switch preserves row and column sums.

For any off-diagonal cell the positive additions sum to at most
$\varepsilon/(k-1)$ and subtractions to at most $2\varepsilon/(k-1)$.
Thus off-diagonal entries stay positive and ≤ $1+4/k$.
The total absolute change per row or column is at most $4\varepsilon$,
with at most $2\varepsilon$ from its own diagonal switch and at most
$2\varepsilon/(k-1)$ from each other switch. Row and column deviation
sums are therefore ≤ 3. The new matrix vanishes exactly on forbidden
pairs. Its total absolute difference from $P^0_e$ is at most
$2a d_e+4\varepsilon\delta_e$.
Hence by (10) and (11)
$$
 F(P)\ge F(P^0)-
 \frac D{k^2}\frac Ck(4(1+2H_k)+1/4)
 \ge F(P^0)-\frac D{32 k^2},
$$
since the parenthesis is at most $21\sqrt{k}$ and $\sqrt k\ge1024 C$.

Take the law constructed in §3 for P. Its edge density is $P_e C_e$.
The log fields have mean zero, so
$$
 H(\mu)=|V|\log k+F(P)-|E|\log a+
            \sum_e E_\mu\log(a/P_e).
$$
Only the switched entries contribute to the last term. Each switch
gives at least $\varepsilon/k^2$. Indeed (7) gives $0.9\le C_e\le1.1$.
Ignore off-diagonal cells at or below a. On a cell above a by
x, use $\log(1+x/a)\le x/a$ and $x\le\varepsilon$.
The sum of positive excesses is at most $\varepsilon\delta_e$.
After multiplying by $k^2/(\varepsilon\delta_e)$ for δₑ > 0 the
gain is at least
$$
 0.9\log16-1.1(1+\varepsilon/a)>1
$$
by $\log2\ge2/3$. Thus
$H(\mu)\ge\log P(G,k)+D/(32k^2)$, as claimed.

## 6. What to audit and formalize

1. **Combinatorics.** Separate the two-cut bound, the maximal-leaf exchange
   and the construction of a decomposition from a tree partition. The
   external excluded-planar-minor and tree-partition theorems can be
   hypotheses in an initial Lean statement.
2. **Local estimates.** Prove (8) with arbitrary pins, then the message
   box bound. The bound on incoming messages counts sources
   sharing a pair with the receiving bag, independently of unary occurrences.
3. **Off-support equality.** [Calibration.lean](Calibration.lean) proves
   `reduced_marginal_unique` given equal mass, equal one-site marginals,
   additive log difference and the common-extension property. The
   greedy construction of extensions and the tree identities remain to formalize. Relative entropy alone gives equality only
   on the support. The common-extension argument supplies the rest.
4. **Switch and labelling.** These are independent finite calculations.
   The harmonic factor in (11) can be absorbed into the threshold. No
   numerical optimization is needed.
5. **Scope.** This proof gives existence of a threshold depending on t.
   The displayed bounds yield a polynomial in t using the polynomial grid-minor theorem.
   Its constants are not intended to compete with the separate bounds for
   K₂,₃, K₂,₄, grids or bounded degree. The only external inputs beyond
   elementary finite computations in the analytic part are ordinary
   finite-dimensional estimates and convergence of a geometric series.

## Reproduction and further review

Run `python3 -B Outerplanar/Wecc/check_cavity.py` with NumPy.
The script also exhausts the 7,776 three-label one-exchange cases.
The small graph cases compare the reduced cavity with direct enumeration even at
forbidden cells, test cancellation to unary fields and compare entropy to
the ordinary count. The long fan tests that a high-incidence vertex need
not be expanded into a global array. The code runs the same fixed-point
equations with damping, carrying projected messages directly, and deliberately
uses k far below the sufficient bound. The numerical tests are diagnostics,
not inputs to the proof.
