# A linear threshold from the pieces at separating pairs

**Status, 25 December 2026 (Claude).** The linear threshold is proved in Lean, by a different argument:
[LinearThreshold.md](LinearThreshold.md). The argument of this note was read but not checked in full, and it is
not used there.

25 December 2026. Proposed paper proof by Codex, for review. The general
linear bound for ordinary minors is proposed in
[LinearMinor.md](LinearMinor.md). This argument removes the
labelling logarithm under a **local condition on the pieces**. It allows
unbounded maximum degree in the original graph, and pieces of unbounded
order and arbitrary treewidth.

## 1. Claim

Work in a 2-connected block. Split recursively at separating pairs into
triangles and 3-connected graphs, as in [MinorDichotomy §2.1](MinorDichotomy.md).
Call these graphs bags. Keep every pair used for splitting as an edge in
each incident bag. There is a tree with bag nodes $B$ and pair nodes $e$,
where the latter are **all** edges of the bags, including leaves.
Incidence means $e\in E(B)$. Write $m_e$ for the degree of a pair node.
The nodes containing any vertex form a subtree.

Indeed each split at $xy$ uses all components after deletion of $x,y$,
adding $xy$ in every part. The trees from the parts are joined by
identifying their $xy$ nodes. No other pair is shared across parts.
Each augmented part is 2-connected and a minor. Every branch at a pair
contains an actual path between its ends avoiding the pair edge, with
internal vertices exclusive to that branch. This follows recursively by
replacing added edges by paths from the other parts.

Write $f\sim e$ for distinct edges sharing a vertex. Define
$$
 L=\max_e\ \sum_{B\ni e}\ \sum_{f\in E(B),\ f\sim e}m_f.           \tag{1}
$$
In particular $m_e\le L$, the degree of every bag is at most $L+1$,
and $\sum_{f\in E(B):\,v\in f}m_f\le2L$.

**Proposed theorem.** For a graph without a $K_{2,t}$ minor, take $L$
to be the largest (1) in its nontrivial blocks, or zero for a forest.
Weighted $k$-ECC holds for
$$
                         k\ge C(t+L)
$$
with an absolute constant $C$. The choice of splitting tree is free.
In particular $L=O(t)$ suffices for a linear threshold. Section 7
identifies a family where this holds and the obstruction to getting
it for free in general. All $O$ constants below are absolute. First
take $k/(t+L)$ sufficiently large for the local estimates and finally
increase it for absorption.

The proof uses the [ordinary-minor cavity bound](ConnectedBoundary.md)
at its **linear** rate. It compares permutation systems before releasing
the extra forbidden entries. No simultaneous labelling is needed.
The key estimate is an $L^1$ estimate on log partition functions with
two pins. An error on an input pair has to acquire at least one more
vertex to reach a different output pair.

## 2. Permutations and the quantities to control

Choose independently on every pair $e=xy$ a bijection of its $k$-lists
fixing every common colour. Write $M_e$ for its matching indicator,
$\delta_e=|L_x\setminus L_y|$, and $D=\sum_{e\ {\rm real}}\delta_e$.
The ordinary comparison uses identical lists and identity bijections.
Allow a real factor $1-p M_e$, $0\le p<1$, taking $p$ to one at the
end. Other edges start with factor one. Use independent uniform
averages throughout, and centre unary log fields to mean zero. Write
$F$ for the minimum log partition average and $F^0$ for the ordinary
one, attained at zero fields by symmetry. At the minimum the single
marginals are uniform. We prove
$$
                 |F-F^0|\le O(L/k)\,D/k^2.                       \tag{2}
$$
Use (2) separately on blocks. At a cut vertex, balanced laws glue
conditionally, and entropy adds with a subtraction of $\log k$ for
each repeated copy. Equivalently work blockwise for WECC directly.

Use the minimizing fields on the full block. For each incidence $B,e$,
sum out the entire branch on the $B$ side of $e=xy$, leaving $x,y$
fixed, excluding their fields and any real edge $xy$. Let $\psi_{Be}$
be the log of this function centred in both pins by
$(1-E_x)(1-E_y)$. The other terms are scalar and unary. For the
ordinary system this interaction is
$\alpha_{Be}(\mathbf1_{i=j}-1/k)$ by symmetry. Write
$$
 E_{Be}=\psi_{Be}-\alpha_{Be}(M_e-1/k),\quad
 U=\sum_e m_e\sum_{B\ni e}
       \left(\|E_{Be}\|_1+|\alpha_{Be}|\delta_e/k^2\right),       \tag{3}
$$
where $\|\cdot\|_1$ always uses **averages** over all arguments.
The second charge will pay for using a virtual matching as an input
further along the tree.

In the marginal at bag $B$ the interactions on $f$ other than its real
factor are $\Psi_f=\sum_{A\ni f,\ A\ne B}\psi_{Af}$. Superscripts $B$
on inputs are suppressed. Write $\alpha_f$ and $E_f$ for the analogous
sums of coefficients and errors. Let $b_{Bv}$ be the sum of all absorbed
unaries at $v$ including its original field, centred. Put
$V=\sum_B\sum_{v\in B}\|b_{Bv}\|_1$. We have
$$
 \sum_{B,f\in E(B)}(\|E_f\|_1+|\alpha_f|\delta_f/k^2)\le U.        \tag{4}
$$
The same bound holds if a single sum over all the branches is used at
each pair and repeated $m_e-1$ times. These statements follow just by
counting uses of a directed message.

## 3. Bounds before the local expansion

Let $\lambda_{Be}$ be the maximum number of internally disjoint
$x$–$y$ paths in the branch defining $\psi_{Be}$, excluding $xy$.
Write $\lambda_f=\sum_{A\ni f,\ A\ne B}\lambda_{Af}$ in $B$.
We use
$$
 \sum_{B\ni e}\lambda_{Be}<t,\qquad
 \sum_{f\in E(B):\,v\in f}\lambda_f<t.                           \tag{5}
$$
For the second, use $\{v\}$ and the connected remainder of $B$ as
poles. Realize its missing edges by paths in their own outside
branches. These are disjoint from the branches at the edges through
$v$. Each of the counted paths supplies its own connected interior
touching both poles. The first bound is even more direct.

Every $\psi_{Be}$ has sup norm and maximum absolute **row and column
sum** bounded by $O(\lambda_{Be}/k)$. Here are details of the use of
[ConnectedBoundary](ConnectedBoundary.md). Keep the whole complementary
side including the two pins as a connected tail. It contains either a
real edge or a path from another branch. For a leaf pair the real edge
suffices. Eliminate just the indicated branch, by decreasing distance
to that tail. At layer one each vertex could have many neighbours in a
general tail, but here only $x,y$ are possible. Thus the order and both
invariants of that proof apply up to this stop. The remaining mixed
log difference at $x,y$ comes entirely from the branch. In
[the pair estimate](Dichotomy/Top/Walks.lean) use the cut of size
$\lambda_{Be}$ within the eliminated branch. More explicitly, remove
the cut vertices one by one from the allowed set of intermediate
vertices. Each costs at most $8z$ by the removal lemma and the uniform
pair bound there. No indirect contribution remains, since paths
through the complementary side use an uneliminated intermediate
vertex. Thus $J_{xy}\le O(\lambda_{Be}/k^2)$ in the notation of
[QT §3](QuadraticTopological.md). For the row average of the centred
function fix one label at $x$ and average its reference and both labels
at $y$. The column argument is the same. Multiply by $k$ to get the
sum bound. For this use of QT normalize real factors by $1-p/k$,
which only changes constants in the log functions.

Consequently also $|\alpha_{Be}|\le O(\lambda_{Be}/k)$.
At a bag, the sum of incident soft sup norms at any vertex is
$O(t/k)$. The absorbed $b_{Bv}$ have sup norm $O((L+t)/k)$. This
follows from the one-site [density lemma](Dichotomy/Top/Dens.lean)
with the incident soft log factors as the bounded interaction and
the normalized real factors as matrices, using the actual marginal
at the bag. The same conclusions apply at a pair node.

## 4. Three local tests

In a bag let the input edge factor be
$$
  (1-p_f M_f)\exp(\alpha_f(M_f-1/k)+E_f),
$$
where $p_f=p$ on real edges and zero otherwise. The ordinary input
uses zero fields, zero errors and identity matchings. Use the following
log partition tests.

1. No pins. Use the log partition average, at zero fields and zero
   errors on the twisted side for now.
2. Pin $v$ and omit its own field. Centre the log in $v$. In the actual
   model this is $-b_{Bv}$ by balance, and in the ordinary model zero.
3. Pin both ends of $e\in E(B)$ and omit their fields and **all**
   factors on $e$. Centre the log in both pins. In the actual model
   this is exactly $\psi_{Be}$ since the omitted branches enter the
   bag only through the pins. In the ordinary model transport the
   result using $M_e$ to compare on the two actual lists.

For the third test take weight $m_e$, for the others weight one.
For test 1 compare scalars, for 2 and 3 use the $L^1$ difference.
In 3 include also the charge $|\alpha_{Be}|\delta_e/k^2$ in (3).
Write $\rho=L/k$. The following are the sums over all tests of
each kind and all bags, proved in §5.
$$
\begin{array}{c|ccc}
 &\text{twisting ideal inputs}&\text{adding errors}&\text{adding fields}\\
 1&O(\rho)(D/k^2+U)& - & - \\
 2&O(\rho)(D/k^2+U)&O(1)U&O(\rho)V\\
 3&O(\rho)(D/k^2+U)&O(\rho)U&O(\rho^2)V
\end{array}                                                       \tag{6}
$$
The extra charge of test 3 is included in the first column only.
In particular
$$
 V\le O(\rho)D/k^2+O(1)U+O(\rho)V,\quad
 U\le O(\rho)(D/k^2+U)+O(\rho^2)V.
$$
For sufficiently small $\rho$ these imply $U+V\le O(\rho)D/k^2$.
There is no iteration in the depth of the tree.

## 5. Proof of (6)

We give the expansion and the counting details because estimating each
pair separately by its worst-case sup norm would lose the result.

### 5.1 A finite-volume log expansion with at most two pins

Remove the scalar factors $\exp(-\alpha_f/k)$, identical in the two
models. Expand each remaining factor as $1+g_f$. For ideal inputs
$g_f=c_f M_f$ with $c_f=(1-p_f)e^{\alpha_f}-1$. Its absolute coefficient
is at most a constant, or $O(|\alpha_f|)$ for virtual edges. Throughout
the straight interpolations of errors and fields,
$$
 \sup |g_f|\le C_0,\quad
 \max_{\rm rows,columns}\sum |g_f|\le C_0,\quad
 \prod_{f\in H}|1+g_f|\le e^{C_0 t |S|/k}
$$
for any subset $H$ of edges on a set $S$, by (5) and §3. Constants
$C_i$ in this section are absolute and may be increased.
Expand unary factors as $1+g_v$ with
$\sup|g_v|\le C_0(t+L)/k$. A differentiated factor, including one
inside a product of unexpanded factors, is bounded by $C_0|E_f|$
or $C_0|b_{Bv}|$ respectively.

For fixed labels at the pins take nonempty sets of **internal** vertices
as polymers. On one such set take the connected sum of products of
$g_f$ on its internal edges. Multiply by all unary and pin factors at
these vertices, and average the internal labels. For a singleton use
the product of unary and pin factors **minus one**, averaged. Grouping
terms by connected components gives the partition function as a sum
of products over disjoint polymers. Pins create no overlap between
polymers. Expand the unary and pin factors on each polymer into chosen
subsets, with at most $8^s$ choices on $s$ vertices.

The connected sum is a sum over spanning trees $T$ of
$\prod_{f\in T}g_f$ times a product of optional factors $1+g_f$.
Indeed fix an order of edges and group connected subgraphs by their
Kruskal tree. A nontree edge may be added exactly when it is later
than the whole tree path between its ends. The same identity with
edge weights $-1$ bounds the alternating connected sum on an overlap
graph by its number of spanning trees.

Take the log by summing over ordered tuples of $r\ge1$ polymers with
coefficient $1/r!$ times that alternating connected sum on the overlap
graph (two intersecting sets are adjacent, including repeated sets).
This follows formally by expanding all disjointness indicators as
$1-{\bf1}_{\rm overlap}$ and grouping by connected components in the
exponential series. Absolute convergence at the evaluation point is
justified below. If desired first multiply every polymer by a variable
$w$. The bounds converge for $|w|\le2$, so exponentiating the resulting
series recovers the finite partition polynomial there by its Taylor
series at zero. At $w=1$ the series is real.

### 5.2 Tree bookkeeping

Choose the internal trees and a tree of overlaps, witnessing each overlap
by a chosen common vertex. Regard occurrences in different polymers as
distinct, even when they occupy the same graph site. Join witnesses by
edges of zero length, which require equality of **sites** only. Their
labels remain separate integration variables. This gives one tree on
the occurrences. To estimate a term in a centred test discard terms
missing any required pin, then choose one of the selected attachments
for each required pin and adjoin that pin as a leaf. Ignore other pin
factors at bounded cost. Centring costs at most four in $L^1$.

Let $n$ count vertices of this tree after contracting the zero-length
edges, including the adjoined pins. Thus
$n=1+\sum(s_i-1)+\#\text{pins}$. The nonzero tree edges correspond
to $n-1$ graph edges. At fixed choices of sites the bound in mean over
the pins is
$$
                    C_1^N k^{-(n-1)},                            \tag{7}
$$
where $N=\sum s_i+\#\text{pins}$. To see this integrate leaves using
the row or column bound in each polymer separately, including the
chosen pin leaves. Zero-length edges are ignored when integrating.
With one marked error edge the bound becomes
$C_1^N k^{-(n-2)}\|E_f\|_1$. Keep that edge in the tree and integrate
towards it. If an optional internal edge was marked, exchange it
with a tree edge on its path first, bounding the displaced factor in
sup norm. For a marked pin edge make it the selected attachment of
that pin. For a marked field the bound is (7) times $\|b_{Bv}\|_1$,
integrating towards the marked site. These arguments also handle
a singleton with two selected pin edges.

Here are explicit multiplicity and convergence details for these bounds.

* Root the overlap tree and order its children, and root each internal
  tree at its witness towards the parent. An upper bound after the
  $1/r!$ is obtained by taking plane trees of occurrences with edge
  types internal or zero-length. For instance, order ordinary children
  first at each site, then all attached polymers at that site.
  Each ordered encoding permits at most $r!$ original polymer indices.
  The internal components, witnesses and overlap tree can all be read
  back. There are at most $4^N$ plane tree shapes by traversal words,
  and exponentially many decorations. Choices of a constant number
  of marks, pin attachments, or one displaced tree edge and its original
  endpoints cost a polynomial in $N$, absorbed in $C_1^N$. Rerooting
  for counting sites only requires remembering the old root and order.
* Each singleton without a chosen pin leaf or derivative has an
  additional factor $O((t+L)/k)$, since it contains a selected unary
  or an edge to a fixed pin whose absolute average is $O(1/k)$.
  This can be taken before averaging any pins. At most three singletons
  are exceptional. Nonsingletons use at most $2(n-1)$ occurrences.
  Thus after summing the extra singleton occurrences the factor
  $C_1^N$ can be replaced by $C_2^n$ for $k/(t+L)$ large enough.
* For convergence alone work pointwise in pins, omitting **all** pin
  leaves. The same bounds hold with $n=1+\sum(s_i-1)$, with no
  exceptional singleton for the undifferentiated series. After the
  root site there are at most $L+1$ choices per new site. This is
  summable, even with $2^r$ inserted. One derivative merely exempts
  one factor from a smallness bound, so termwise differentiation is
  justified as well.

### 5.3 Twisting the ideal inputs

There are no fields or errors in this column. Every tree edge within
a polymer is an equality constraint transported by a bijection, as is
every selected pin edge. Optional factors can be kept intact. For
each term of the log series compare the two products of polymer
averages. The following improvement of (7) bounds the difference:
charge a sum over marked graph edges $f$ of
$$
       C_3^n k^{-(n-1)}\,a_f\,\delta_f/k,\qquad
 a_f=\begin{cases}1& f\text{ real},\\|\alpha_f|& f\text{ virtual}.
       \end{cases}                                                \tag{8}
$$
Here the exponential constant is understood after the singleton
summation. One may require the marked edge to occur in the counting
tree. In tests 1 and 2 only $n\ge3$ is needed. Test 3 already has
$n\ge3$ since the direct edge is absent.

For details, telescope products one polymer at a time, keeping the
same given pin labels across factors. With two pins transport the
ordinary comparison by the chosen output matching, so the ordinary
equality test on the pins is $M_e$. With no pins in a polymer its
tree has one free colour, uniform after the tree constraints, and
the tree normalization is $k^{1-s}$. With one or both pins touched,
start the tree at a first pin, giving normalization $k^{-s}$.
If a second pin is touched, one selected attachment specifies its
label uniquely, hence costs another $1/k$ in mean. Other polymers
can be bounded pointwise in the pins using their internal trees.
If the changed polymer touches just one of two required pins, keep
an attachment to the missing pin in another polymer for the extra
$1/k$. It can be integrated first since the changed factor does not
involve that pin.

Whenever the starting colour belongs to all lists on the connected
support of the changed polymer including its touched pins, propagation
is identical in the two systems. Every optional internal equality
then holds, as does every additional equality involving a specified
pin when the first attachments hold. For two pins the required second
label in both systems is the starting colour. The fraction of bad
starting colours is at most the sum of $\delta_f/k$ on **any** spanning
tree of this support, by following it outwards. Use the internal
tree plus one attachment per touched pin. On bad colours bound both
products absolutely, retaining the coefficient on the charged edge.
This proves (8), including when the assigned second labels differ.
Without pins or with only one pin, supports of at most two vertices
give identical constants since the graph is simple. Repeated
singletons in the log do not alter that fact.

For the extra charge in test 3, the ordinary centred answer has
$L^1$ norm $2(k-1)|\alpha_{Be}|/k^2$. Multiply its absolute tree
bound by $\delta_e/k$ (up to a factor two). The counting tree joins
the output pins by a walk, so $\delta_e$ is at most the sum of the
edge discrepancies on it. Retain the corresponding coefficient to
obtain (8) again. This argument works even if that walk visits a
site several times.

### 5.4 Summation over sites

For an error on a given bag edge $f$, root the counting tree at $f$.
The two endpoint sites are fixed. There are at most $(C_4 L)^{n-2}$
placements of the other sites, including the weight $m_e$ in test 3.
Indeed at least one of the two output pins is a new leaf outside $f$.
Choose it last, summing $m_e$ over neighbours of the other pin, which
costs at most $2L$. For a field mark only one site is fixed, giving
$(C_4 L)^{n-1}$ instead. In test 2 an edge error has $n\ge2$ and a
field mark has $n\ge2$ because fields on pins are omitted. Test 3
always has $n\ge3$. With (7) and its marked versions these geometric
sums prove the last two columns by (4).

For (8), virtual marks may use exactly the same placement count per
bag, with summation of their coefficients by (4). For a real mark
$f$ we need the **same** $(C_4 L)^{n-2}$ count summed over *all*
bags containing $f$. Choose a first new neighbour of $f$ along
the tree. The sum over bags of its number of choices is at most
$L$ by (1) if the new edge differs from $f$, and the repeated-edge
option costs at most $2m_f$. If a weighted pin must be chosen last
as above, first grow all the other sites. The only exception is
$n=3$ when that pin is the sole new site. Here the output pair
shares an endpoint with $f$, and (1) directly bounds the sum of
$m_e$ over choices of the new site and bag. Consequently summing
(8) from $n=3$ costs $O(\rho)\delta_f/k^2$ per real edge. This
completes (6).

## 6. Assembling the comparison

At a pair node use all incident branch messages and the real factor
if present. Let $b_{ev}$ be its centred absorbed field. Then
$$
 F=\sum_B\log Z_B-\sum_e(m_e-1)\log Z_e,                          \tag{9}
$$
where each $Z$ is the partition average of the marginal representation
using only its centred fields, real factors and doubly centred soft
logs, dropping overall scalar constants. One proof is to take the
product of the normalized bag densities divided by the indicated
pair densities. Conditional independence on the tree makes this the
global density. In its log every branch interaction appears $m_e-1$
times on each side, and each real factor remains once. The unary
terms must then agree up to a constant, zero by centring. This
proves (9), with the same identity in the ordinary system.

For a pair the ideal twisted scalar is exactly ordinary by relabelling
one endpoint. The total cost of changing soft errors in (9) is
$O(U)$, and that of changing bag fields is $O(V)$. Indeed the derivative
is the expectation of the perturbation, with one- and two-site densities
bounded by a constant along the interpolation. To see this even
conditional on the other vertices, the incident soft logs and fields
are bounded in total, and each conditioned site loses at most $L+1$
labels to real neighbours. For two sites include the possible mutual
exclusion as well. This argument applies to the pair terms too.

For the pair fields one must avoid paying $m_e$ times an arbitrary
field. Their sum of $L^1$ norms at a pair is at most a constant times
$\sum_{B\ni e}\|E_{Be}\|_1$. This is test 2 on a two-vertex graph:
the ideal result is zero, the error costs its norm times a constant,
and the field at the other endpoint costs $O(1/k)$ times its norm
by (7) with just one internal site. Absorb the two field terms. Thus
all pair field costs together are $O(U)$. Test 1 of (6) and (9) now
give (2).

Normalize the real matrices by $1-p/k$ and pass to the limit as
$p\uparrow1$. The bound on the difference is unchanged. For each
fixed centred field the partition averages converge, and the infimum
of the decreasing unnormalized averages commutes with the infimum
over $p$. This yields (2) for the completed permutation constraints
including their zeros.

Finally release the $\delta_e$ extra forbidden entries on each real
edge by the switches of [MinorDichotomy §5](MinorDichotomy.md).
The common-colour constraints remain forbidden. The total matrix
change is $O(D)$ in unnormalized entry sums, so by
[the linear-rate edge estimate](Dichotomy/Top/Minor.lean) this
additional change in balanced log average costs $O(t/k)D/k^2$.
The entropy gain from the switches is at least $D/(16k^2)$ for
$k/t$ sufficiently large. This absorbs both costs and gives a
uniform-marginal law of entropy at least $\log P(G,k)$, as desired.
The ordinary comparisons in this step are positive for large $k/t$
by the elimination degree bound.

## 7. Structural consequences and the remaining gap

In (1) the multiplicity part is inexpensive. Fix $e=xy$ and one
endpoint $x$. For all incident bags $B$ take the connected remainders
$B-x$, realizing missing edges by other branches. They share $y$,
so together give one connected pole. The other pole is $x$.
For each $xz\ne e$ in such a bag, every other branch of $xz$ gives
one disjoint path interior touching both poles. These branches are
disjoint by the incidence tree. Hence
$$
 \sum_{B\ni e}\sum_{xz\in E(B),\ z\ne y}(m_{xz}-1)<t.            \tag{10}
$$
It remains to count **distinct neighbours within the bags**.
In particular if each bag has degree at most $d$, then
$L\le 2(t-1)+2(d-1)(t-1)$ since $m_e<t$. This gives a linear
bound at fixed $d$, with no restriction on the number of bags.
There is a larger class allowing unbounded bag degrees.

For $x$ in a 3-connected bag $B$ use the graph $J$ on $N_B(x)$
from [MinorDichotomy §2.2](MinorDichotomy.md). Retain edges on
the neighbours and complete the attachments of each remaining
component of $B-x-N_B(x)$ to a clique. Let $\ell_{B,x}$ be the
maximum number of leaves in a spanning tree of $J$. For triangle
bags put $\ell_{B,x}=2$. Then
$$
                \sum_{B\ni xy}\ell_{B,x}\le 2(t-1).              \tag{11}
$$
In each tree use its nonleaves together with $y$ as a connected
pole, adding outside components needed to realize its links.
The other leaves give disjoint connectors to $x$. In a triangle
use just $y$ and the remaining vertex as connector. Realize all
virtual edges except $xy$ by disjoint paths in the corresponding
branches, assigning internal vertices to the touching pole or
connector. The poles containing $y$ join across bags. Thus the sum
of $\ell_{B,x}-1$ is less than $t$, proving (11).

For example, suppose there is a fixed $b$ such that in every
3-connected bag there is no path of more than $b$ consecutive
degree-three neighbours of one hub, each with just that hub and
its two path neighbours (allow external path neighbours at the
ends). The maximum-leaf argument of §2.2 cited above shows
$\deg_B(x)=O((1+b)\ell_{B,x})$: after suppressing degree-two
vertices in a maximum-leaf tree there are at most $2\ell_{B,x}-3$
segments, and all vertices at distance at least four from the
segment ends have precisely those three neighbours in $B$.
Thus (10)–(11) give $L=O((1+b)t)$ and a linear threshold for every
fixed $b$. No bound on bag size is required.

**Remaining problem.** A wheel with an arbitrarily long rim already
makes (1) unbounded: the hub has arbitrarily many neighbours. For
example a wheel excludes $K_{2,4}$ as a minor. If a pole contains
the hub, the other pole is an interval on the rim with at most
two exits. If neither does, at most one connector uses the hub
and at most two use the rim. So (1) cannot be bounded by a function
of $t$ alone. The extension in [LinearMinor.md](LinearMinor.md) sums over a long fan conditional
on its hub label, absorbing unary terms at the hub before applying
the expansion. A rim edge can itself have outside branches. Simply
treating a fan as an ordinary hard-colouring path misses those inputs.
