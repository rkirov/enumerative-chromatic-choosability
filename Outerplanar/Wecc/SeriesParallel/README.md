# A linear threshold for series-parallel graphs excluding K₂,ₜ

**Research proof for review, 17 December 2026.** This is a paper argument.
The theorem at graph level is not yet a Lean declaration. The construction
uses finite probability spaces. No numerical estimate from a search enters it.

[Budget.lean](Budget.lean) checks the global charge and entropy accounting in
(5)–(6) given the local inequalities, including the positive margin.

**Claim.** Let t ≥ 3. If a finite simple graph G has neither a K₄ nor a K₂,ₜ
minor, then at every integer k ≥ 4096(t−1), every assignment of k-lists admits
a law on proper list colourings with uniform one-vertex marginals and entropy
at least log P(G,k), where P counts ordinary k-colourings. In particular G
satisfies [WECC](../Defs.lean), hence ECC, at k.

In fact a 2-connected block only needs a completion to a 2-tree with at
most d triangles per edge, where d ≥ 1, and k ≥ 4096d. The estimate is
intentionally conservative.

**Proof outline.** Use the ordinary uniform colouring law to prescribe a
pair law on every edge of the completion. A real edge with unequal lists
has some newly allowed entries. We use them to increase its pair entropy.
A triangle can usually lose some entropy because the three identifications
of the colour sets need not agree. We bound that loss on each triangle,
then show that the total influence of all added edges is controlled by
the real edges. This avoids assigning a single labelling to the whole graph.

## 1. Completion and gluing

It suffices to work with 2-connected blocks of order at least three.
Disjoint components use independent laws. For graphs meeting in just one
vertex, sample its uniform colour, then sample independently from the
conditional laws. The joint entropy is the sum minus log k, precisely
the correction for the ordinary count. Isolated vertices use the uniform
law. A bridge uses a uniform pair avoiding a bijection between its lists
that fixes common colours. Finally, for a uniform-marginal law μ, Jensen
on its support gives
$$
 \log Z \ge H(\mu)+\sum_v k^{-1}\sum_{c\in L_v}\log\omega_v(c).
$$
This works for arbitrary positive vertex weights.

Here is a self-contained way to obtain the completion. A 2-connected
K₄-minor-free graph with a specified edge has a degree-two vertex off that
edge. Induct on its order, starting with a triangle. In a 3-connected
graph of order at least four, delete a vertex and take a cycle in the
remainder (minimum degree at least two). The component of the deleted
vertex outside the cycle in the original graph has at least three
attachments on the cycle. Contract it and three arcs to get a K₄ minor.
Otherwise choose a separating pair x,y and a component of G−{x,y} avoiding
both ends of the specified edge. Such a component exists since the ends
outside the pair lie in at most one component. Keep this component and x,y,
adding xy. This is a minor by using an x-to-y path through another component.
Each component has neighbours at both ends by 2-connectivity. The smaller
graph is still 2-connected, since after a single deletion any excursion to
a removed component can be shortened to xy or omitted. Apply induction
with specified edge xy. The resulting vertex keeps its degree in G.

Suppress a degree-two vertex, joining its two neighbours if necessary.
This is a minor and stays 2-connected down to a triangle, by the same
path replacement. Reverse the suppressions, retaining every added edge.
This gives a 2-tree H, built from an edge by adjoining vertices on existing
edges. Call edges of G **real**, and the others **fill**.

The incidence graph of the edges and triangles of H is a tree. Each
insertion attaches one triangle and two leaf edges at an old edge. The
nodes containing a fixed vertex form a connected subtree. In particular
each triangle incident with xy has its third vertex in a different
component of H−{x,y}. This also follows by observing that an insertion
on any edge other than xy cannot join two such components. Deleting
fill edges can only split components. Since G is 2-connected, each
component of G−{x,y} touches both x and y. Contracting these components
exhibits a K₂,ₜ minor if there are at least t. Thus d = t−1 suffices.

Consistent triangle laws glue along this tree. Start with any pair law,
and for each outward triangle draw the new colour conditionally on its
parent pair. Zero-probability pairs require no prescription. Running
intersection ensures every newly drawn vertex is fresh. For a law so
constructed with uniform vertices, write
$$
 \Phi_T=H(T)-\sum_{e\subset T}H(e)+3\log k.
$$
The chain rule gives
$$
 H(G)=|V|\log k+\sum_{e\in E(H)}(H(e)-2\log k)+\sum_T\Phi_T. \tag{1}
$$
Indeed each triangle adds H(T)−H(parent pair). The uniform ordinary law
also has this factorization, since conditioning on a separating pair
makes the pieces independent. A proper ordinary colouring exists by the
insertion order with k ≥ 3.

## 2. A local entropy estimate allowing zero entries

All averages E in this section are over independent uniform coordinates.
Use densities relative to these averages. On three k-sets let p₁₂,p₁₃,p₂₃
be arbitrary pair densities, with row and column **averages** one,
values in [0,2], and row and column **sums** of |p−1| at most 3.
Write Φ(p) for the largest triangle correction in (1) subject to these
three pair marginals.

**Local lemma.** For k ≥ 4096 a joint law exists, and for any two such
systems on the same sets
$$
 |\Phi(p)-\Phi(p')|\le {14\over k}\sum_e E|p_e-p'_e|. \tag{2}
$$
In particular the constant is independent of the minimum positive entry.

**Construction.** Put Q = ∏ pₑ. Seek a joint density Q exp H, with
H = h₁₂+h₁₃+h₂₃ a sum of pair functions. For each pair ij with remaining
index l, form the residual
$$
 r_{ij}=E_l[p_{il}p_{jl}\exp H]-1,\qquad R=\max_{ij}\|r_{ij}\|_\infty .
$$
Crucially this is defined even at pᵢⱼ = 0. Start with H = 0. Row centring
gives rᵢⱼ = Eₗ[(pᵢₗ−1)(pⱼₗ−1)], hence R ≤ 3/k.

Let sᵢ = Eⱼ pᵢⱼrᵢⱼ and s₀ = Eᵢ sᵢ. These do not depend on the choice
of partner because pᵢⱼrᵢⱼ is the actual pair marginal error of Q exp H. All
s have norm at most R. Subtract from H the function
$$
 A=r_{12}+r_{13}+r_{23}-s_1-s_2-s_3+s_0 .
$$
Distribute the three singles cyclically, one per pair, and one third
of s₀ to each pair. Each update has norm at most 7R/3, and |A| ≤ 7R.
For fixed i,j,
$$
 |E_l A-r_{ij}|\le 6R/k, \tag{3}
$$
because Eₗrᵢₗ differs from sᵢ by at most 3R/k, likewise for j, and
Eₗsₗ = s₀.

Suppose previous residuals have halved at each step. Including the
current update the sum of all residual bounds is ≤ 6/k. Along the
segment H−uA, 0 ≤ u ≤ 1, we therefore have |H−uA| ≤ 42/k and
|exp(H−uA)−1| ≤ 84/k. For each fixed pair, Eₗ|pᵢₗpⱼₗ−1| ≤ 9/k
by adding and subtracting pᵢₗ and using pᵢₗ ≤ 2. Hence
$$
 E_l |p_{il}p_{jl}\exp(H-uA)-1| \le (9+2\cdot84)/k=177/k,
$$
using Eₗ pᵢₗpⱼₗ ≤ 2. Integrate the derivative of exp(H−uA) in u.
By (3) the next residual is at most (6+7·177)R/k ≤ R/2.
This proves the induction and absolute convergence. The limit satisfies
rᵢⱼ = 0 everywhere, has the required pair marginals, and |hₑ| ≤ 14/k.

**Optimality and comparison.** For any feasible density f the correction
equals −E f log(f/Q) on its support. Thus it is at most
$$
 D_p(h) = E Q\exp H -1-\sum_e E p_e h_e
$$
by the scalar inequality x log(x/y) ≥ x−y. A feasible f vanishes
where Q does, so the inequality also applies at zeros. Equality holds
for the constructed density. Change just one pair e and use the old
minimizer in the new upper bound. The change in E Q exp H is exactly
E(p'ₑ−pₑ) = 0 because the old residual vanishes **even off support**.
Only −E(p'ₑ−pₑ)hₑ remains. Reverse the comparison and then replace the
three pairs one at a time. Every intermediate system satisfies the
same hypotheses. This proves (2).

## 3. Ordinary correlations and the cost of fill edges

Let Δ(a,b) = 1[a=b]−1/k. By colour symmetry the ordinary pair density
on e is 1+bₑΔ. We also use the same form for messages. Root the incidence
tree at an edge. In the part below any edge, count extensions for each
pair, including the constraint of this edge if real, normalizing to
average one. The resulting message has coefficient b. For each edge e let
Bₑ be the maximum |b| over its full marginal and over messages obtained
by cutting any one incident triangle away. All these quantities are
well-defined by rooting on either side of the cut.

A real edge has Bₑ=k/(k−1) ≤ 2. At a triangle sending to e, integrating
the two other edge messages gives 1+cΔ with c=bⱼbₗ/k because
E_z Δ(a,z)Δ(z,b)=Δ(a,b)/k. Multiply the incoming factors at a fill
edge and renormalize. Assuming the incoming edge coefficients are bounded
by 2, the difference of logs of the two entries of each factor has
absolute value at most 2|c| by the mean value theorem. Thus the total
log ratio u has |u| ≤ 8d/k ≤ 1/2. Its normalized coefficient is
$$
 b={e^u-1\over 1+(e^u-1)/k}.
$$
For |u| ≤ 1/2, |b| ≤ 2|u| (for u < 0 use 1−exp u ≤ |u|).
Induction on the rooted pieces now gives Bₑ ≤ 2 for all edges, with
the stronger bound
$$
 B_e \le {4\over k}\sum_{T=\{e,j,l\}} B_j B_l
 \quad\hbox{for fill edges}. \tag{4}
$$
Here and below the three indices of a triangle denote its edges.
The full ordinary triangle law is proportional to the product of the
three incoming edge messages, one from each of the three components at
the triangle. It maximizes entropy at its pair marginals because every feasible
law is supported on the product support and has the same expectation of
the log product. Thus the ordinary correction in (1) equals Φ of its pairs.

Put δₑ = k−|Lₓ∩Lᵧ| for e=xy, D = ∑real δₑ and W=∑all Bₑδₑ.
On a triangle δₑ ≤ δⱼ+δₗ. Each summand in (4), after multiplication
by δₑ, is bounded by 2(Bⱼδⱼ+Bₗδₗ) before the factor 4/k.
Each edge occurs in at most d triangles and twice as a neighbour in
each. Consequently
$$
 W\le 2D+(16d/k)W,\qquad W\le3D. \tag{5}
$$
This accounts for long fill edges without charging their unweighted list
differences to a path.

## 4. Real gains and triangle losses

For every edge of H choose a bijection of its two lists fixing the
intersection, using the inverse for the reverse orientation. Transport
the ordinary pair density along that matching. Pair entropy is unchanged.
For a fill edge keep this law. Its deviation from 1 has row and column
absolute sums ≤ 2|bₑ| and its entries are in [0,2], by (4) and k ≥ 4096d.

On a real edge number the matched pairs cyclically. The transported
density is zero on the diagonal, a=k/(k−1) elsewhere. For each unmatched
colour (index i whose two actual colours differ), add ε=1/16 at (i,i)
and (i+1,i+2), subtract ε at (i,i+2) and (i+1,i), with indices modulo k.
These four types occupy disjoint cyclic diagonals for k ≥ 4, and entries
within each type are distinct. Row and column averages remain one. No
forbidden pair is introduced. The new density stays in [0,2] and each
row and column deviation sum is ≤ 2+4ε ≤ 3. The change in density has
total absolute sum 4εδₑ. In entropy units the gain is at least
$$
 {\delta_e\over k^2}(\varepsilon\log16-\varepsilon)
 \ \ge\ {\delta_e\over16k^2}. \tag{6}
$$
Indeed adding ε off the diagonal costs at most 2ε by the derivative of
x log x on [a,a+ε]. Each subtraction saves at least ε/2 since
1+log x ≥ 1/2 on [a−ε,a]. The new diagonal entry contributes ε log 16.

Now compare each triangle separately. Pick an edge e of largest δ in
the triangle and consistently label the three lists along the other
two matchings. The permutation on e can move only indices outside the
triple intersection. There are at most ∑_{j in T} δⱼ ≤ 3δₑ such
indices. Changing the ordinary matching on e thus costs at most
6|bₑ|δₑ in total absolute density difference. This comparison uses
local labels only. The actual pair law on any shared edge is always
the single law chosen above, independent of the triangle.

All target pair densities and the relabelled ordinary ones satisfy §2.
Using (2) and including the real-edge switches, the decrease in Φ on T
is bounded above by
$$
 {14\over k^3}\left(6 B_e\delta_e+
 {1\over4}\sum_{j\in T\ {\rm real}}\delta_j\right).
$$
Pick the maximizing laws of §2 and glue them by §1. By (1), (5), (6),
the total gain over the ordinary uniform law is at least
$$
 {D\over16 k^2}-{14d\over k^3}(6W+D/4)
 \ge {D\over k^2}\left({1\over16}-{511d\over2k}\right)
 \ge {D\over8192k^2}.
$$
The last inequality uses k ≥ 4096d. This also gives strictness whenever
a real edge in a 2-connected block has unequal lists. For a bridge one
can use the switch in (6) as well. Equal lists throughout a component
need no gain. This completes the proposed proof.

## Scope and formalization

* First prove the finite residual identities, including (3) and the
  comparison at a vanishing entry. The usual Lagrange multiplier equations
  restricted to positive pairs are insufficient for the one-pair comparison.
* Use the edge/triangle incidence tree as the graph interface. The only
  analytic data needed from the ordinary graph are the message product
  and (4). The k-list law is built independently of the vertex weights.
* The local lemma can also be used on trees of triangle bags with arbitrary
  feasible dense input pairs. The global estimate additionally needs (4)
  or an equivalent bound on W.
* Arbitrary K₂,ₜ-minor-free graphs can have 3-connected pieces. A single
  larger bag or a separator of size three requires new compatibility
  estimates. Pair marginals alone do not prescribe a triple. The [separate general argument](../MinorDichotomy.md)
  addresses these by a different method. Neither proof gives the sharp
  k=4 or k=5 claims for K₂,₄ exclusion.
