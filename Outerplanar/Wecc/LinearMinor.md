# Removing the degree condition by conditioning on a fan hub

**Status, 25 December 2026 (Claude).** The linear threshold is proved in Lean, by a different argument:
[LinearThreshold.md](LinearThreshold.md). The argument of this note was read but not checked in full, and it is
not used there.

25 December 2026. **Proposed extension for independent review.** By Codex.
Read [PairPieces.md](PairPieces.md) (PP) first. This is the more delicate
part of the argument. Neither paper has been formalized. In particular
the counting with a distinguished hub in §§5–6 needs review.

**Claim.** The $L$ in PP can be removed. The eventual weighted and
ordinary ECC thresholds for exclusion of $K_{2,t}$ as an ordinary
minor are both $\Theta(t)$. The lower bound is
[already in Lean](Dichotomy/Top/Lower.lean).

The plan is to prove just rows 2 and 3 of PP (6), with $t/k$ in place
of $L/k$ and a modification of the field norm. This suffices by a
derivative identity (§7). A long fan presents two different problems.
For a test outside the fan we sum out the rim before expanding the
rest of the graph. A term depending only on the hub is absorbed
into its field. For a test on the rim we condition on the hub instead.
Uniformity gives the exact normalization at that hub. Without that
normalization, a marked term could reach arbitrarily many rim sites
through a single vertex.

## 1. Cutting the bags into a core and strips

Work in the incidence tree of PP. Call a bag vertex a hub if its
degree in the bag is at least 10. At each hub $h$ of a bag $B$ the
maximum-leaf argument of PP §7 gives $O(\ell_{B,h})$ exceptional
neighbours and $O(\ell_{B,h})$ vertex-disjoint paths of the remaining
neighbours. Each path vertex has precisely three neighbours in $B$,
the hub and the two adjacent rim vertices (allowing external vertices
at the two ends), and both rim neighbours have degree three. Indeed
keep just the vertices at distance at least five from both ends
of a suppressed segment in that argument. Such paths for different
hubs are disjoint.

Break a path at every vertex $v$ with $m_{hv}>1$, leaving the break
vertices in the core. On each remaining run of at least three vertices
retain the first and last vertices $a,b$ in the core, and put its
nonempty interior aside. Retain shorter runs in full. Call
$$
                  a,v_1,\ldots,v_l,b \qquad (l\ge1)
$$
a strip belonging to $h$. All its spokes including $ha,hb$ are real
and have multiplicity one. Its **rim edges may be arbitrary pair
nodes**. Its ends and interior belong to no other strip in this bag.
No vertex other than $h$ and the two ends sees its interior.
The core graph retains the edges between retained vertices.

Here are the counting bounds used below. A step along the rim counts
as an ordinary edge step. A step from $h$ to a strip interior, when
needed, will be counted separately.

1. At any site the number of core or rim neighbours, counted with
   pair multiplicity, is $O(t)$. The number of strips at a hub is
   $O(t)$.
2. Fix a pair $f$ and an endpoint $x$. Sum the preceding costs at
   $x$ **over bags containing $f$**, excluding the edge $f$ itself.
   The sum is $O(t)$. One may include $O(1)$ per bag, since $m_f<t$.
   To see this, the number of exceptional or retained neighbours and
   strips at $x$ in a bag where it is a hub is at most a constant
   times $\ell_{B,x}+1+\sum_{xz\ne f}(m_{xz}-1)$. Even a break at
   $f$ contributes at most a constant in that bag. Use PP (10)–(11).
   For a nonhub use degree at most nine and (10). For the first
   bound either choose $f$ at the site or use the same argument in
   one bag.
3. If a strip term involves an end and $d$ interior sites counted
   with repetitions, the possibilities for a named site in that
   term starting at $h$ are $O(dt)$, also summed as in 2.
   The interior support is an interval meeting the named end.
   Given any interior site, its hub and strip are determined in
   the bag. From a named end there is just one such strip.

## 2. Fields and elimination of strips

Use the positive model $1-pM$, $p<1$, of PP. The bounds of PP §3
on directed messages and input interactions still hold: their proof
uses only minor exclusion, not bag degree. In particular each input
edge has bounded absolute row and column **sums** for its factor
minus one, after removing the constant $\exp(-\alpha_f/k)$.
Incident soft sup norms sum to $O(t/k)$. At nonhubs the absorbed
fields have sup norm $O(t/k)$ by the density argument there.

For a strip sum out its interior with its fields, spokes and rim
factors, fixing $h,a,b$. Expand the log by PP §5.1, with the three
external vertices treated as pins. An interior site has at most three
pin factors, also for a one-vertex interior. Separate the terms into

* those with **no selected attachment** to either end, a function
  of $h$ alone, and
* those with at least one selected end attachment. Keep each such
  term with the subset of $\{h,a,b\}$ to which it has selected
  attachments. Call these terms decorations.

Add the first sum, centred, to the field at $h$, discarding the scalar.
The definition by selected attachments is important even if a term
happens to be a constant. A decoration is always connected to an end
by its rim factors. The absolute sum of its sup bounds per strip is
$O(1/k)$: root at a selected end attachment, integrate the adjacent
site at cost $C/k$ and integrate the internal trees towards it with
cost $C/k$ per further site. Repeated singleton occurrences have the
additional small factors of PP §5.2. Along this path the number of
site choices is bounded by two per step. Thus for $d$ interior
vertices after contracting overlap edges, the sum is at most
$(C/k)^d$. This estimate holds uniformly in the three fixed labels.

Write $\widetilde b$ for the fields after absorption at all hubs, with
all other fields unchanged, including the stored interior fields.
Their sup norms are $O(t/k)$. Indeed the actual core marginal has
uniform one-site marginals, bounded core degree, and total incident
soft sup norms $O(t/k)$ including decorations, so the density argument
applies to the new hub fields. Use
$V=\sum_{B,v}\|\widetilde b_{Bv}\|_1$ throughout. We will interpolate
these **new** fields as independent parameters, with decorations
computed from the interior fields. In the ordinary zero-field system
the absorbed hub terms are constant by symmetry.

## 3. Tests with all queried vertices in the core

Use the single test of PP at a core vertex, or the pair test at a
core edge, with the reduced fields. Omitting the field of a hub now
omits its whole absorbed unary. Hence the first gives
$-\widetilde b_{Bv}$, and the pair test gives exactly $\psi_{Be}$
since the extra omissions are unary. No core edge has been integrated
into a strip.

Use PP §5 on the reduced system with the following rule for the
decorations. Expand their exponentials as multisets of terms, with
the exponential factorials. A term joins the internal core sites in
its selected subset. With only one internal site it is a decoration
of that site. With none it contributes directly to the log on the
pins and is taken separately. For each choice of sampled ordinary
edges on internal core sites, group them into their connected
components **before** joining by decorations. Apply the Kruskal
identity within each ordinary component, including isolated vertices.
Group the resulting components connected by decorations as one
polymer. A singleton core polymer needs a selected field, pin factor
or decoration. The overlap expansion is unchanged.

We spell out the tree estimates for this operation. They will also
be used with one extra fixed pin in §4.

* Open each decoration into its internal occurrence trees, joined at
  overlap witnesses as in PP. The pendant edges into $h,a,b$ are now
  actual selected matrix factors. At a core vertex, all attachments
  to that same vertex in the same outer polymer use its single label.
  Inner occurrence labels at overlapping sites are still independent.
  There is no division by a message, including at a zero of a
  decoration.
* Keep the core ordinary trees, the interior trees with their
  overlap edges, and enough selected attachments to connect these
  trees in each polymer. This is possible even for redundant
  decorations, each of which has an internal core endpoint unless
  it was taken separately. Join outer overlaps by zero-length
  witness edges. Adjoin required pins by one attachment each.
  A marked edge may always be retained, exchanging one nonzero
  edge on a tree path if needed. Equivalently contract the witness
  edges first, choose a spanning tree containing the mark, and lift.
  Internal edges of a single polymer have distinct sites. No marked
  graph edge becomes a loop. Terms taken separately use just the
  corresponding inner tree construction.
* As in PP, after deleting witness edges the chosen factors are a
  forest in the independent integration variables. The bound is
  $C^n k^{-(n-1)}$ in mean, with the same marked versions as there.
  The extra unchosen attachment factors cost only an exponential
  in the number of occurrences. In the ideal comparison, every
  optional Kruskal edge lies in an ordinary component whose tree
  forces equality along it on good starting colours. This is true
  for both layers of the expansion.
* For clarity about enumeration, retain the ordinary component
  trees and the inner trees in full before choosing links, except
  for at most one exchange for a mark. Record the two levels and
  edge types in the plane tree encoding of PP. Each interior tree
  identifies its strip by any one of its sites. The other possible
  attachments have predetermined endpoints in the same outer
  polymer or at pins: each core site occurs there only once. Their
  selected subsets cost at most $8$ per interior occurrence.
  Thus no arbitrary list of pairs of positions needs to be recorded.
  One exchanged edge costs at most a polynomial. Ordered indices
  of inner and outer log polymers are paid for by their respective
  factorials; identical decoration copies need no indices and the
  nonnegative absolute upper bound may discard the remaining
  reciprocal multiset factorials.
* When growing the tree from a hub into a decoration, use §1.3.
  The product of the extra factors $d$ is at most exponential:
  each decoration can be entered from its hub at most once in
  the rooted tree, and $\prod d\le2^{\sum d}$. A possible broken
  tree due to a marked exchange costs at most one extra such
  choice. From a retained end or interior there is no long jump.
  All other placements cost $O(t)$ per new site with the first-step
  summation of §1.2 for a real mark. If the output pair is weighted,
  its last new endpoint is a **core neighbour** of the other pin,
  so summing its multiplicity costs $O(t)$, including when its
  tree parent is an interior site. In the three-site case of a
  real mark sharing a pin use §1.2 for the output pair itself.

Here and below the exponential bounds include the following convention
on singleton repetitions. A singleton in an inner overlap tree with
only unary or fixed-label attachments and no needed tree factor
costs $O(t/k)$ by averaging its own independent label. Charge
singletons used by tree factors to those factors. An outer singleton
carrying a decoration is charged to an interior site of that decoration,
which is a fresh occurrence even if the same strip is used elsewhere.
Other outer singletons are treated as in PP. Thus the number of
occurrences without such a small factor is $O(n)$, with at most one
exception for differentiation. This also proves absolute convergence
pointwise: omit the pin leaves, retain one link from each decoration
to the internal core if present, and for a pinned-only decoration
use its sup bound from §2. One can sum the strip series first and
then the outer series, or insert variables of modulus at most two
as in PP. These estimates justify the expansions for all sufficiently
small $t/k$.

This proves the same geometric estimates for the core tests as in
PP, replacing $L$ by $t$ and the fields by the reduced ones. We give
more details below for the tests on the rest of the bag.

## 4. Tests involving a strip interior

For each such test there is a unique owner hub $h$. Undo elimination
of **all** strips of $h$ and condition on $h$. Leave every other hub
reduced. The field at $h$ now drops out. All the newly visible sites
have degree three, and all edges at the distinguished hub are treated
as pin factors. This gives precisely the bounded placement problem
of §3 away from $h$. In particular the uncompressed parts are
attached to the core away from $h$ just at their ends.

Write $P$ for the queried vertices other than $h$. Either $P=\{z\}$
with $z$ interior, or $P=\{z,w\}$ is a rim edge with at least one
interior endpoint. In the latter case **both** endpoints are in
the strip including its ends, so both spokes are real of multiplicity
one. Write $Z(h)$ for the partition average conditional on that
label of $h$, omitting its field. Let $Z_*(h,P)$ also fix $P$,
omit the fields on $P$, any pair factor internal to $P$, and all
spokes from $h$ to $P$. Set
$$
 R(h,P)=\log Z_*(h,P)-\log Z(h),\qquad
 A(h,P)=\prod_{v\in P}(1-p M_{hv}).
$$
Products on omitted edges include no scalar normalizations. Removed
constants independent of all pins can instead be put outside the
following log. With $h$ itself queried, the answer is $R(h,z)$
centred in $h,z$ (the spoke is the omitted pair). Otherwise use
$$
                       \log E_h[A(h,P)e^{R(h,P)}]                 \tag{12}
$$
centred in the query variables. This is exact: the actual marginal
of $h$ is uniform, so its field times $Z(h)$ is constant. The same
is true of the ordinary comparison. In the interpolation use (12)
as a formula for a function of the other inputs. Balance along the
interpolation is unnecessary.

The log subtraction in $R$ cancels every cluster avoiding $P$.
In the numerator a surviving cluster has a selected attachment to
at least one member of $P$. In the denominator it contains a site
of $P$ among its **integrated** vertices. Mark one such occurrence
as a witness. The denominator uses no fixed query labels. Both
facts follow from the local expansion, since deleting the query
sites and their incident factors changes no disjoint polymer.
The strips of other hubs do not contain any member of $P$, even
at their ends, by construction.

The absolute sum of terms in $R$ is $O(t/k)$ uniformly in $h,P$.
For a numerator term root at one selected query attachment, of
cost $O(1/k)$ after integrating its neighbour. There are at most
three choices at the query site. All further site choices obey §3,
with the fixed hub a spectator. For a denominator term root at
the marked site. A nontrivial tree costs at least one further step,
and a singleton at this site costs $O(t/k)$. These estimates also
follow by summing the rooted trees before adding pin leaves.
Furthermore $E_h|A-1|\le2/k$ at fixed query labels. Thus the
exponential series and the log series at one in (12) converge
absolutely, with room to differentiate. No log of a spoke factor
is taken.

## 5. Counting the conditional terms

Here are details of the bookkeeping for (12). The issue is to count
all choices of $h$ and the query, without an additional factor for
the degree of $h$.

**First simplify the series.** Take the sum of terms of $R$ with
no attachment to $h$ outside the log in (12), using
$\log(e^a b)=a+\log b$. They occur linearly. Terms of this sum
depending on no query label disappear. For the remaining log write
$A$ as a product of $1-pM_{hv}$, expand $e^R$ with just the
$h$-attached terms, average, and expand the log. Every factor in a
positive power of the log series now contains at least one selected
attachment to $h$, either in an $R$ term or a direct spoke. A term
missing a queried label drops out on centring. If $h$ itself was
queried, use only the linear $R$ terms attached to both pins.

**Counting tree.** For each $R$ term use §3 with $h$ still external.
Away from $h$ the term has a connected tree, containing at least
one query site, possibly as an integrated witness. Add all touched
query pins as leaves, one attachment per pin. Identify copies of
the same query site across terms for **site counting only**, including
the chosen integrated witness of each denominator term. More
precisely, join occurrences of a query site by zero edges and
contract these for counting. An integrated witness keeps its own
independent label. A direct selected spoke contributes its query
site. The resulting graph away from $h$ has at most two components,
each containing a query site. Attach $h$ by one selected edge to
each component. All occurrences of $h$ represent one site, even
though distinct log powers integrate independent copies of its label.
If the graph away from $h$ has a cycle through both query sites,
retain the path between them in one term and drop a redundant
attachment to a query pin in each other term using both. Each
denominator term needs only one witness. A specified marked edge
can be retained by the choice of path or attachment, or by one
exchange as in §3. An $h$-free linear term simply uses its own tree.

Thus for $n$ site vertices in the counting tree the same mean bounds
as PP (7) apply. Splitting a counted site back into independent
label copies only splits the selected forest. It does not lower the
number of selected edges. The independent-copy distinction also
applies to a denominator witness whose site coincides with a pin.
For an error or field derivative integrate towards the marked factor.
There is no differentiated direct spoke since these spokes have no
soft inputs.

For clarity, extra denominators or powers do not give uncontrolled
multiplicity at fixed $n$.

* A numerator $R$ term needs at least one internal site beyond its
  query pins. A denominator term with more than one counted internal
  site has at least one beyond its single identified witness. Each
  such term has its own new occurrences. For denominator single-site
  terms the witness is integrated, hence an unneeded occurrence
  costs $O(t/k)$ uniformly in $h$. A selected witness used to join
  $h$ or carrying a derivative can be exempted.
* An extra log factor consisting solely of direct spoke choices has
  its own independent $h$ average and costs at most $1/k$. Exempt
  factors used to join the distinguished site to the at most two
  components. Each factor selects at most two direct spokes.
* After these small factors are summed, recording the ordered list
  of terms, its division into powers, the touched query subsets,
  and the distribution of occurrences costs only an exponential.
  One can concatenate their plane tree words with separators.
  Marking a witness in a term costs at most its length. The product
  of such lengths is at most exponential in their sum. These bounds
  also prove absolute summability with the one marked differentiation.

**Site placements.** Start at a marked field or edge. If entering
a component from the marked edge at $h$, start from its **other**
endpoint with $h$ known. Otherwise grow away from the mark without
using $h$ as a transit vertex. The first reached query site determines
$h$, since even a strip end belongs to just one strip. If a second
component has to be grown, start it at the other query site, a rim
neighbour of the first one. For a two-site rim query pay its
multiplicity when choosing the second site, using the sum over
neighbours as in §1. The distinguished hub, if not already fixed,
counts as a site but costs no choices after the first query site
is specified. For an $h$-free linear term the same determination
by the query site applies without counting an extra vertex.
A spoke query itself has weight one.

All ordinary steps away from $h$ have the bounds of §1. In counting
over possible distinguished hubs one can take the union of the
possible core and rim steps and the steps into end-attached
decorations of other hubs. No interior spoke of an uncompressed
strip is ever a step away from $h$ in that growth. Whether an
encountered strip was reduced or exposed is a binary decoration,
and a completed placement determines the distinguished hub.
This avoids charging a choice of hub per bag in advance.

For a real mark fixed across bags, the first new site again costs
$O(t)$ **summed over bags**. For an ordinary step use §1.2, including
the weighted rim choice if needed. For a determined hub use $m_f<t$.
If the real mark is a spoke used to enter the first component,
the one new site may instead be the starting query vertex of the
second component. In that case the first component has just the
other endpoint of the marked spoke. This is a pure spoke of
multiplicity one, and the second rim choice costs $O(t)$.
When the first component has further sites, grow those first.
In particular no weighted choice of a second query site is needed
when the marked edge already fixes both **query pins**: that edge
was omitted. A marked denominator edge has only one identified
witness, even if its other endpoint happens to occupy the same
graph site as the other query pin.

## 6. Ideal comparison and the sums

The remaining details of PP (8) have the following useful formulation.
Use the list of all sites in a counting tree. The fraction of colours
missing somewhere, measured from any one of these lists, is at most
$\sum_f\delta_f/k$ on the tree. For every independent component of
selected equality constraints use a starting colour. On the event
that all starting colours belong to the common intersection, actual
and ordinary products agree under the common-colour identification.
One can first fix arbitrary local identifications with $[k]$ agreeing
on this intersection, respecting the chosen output matching at
the two query pins. This is possible since that matching fixes the
intersection. On the selected integration forest each component
has one uniform starting colour after its equality constraints
are imposed. The remaining edges are just tested, with optional
products bounded as in PP. A union bound over components costs
at most a factor linear in the occurrence count. This proves the
same marked discrepancy bound, even when a log power has several
independent copies of $h$. A redundant singleton discarded for a
smallness factor can be handled before this comparison: with zero
fields and ideal inputs it is a single integrated site with selected
attachments. If used for the discrepancy mark retain it in full,
or sum its absolute value on bad starting colours with its first
attachment retained. In particular an extra direct spoke average
on two pins can be treated by keeping its own $h$ label with one
equality, at cost $1/k$. All these extra sites are copies of
sites already counted. For repeated inner or outer singletons
their occurrence sites coincide with their overlap witnesses.
Attachments to pins are among the counted sites in a surviving
term. For an ideal term using a pin only through a repeated
singleton, retain that singleton as the chosen attachment.

A nonzero ideal error still needs at least three counted sites.
On two sites all selected equality tests on that pair are the
same bijection in local coordinates, including on different
integration copies. For test 3 the direct edge is omitted and
a term using both pins needs a third site. The extra
$|\alpha_{Be}|\delta_e/k^2$ charge uses the tree route between
the two output sites exactly as in PP. The topology of the
counting tree suffices for this last statement.

Consequently the following sums hold with $\rho=t/k$. From a fixed
edge mark the placements cost at most $(C t)^{n-2}$, including
output weight and, for a real ideal mark, the sum over bags.
From a field mark the cost is at most $(C t)^{n-1}$ in its bag.
The estimates for a fixed placement, up to $C^n$, are
$$
 \frac{a_f\delta_f}{k^n},\qquad
 \frac{\|E_f\|_1}{k^{n-2}},\qquad
 \frac{\|\widetilde b_{Bv}\|_1}{k^{n-1}},
$$
respectively. As in PP, the first starts at $n=3$, the others at
$n=2$ for one pin and $n=3$ for two pins. Summing geometrically
using PP (4) proves
$$
 V\le O(\rho)(D/k^2+U)+O(1)U+O(\rho)V,\qquad
 U\le O(\rho)(D/k^2+U)+O(\rho)U+O(\rho^2)V .
$$
All occurrences of $V$ refer to the reduced fields. Thus
$U+V\le O(t/k)D/k^2$.

## 7. From pair errors to pressure

One can skip the scalar row and the last gluing calculation of PP.
Differentiate the minimized log partition average in the common
strength $p$ of the real constraints. For $p<1$ all entries are
positive. The centered minimizing fields are unique by positive
variance of any nonzero sum of centred unary functions under a
full-support law. Their Hessian is invertible on that subspace, so
the implicit function theorem applies. The field derivatives drop
out by stationarity. For a real edge $e$, its contribution is
$$
 -\frac{E_{i,j} M_e(i,j) \exp(b_{ex}+b_{ey}+\sum_{B\ni e}\psi_{Be})}
        {E_{i,j} (1-pM_e(i,j))\exp(b_{ex}+b_{ey}+\sum_{B\ni e}\psi_{Be})}.
$$
As in PP §6 the pair fields have total mean absolute size at most
$C\sum_{B\ni e}\|E_{Be}\|_1$. The pair soft sup norms and field
sup norms are $O(t/k)$, and the denominator stays bounded away from
zero. Replacing the fields by zero and the interactions by the
matched ordinary ones changes this ratio by at most
$C\sum_{B\ni e}\|E_{Be}\|_1$ by the mean value inequality.
The new ratio is the ordinary derivative contribution by relabelling
one end. Hence
$$
 |F'(p)-(F^0)'(p)|\le C U \le O(t/k)D/k^2.
$$
Integrate from zero, where both pressures vanish. The limit and
switch argument of PP §6 now give the claimed linear threshold.

## 8. Suggested order of independent checks

1. Check PP alone, particularly the mark on a real edge used in
   several bags and the charge for the ordinary coefficient in (3).
2. Verify the structural accounting at (10)–(11) of PP and §1 here.
   An uncompressed spoke to a private interior is never an ordinary
   growth step from an unconditioned hub.
3. Audit the nested cluster enumeration in §3 and the subtraction
   in (12). The two places where a constant per **occurrence** must
   become a constant per counted site are the singleton powers and
   the independent hub copies. Verify the placements in §5 starting
   with a mark in a denominator term.
4. The local balance, log projection and pressure identities can be
   developed independently of the enumeration. An alternative to
   differentiating fields in §7 is to use both minimizing fields as
   trial fields for a difference quotient and pass to the limit.

The comparison must be uniform in $p<1$. No bound involving
$1/(1-p)$ is used.

## 9. Reproduction and status

From the repository root run

```sh
lake build Outerplanar.Wecc.Dichotomy.PairBudget
python3 -B Outerplanar/Wecc/check_linear_minor.py
```

[PairBudget.lean](Dichotomy/PairBudget.lean) checks two consequences
used above. For `absorb` use $D/k^2$ as the discrepancy argument,
$A\ge1$ bounding the unsuppressed coefficient of $U$ in the field
inequality, and $\varepsilon=Ct/k$ dominating all small coefficients.
It suffices to take $8 A\varepsilon\le1$. For `ratio_le` take the two
exponentials in §7 as weights, the matching as numerator test and
$1-pM_e$ as denominator test. The bounds $1/2$ and $2$ there follow
by taking $k/t$ sufficiently large. Neither lemma establishes the
cluster estimates.

The [NumPy script](check_linear_minor.py) sums all assignments of a
five-vertex rim, hub and attached triangle. It balances by iterative
proportional fitting and checks the two directed messages, density
gluing, strip elimination, (12) and the derivative in §7, including
a virtual seam in half the systems. A separate four-site test checks
the connected sum against its Kruskal grouping with hard zeros.
These are finite checks of identities. The main unverified step
is the uniform estimate over the nested expansions in §§3–6.
