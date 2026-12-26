# Exact weighted ECC for the stars of K₃,₃, A and A⁺

26 December 2026. Research proof with finite certificates by Codex. Awaiting independent
review and Lean formalization. This addresses the sporadic blocks in the $K_{2,4}$-minor-free
program. The full minor-free statement remains open here.

## Statement

Use the bipartition $p_0,p_1,p_2$ and $q_0,q_1,q_2$ of $K_{3,3}$.
Add $p_1p_2$ to obtain $A$, then add $q_1q_2$ to obtain $A^+$.
Allow any subset of the following edges to be replaced by internally disjoint paths
of arbitrary lengths.

| Graph | Edges | Conclusion proved below |
|---|---|---|
| $K_{3,3}$ | all three at $p_0$ | WECC for every $k\ge4$ |
| $A$ | all three at $p_0$ | WECC for every $k\ge4$ |
| $A^+$ | $p_0q_0$ | WECC for every $k\ge4$ |

This includes no replacements. The four-colour case of $A^+$ is handled separately in §6.
The [ear closure](Hanging.lean) permits arbitrary xy-outerplanar strips on these
edges. Use the path bounding the face incident to the auxiliary edge xy in the augmented
strip, then add the remaining faces as ears along edges. If xy is already present,
keep it and add ears. The same closure permits decorations on the other edges.

The proof extends the three-root method of the local R19B work on $K_{3,3}$.
The four-colour argument for $A^+$ follows R15B with a smaller enumeration.
The new steps are to put the extra edge **inside the root set**, use a single-list
inequality for the other extra edge, and preserve just the endpoint marginals
when treating a strip. At four colours the entropy comparison needs averaging
over the third root. The same idea of averaging also strengthens the path induction.

Run `python3 Outerplanar/Wecc/check_star_strips.py` with NumPy and assertions enabled.
The [checker](check_star_strips.py) needs no local research files. Section 7 specifies its
finite proof obligations.

## 1. Factorization

Write $Z$ for the sum of products of positive vertex weights over proper list
colourings, $g_v$ for the geometric mean on the $k$ colours at $v$, and $P$ for
the ordinary $k$-colouring count. We want $Z\ge P\prod_v g_v$.

Throughout §§1–5 assume $k\ge5$ when treating $A^+$.
Label the lists at $(p_1,p_2,p_0)$, in this order, by the construction in
[K33Label.lean](K33Label.lean). A colour shared by the first two lists has
the same label in both. Use triples $t=(x,y,z)$ of labels, requiring $x\ne y$
on $A,A^+$. These triples give proper root colourings even if the lists differ.
We may discard any additional root colourings. Put
$n=k-|\{x,y,z\}|$ and $I=[z\notin\{x,y\}]$.

The pieces after removing the roots are single $q$ vertices, each with its
possible path to $p_0$, except that $q_1q_2$ is a single edge piece on $A^+$.
For a path with $m$ internal vertices let

$$
 A_m=((k-1)^{m+1}-(-1)^{m+1})/k,\qquad D_m=A_m+(-1)^{m+1},\qquad r_m=D_m/A_m .
$$

These count paths between different and equal endpoint colours respectively.
Thus $r_0=0$, $\rho=r_1=(k-1)/(k-2)$, and
$r_2=1-1/(k^2-3k+3)\le r_m\le\rho$ for $m\ge1$.
The ordinary extension counts $W_j^0(t)$ are $A_m(n+r_m I)$ for a single piece
and $n(n-1)$ for the edge. They are positive in the stated ranges.

Give triples mass $N(t)=\prod_j W_j^0(t)$ on the allowed support, zero elsewhere.
Then $\sum N=P$ and $\nu=N/P$ has uniform marginals by label symmetry.
For each piece it suffices to prove, with $W_j$ the weighted extension count
excluding the root weights,

$$
 E_\nu\log W_j\ \ge\ E_\nu\log W_j^0+\sum_{v\in j}\log g_v. \tag{1}
$$

Indeed apply weighted AM–GM to the sum for $Z$ divided termwise by $\nu(t)$.
The ordinary terms cancel since $\prod W_j^0/\nu=P$. This is the argument of
[K33Crit.lean](K33Crit.lean) with the root edge incorporated into the support.

## 2. Kept edges and the adjacent pair

### One list suffices for the pair

Fix $t$. Extend the two weight vectors of $q_1,q_2$ by zero to the union of
their physical colour sets, also zeroing colours forbidden by the roots.
The extension count is

$$
 B(u,v)=(\sum u)(\sum v)-u\cdot v\ \ge\ \sqrt{B(u,u)B(v,v)}.
$$

Normalize each sum to 1. Cauchy–Schwarz gives $1-u\cdot v\ge1-ab$ for the
two Euclidean norms $a,b\le1$. Squaring leaves $(a-b)^2\ge0$.
Apply this **before** averaging logarithms. Two applications of (1) for
duplicated lists with duplicated weights suffice. Hence we only have to study
the colours $X(t)$ forbidden by the roots on one $k$-set, with
$f(X)$ the logarithm of either the remaining weight sum or the remaining
ordered distinct-pair weight sum. Call these arities $h=1,2$.

For the ordinary exclusion $X^0=\{x,y,z\}$ on that same set (under any
identification with the labels), AM–GM over the remaining ordered choices gives

$$
 E f(X^0)\ge E\log (n)_h + h\log g,
$$

where $(n)_h$ is a falling factorial. Each position is marginally uniform.
It thus suffices to prove $E f(X)\ge E f(X^0)$, or directly the preceding
lower bound with $X$ on the left.

### Local enumeration

For each colour record its set of occurrences (position, label) in the three
root lists. It is excluded if the triple hits any occurrence. Enlargements of
these sets only decrease $f$. Recall the rows of [K33Label.lean](K33Label.lean).

* On a plain label, distinct colours have disjoint position sets. Enlarge the
  nonempty ones to partition the three positions. This gives the empty row,
  one full colour $S$, any of three splits into two, or three singleton colours.
* A block on labels $a,b$ has rows $(e,e,f),(f,g,g)$. Keep the subset of
  these colours on the tested list. Without $f$ use two plain rows. Otherwise
  the possibilities are $f,ef,fg,efg$.

These rows use at most $k$ colours. Fill any unused colour by changing an empty
row to $S$ or $f$ to $ef$. While a colour is unused some unit uses fewer
colours than rows, so one of these moves exists. Thus we need only multisets
using exactly $k$ rows and $k$ colours. There are 27, 50, 104 nonconstant
multisets at $k=4,5,6$ respectively. The all-$S$ case is ordinary.

### A sufficient condition using sets of at most three colours

Use unnormalized masses. For a nonempty set $J$ of at most three colours write

$$
 \Delta_J=\sum_t N(t)\big([J\subseteq X^0(t)]-[J\subseteq X(t)]\big).
$$

For arity one it suffices that all $\Delta_J\ge0$. Indeed the nonconstant
Möbius coefficients of $f$ are nonpositive by the power series of
$\log(1-u)$ after normalization. For arity two also require

$$
 (k-2)\Delta_{ijl}\le\Delta_{ij}+\Delta_{il}+\Delta_{jl}. \tag{2}
$$

To see this, write $f(X)=\sum_{J\subseteq X} c_J$. Deletion decreases $f$,
and its second differences are nonpositive, even after one previous deletion.
For two tested weights $u,v$ let $s,E$ be the sum and unordered pair sum on
the remaining colours. The needed product difference is

$$
 (E+us)(E+vs)-E(E+(u+v)s+uv)=uv(s^2-E)\ge0.
$$

Hence $c_i,c_{ij}\le0$ and $c_{ijl}\le-c_{ij}$ for every constituent pair.
Each positive triple term $c_{ijl}\Delta_{ijl}$ is bounded by the sum of
$-c_{ij}\Delta_{ij}/(k-2)$ over its pairs by (2). Each pair occurs $k-2$
times. Thus $\sum_{J\ne\emptyset} c_J\Delta_J\le0$, as required.

### Laws verified

Ignore constant factors $A_m$. For a kept single in $K_{3,3}$ or $A$ the law
is proportional to $n(n+rI)(n+r'I)$ on its support. For $A^+$ the law for
the pair is $n(n-1)(n+rI)$ with $x\ne y$. For the kept single of $A^+$
use the latter at $r=0$. After clearing normalization, (1) for a fixed kept
piece is multi-affine in the other ratios. Test each at $0,\rho$.

The checker proves the sufficient conditions from $k=6$ for the first two
graphs and $k=7$ for $A^+$. Below these cutoffs it proves (1) directly by
conditional entropy on the enumerated multisets, down to 4 for the first two
graphs and 5 for $A^+$. This finishes every kept piece.

**Additional application.** The same proof gives (1) for the common edge $cd$
of unsubdivided $B^+,C^+$ for $k\ge5$, with both ends seeing all three roots.
Order the roots $(f,e,g)$, with no edge constraint. The mass is $n(n-1)w$.
For $B^+$ the other piece is an edge whose ends see $(f,e)$ and $(e,g)$,
so $w=(k-|\{x,y\}|)(k-|\{y,z\}|)-n$. For $C^+$ the other piece is a
triangle with one root per vertex. Inclusion-exclusion gives
$w=(k-1)(k-2)(k-3)+(k-2)([x\ne y]+[x\ne z]+[y\ne z])-[n=k-3]$.
The cutoff is 6 for both. The remaining pieces and the four-colour cases are treated
in [PlusCores](PlusCores.md).

## 3. A path piece and its endpoint law

Fix a single piece with $m\ge1$. Let $M$ be its list at $q$ and $L$ the list at
$p_0$. Write $F_j$ for the set of physical colours at label $j$ in the first
two root lists. The $F_j$ are disjoint and have size one or two. Write $l(z)$
for the colour of $L$ with label $z$. A useful compatibility of the chosen
labelling is

$$
 F_j\cap L\ne\emptyset\quad\Longrightarrow\quad l(j)\in F_j.
$$

This holds on plain rows. In a block $(e,e,f),(f,g,g)$ the first fibre
is disjoint from $L$ and the second contains $g=l(b)$.

Choose a bijection $\kappa$ from labels to $M$. For every nonempty
$F_j\cap M$ pick a member as $\kappa(j)$, preferring $l(j)$ when present
in the intersection. On remaining labels first use $l(j)$ whenever still
available, then complete arbitrarily. Put $\sigma(l(j))=\kappa(j)$.

**Short paths.** The arrows of $\sigma$ consist of loops and vertex-disjoint
directed paths of at most three edges. Indeed, for any moved common colour
$u=l(j)\in M$ either its image is outside $L$ or its preimage is outside $M$.
If $F_j$ meets $M$, it must miss $L$, since otherwise $u$ would have been
preferred and fixed. This gives the first alternative. Otherwise $u$ must already have been picked from some $F_i$.
Then $l(i)\in F_i\cap L$, and $l(i)\notin M$ since it would have been
preferred over $u$. This proves the second alternative. The middle vertex
of a four-edge path and every vertex of a nontrivial cycle violate the property.

### Reference choice at q

In ordinary colours choose $j\notin\{x,y\}$ proportionally to
$r=r_m$ at $j=z$ and 1 elsewhere. Call this law $p_t^0$. Its normalizer is
$n+rI$. Let $C(t)$ denote the product of the **other** ordinary factors
(including the root restriction), up to a global constant. Then the
unnormalized joint masses of $(t,j)$ are

$$
 C(t)[j\notin\{x,y\}]\big(1+(r-1)[j=z]\big). \tag{3}
$$

Write $X$ for the sum of $C(x,y,0)$ over $x,y$ avoiding 0 and $Y$ for the
sum over $x,y$ avoiding 1. With $s=X/Y$, the law of $(z,j)$ is uniform off
the diagonal and uniform on it, with diagonal to off-diagonal cell ratio
$R=sr$. The checker gives

| $k$ | range of $s$ |
|---|---|
| 4 | $[1/3,4/3]$ |
| 5 | $[1/2,\rho]$ |
| $\ge6$ | $[(k-1)/(k+1),\rho]$ |

In particular $Y>0$. The other ratios enter $C$ multi-affinely and can again
be tested at $0,\rho$ by cross multiplication.

### Sufficient transport

It suffices to choose laws $p_t$ on labels $j$ such that $\kappa(j)$
avoids the first two actual root colours, the joint marginal of $(z,j)$
is the one from (3), and

$$
 E_\nu H(p_t)\ge E_\nu H(p_t^0). \tag{4}
$$

Indeed write $U(c,d)$ for the weighted path count with those endpoints
(excluding endpoint weights). The log-sum inequality gives
$E\log W\ge E H(p_t)+\log g_q+E\log U(l(z),\kappa(j))$.
Section 5 bounds the last term below by the ordinary average plus the
internal log geometric means. The ordinary entropy and ordinary path term
add to $E\log W^0$, proving (1).

## 4. Exposed rows

For $k\ge7$ we can instead compare the actual sum to the reference sum
directly, then use $p_t^0$ in the latter. For $4\le k\le6$ we construct (4).

Call a row exposed if it contains two colours of $M$. One is primary,
the other displaced to an empty label by $\kappa$. We may enlarge the
forbidden sets as follows. Let each singleton primary be forbidden in both
positions of its row. Place each colour outside the fibres into both
positions of its assigned empty row. Leave the rows assigned displaced
colours empty. Index colours by $\kappa^{-1}$. Thus each of $p$ exposed rows
has its primary on one side and a displaced colour on the other. There
are $p$ corresponding empty labels and $k-2p$ singleton rows. Only the number
of exposures of each orientation matters by simultaneous permutation of
labels. If $p=0$ the reference is feasible.

**Small cases.** For fixed $z$ take the row sums of (3) over $j$ as the
prescribed masses of $(x,y)$, and its column sums over $(x,y)$ as the
prescribed masses of $j$. Use the enlarged exclusions above. The checker
constructs exact feasible transports for each $z$ with

$$
 E_\nu H(p_t)\ge E_\nu\log(k-|\{x,y\}|)\ge E_\nu H(p_t^0).
$$

The first inequality is checked **after averaging over $z$**, whose marginal
is uniform. Some separate inequalities at four fail. To extend from the
corners of the parameter box, interpolate the **unnormalized** transports
multi-affinely, taking $r\in[r_2,\rho]$ for this piece and other ratios in
$[0,\rho]$. Both prescribed marginals and the unnormalized comparison with
log support interpolate exactly on the right. The left side is concave in
the masses by the perspective of entropy, so the inequality persists.

**Larger cases.** Fix $z$ and use positive weights
$\omega_j=w_q(\kappa(j))U(l(z),\kappa(j))$. The log of the weight sum after
deleting at most two labels has nonpositive singleton and pair coefficients
as in §2. It suffices that every singleton and pair is deleted with at most
its reference mass, conditionally on $z$. For a fixed triple let $a,b,c,d$
denote the four possible masses $C(t)(n+rI)$ at
$(z,z,z),(z,y,z),(x,x,z),(x,y,z)$ respectively, with distinct letters
denoting distinct labels. The first two coordinates are symmetric.

Only a displaced colour needs consideration. Suppose it belongs to row $i$
and was assigned empty label $j$. Its singleton deficit (reference minus
actual) for $z=i,j,$ or another label respectively is

$$
 -a-(k-3)b+c+2(k-2)d,\qquad a+(2k-3)b-c-(k-2)d,\qquad b+(k-2)d .
$$

For example at $z=i$ it is deleted in one position at $i$ with mass
$a+(k-1)b$, compared with either position at $j$ of mass $2b+c+2(k-2)d$.
Paired with its primary the deficits are $2b-a,2b-c,2d-c$ respectively.
For a pair with another colour, simultaneous deletion requires the opposite
position at a different row. The actual mass is at most one of $b,d$,
while the reference has either $2b$ or $2d$. Thus also check $2b-d,2d-b$.
These seven inequalities hold by the polynomial checks in §7. This proves
the log comparison, allowing use of the reference entropy and endpoint law.

## 5. Path inequality

For a bijection $\sigma:S\to T$ of endpoint lists let $\lambda^R_\sigma$
give each cell mass proportional to $R$ on the graph of $\sigma$ and 1
elsewhere. We need

$$
 E_{\lambda^R_\sigma}\log U\ge
 \frac{R\log D_m+(k-1)\log A_m}{R+k-1}
 +\sum_{\rm internal}\log g_v,\qquad R=s r_m. \tag{5}
$$

For $k\ge5$ use [wStarCert_of_five](WheelSmall.lean) and [ch](ChainCH.lean).
They cover $m=1$ up to at least $\rho^2$, and $m\ge2$ for
$s\in[(k-1)/(k+1),(k-1)/(k-3)]$, for any bijection without nontrivial
cycles. Only $k=5$, $m\ge2$, $1/2\le s\le2/3$ needs an extra step.
For $k=4$ prove (5) for short paths of arrows as in §3 and the full
interval $1/3\le s\le4/3$.

**Base at four.** For $m=1$ check $R=1/2,2$ by conditional entropy.
Enumerate all decompositions of four arrows into loops and paths of
lengths 1 to 3. Enumerate the intersection of the internal list with
their vertices, filling the list with new colours. For each endpoint pair
require the middle colour to avoid both, with overall uniform marginal.
Compare entropy to log 3 on graph cells and log 2 off them. With four loops
and identical lists this is ordinary. Interpolation in $R$ follows after
multiplying (5) by $R+k-1$.

**Induction.** We give the extension of [the free-row step](ChainFR.lean).
Let $L'$ be the last internal list and $t=r_{m-1}$. For each colour $c\in S$
choose a nonnegative matrix on $T\times L'$ vanishing on equal colours.
The special row is $\sigma c$ and special column $\sigma' c$. If $L'=T$
take $\sigma'=\sigma$, otherwise take a bijection $S\to L'$ fixing common
colours. Both preserve the short-path condition. Required line sums in
special-first order are

$$
 (s(k-1),t+k-2,\ldots,t+k-2),\qquad
 (t(k-1),s+k-2,\ldots,s+k-2).
$$

The ordinary matrix $C$ is zero on its diagonal, $s$ elsewhere in row 0,
$t$ elsewhere in column 0, and 1 otherwise. Write $\mathrm{Ent}(M)=-\sum M_{ij}\log M_{ij}$.
It suffices that the sum of the entropies of the $k$ matrices is at least
$k\,\mathrm{Ent}(C)$. Indeed normalize the matrices together to get a law on
$(c,d,e)$. The $(c,d)$ marginal has ratio $s(k-1)/(t+k-2)=sr_m$, and
$(c,e)$ has ratio $t\phi(s)$ with $\phi(s)=(k-1)/(s+k-2)$.
The log-sum bound on the last internal colour contributes its log geometric
mean and $H(e\mid c,d)$, at least the ordinary value by the entropy condition.
The ordinary conditional probabilities are exactly the normalized rows of
$C$, so this step is tight for ordinary lists and unit weights. Apply (5)
to the remaining path with $s'=\phi(s)$. At four this stays in $[1/3,4/3]$.
At five the extra interval maps inside the existing range and
$\rho\phi(s)\le\rho^2$ for the one-vertex base.

When $L'=T$ use $C$. Otherwise the required zeros are a matching of size
at most $k-1$. Number the remaining rows and columns separately. When the
special row and column are matched to each other use $C$. The four other
possibilities are contained in the following zero patterns.

| Incidence of special row, column | Pattern | Zeros |
|---|---|---|
| neither | C0 | $(i,i)$ for $i\ge1$ |
| row only | H1 | $(0,1)$ and $(i,i)$ for $i\ge2$ |
| column only | H2 | $(1,0)$ and $(i,i)$ for $i\ge2$ |
| both, separately | H3 | $(0,1),(1,0)$ and $(i,i)$ for $i\ge3$ |

Let $u,v,w,z$ be attainable entropy gains over $C$ for H1, H2, H3, C0.
The counts of H1 and H2 agree since each special coordinate visits
$T\cap L'$ equally often. If either occurs, there is at least one pair,
and at most $k-2$ H3 rows. Otherwise at least one C0 occurs because the
matching misses a row. Thus it suffices that

$$
 u+v,\quad u+v+(k-2)w,\quad z,\quad z+(k-1)w\quad\text{are nonnegative}.
$$

The checker verifies these simultaneously over the required rectangles
of $s$ and $t\in[r_2,\rho]$. This completes the path induction and (1).

## 6. Four colours on $A^+$

When $p_0q_0$ is replaced by a path, adding back the edge preserves the
ordinary count. Identifying its ends would create a $K_5$. The added edge
can only decrease the weighted list count. With the edge present the path
is an ear, so it suffices to handle the unsubdivided graph. Its ordinary
count is $24\cdot4=96$. The clique $p_1,p_2,q_1,q_2$ uses all four colours
and the two remaining vertices choose from disjoint pairs.

Reduce the lists by renamings that weakly decrease $Z$, moving weights along
with colours. For any **connected component** of the support of a colour,
we can rename it throughout that component to a colour missing everywhere
on the component. Indeed reverse the change in any new proper colouring.
No neighbour outside the component held the old colour, so this is a
weight-preserving injection. If the new colour occurs just across the
boundary, the sum of the sizes of edge-list intersections strictly increases.
This integer is bounded. Apply such moves until none is possible.

Now a singleton component is impossible. Its neighbours miss that colour
and have lists of the same size, so a replacement exists. Any support
meeting both sides is connected since all cross edges are present. The only
remaining one-sided possibilities are the two internal edges. Consequently
all supports are connected, and any two disjoint ones would be adjacent,
again giving a move. Thus the supports form a multiset of pairwise intersecting
sets, each either meeting both sides or equal to an internal edge.

The checker builds all such multisets by filling the first vertex still
requiring colours, in increasing mask order with repetitions for that vertex.
It keeps one representative under swapping sides and swapping the two ends
of either internal edge. Four colours in the union give the ordinary case.
For each of the other 2,338 representatives do the following.

1. Give the clique 24 equiprobable proper assignments with uniform marginals.
   Choose the first colour uniformly. In each subsequent list delete its
   partner under a bijection from the first list fixing common colours, then
   recurse on the smaller clique. Each colour is deleted with equal
   probability, which proves uniformity by induction.
2. For each clique assignment allow all pairs on $p_0,q_0$ avoiding their
   neighbours and different from each other. The checker constructs a transport
   with uniform marginals on both of these lists and average conditional
   entropy exceeding $\log4$ by at least 0.02755.

The resulting law has entropy at least $\log96$ and all vertex marginals
uniform. Weighted AM–GM finishes the proof.

## 7. Certificate details and handoff

* `transport` proposes a matrix by iterative scaling and rounds it. Exact checks
  require nonnegative Python integers on allowed cells, the prescribed row
  totals and every prescribed marginal. A row of total $M$ with entries $n_i$
  contributes $M\log M-\sum n_i\log n_i-M\log(\text{comparison size})$.
  Decimal natural logarithms are correctly rounded to 40 significant digits
  on integer inputs in $[1,10^{40}]$. Taking one unit outward at 15 decimal
  places covers that rounding and truncation. The proposals need no accuracy
  assumption. The smallest lower bounds exceed 0.012 for kept singles,
  0.087 for duplicated pairs, 0.044 for the averaged exposed cases and
  0.0083 for the short-chain base.
* `patterns` enumerates the selected colours from every multiset of up to three
  units touching them. No other unit matters. At most six labels are needed.
  `tests` counts hits by inclusion-exclusion over nonempty subsets of each
  colour's occurrences. Occurrences are disjoint, so two constraints on the
  same position are impossible. The law has degree at most five in $k$ at
  fixed equality pattern after clearing $(k-2)$ per free ratio. Fixing at least
  one position leaves at most two free, whose equality pattern counts are
  polynomials of degree at most two. Even with (2) the degree is at most eight.
* `ratios` and `dom` use the same corner reduction. The cofactor has degree at
  most four, the cleared current factor at most three, and the remaining
  multipliers give degree at most eight. Each tail check takes ten consecutive
  values starting at the claimed cutoff and checks all initial forward
  differences through order nine. These are the coefficients in the
  nonnegative binomial basis $\binom{k-k_0}{i}$ for integer $k\ge k_0$.
* `peeling` checks rational matrices at the corners of seven rectangles for
  four and one for five. Bilinear interpolation preserves zeros and line sums.
  Entropy is concave. Interpolating the reference entropy can lose at most
  $(k-1)((b-a)^2/a+(d-c)^2/c)/8$ per matrix on $[a,b]\times[c,d]$
  by the second derivative of $x\log x$. Subtract this before testing the
  four gain combinations at each corner.
* For Lean, first generalize the criterion in [K33Crit](K33Crit.lean) to
  a restricted root support. Reuse [K33Label](K33Label.lean) and isolate the
  short-path consequence in §3. The conditional transport certificate needs
  arbitrary prescribed column masses. In [ChainFR](ChainFR.lean) expose the
  summed entropy premise in the coupling step so that individual negative
  gains are allowed. The four-colour base needs only the restricted arrow
  structures. The reversed Cauchy inequality and (2) are independent of the
  path induction.
