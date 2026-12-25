# A connected boundary for the ordinary-minor threshold

24 December 2026. **Proved in Lean** (`edgeEstimate_of_not_minor`, `wecc_of_not_minor_log`,
`wecc_of_not_minor_explicit` in [Minor.lean](Dichotomy/Top/Minor.lean)). The argument is by Codex.
Claude reviewed it and formalized it on 25 December; §6 lists where the Lean proof differs.
This note builds on
[QuadraticTopological.md](QuadraticTopological.md), abbreviated QT.
The existing Lean proof of the quadratic threshold is independent of this
argument. Only ordinary minors are treated here.

## 1. Result

Let $t\ge2$, $q=3t+2$ and suppose the finite simple graph $G$ has no
$K_{2,t}$ minor. The following bounds hold.

* For $k\ge10^8 q$ the [edge estimate](Dichotomy/Gibbs.lean) holds with
  $C=200000q$. In particular the cavity error is $O(t/k)$ already for $k$
  of order $t$.
* Weighted $k$-ECC holds if also $k\ge 197 C (1+\log k)$. Consequently
  both weighted and ordinary uniform thresholds are $O(t\log(t+1))$.

The lower bound in [Lower.lean](Dichotomy/Top/Lower.lean) is linear.
QT needed $k$ of order $t^2$ in two separate places. We remove the
first loss by bounding the effect of changing **all future labels together**
and use the harmonic estimate already implicit in the labelling proof
for the second. The logarithm in the second claim is still a loss.

## 2. A connected elimination order

Work in a connected component containing the tested edge $xy$. One
can combine components at the end by taking products of balanced laws.
Process vertices by decreasing distance to $\{x,y\}$, breaking ties
arbitrarily, leaving $x,y$ last. Write $S$ for the current active set,
$u$ for the vertex about to be eliminated and $Q=S-\{u\}$.

1. Every nonempty remaining set is connected. All shortest descent paths
   from a remaining vertex are present, and $xy$ joins the roots.
2. The number of remaining real neighbours of $u$ is at most $2t$.
   If $u$ is in layer $d\ge1$, contract the ball through layer $d-1$.
   Each other neighbour of $u$ in layer $d$ gives a distinct common
   neighbour of $u$ and the contracted vertex, so there are fewer than
   $t$ of these. For neighbours in layer $d-1$ use the ball through
   $d-2$ if $d\ge2$. For $d=1$ there are at most two roots.
3. The order is a [cell list](Dichotomy/Top/Order.lean) with parameter
   $q$. Contract $Q$ to a single vertex $*$ and delete the direct edge
   $u*$ if present. By Menger there is a separator $X$ of size less
   than $t$ between $u$ and $*$, since otherwise the disjoint paths of
   length at least two give the excluded minor. All of $X$ has been
   eliminated. Lift the component of $u$ after removing $X$ back to
   $G$. Its only possible outside neighbours are $X$ and the direct
   neighbours of $u$ in $Q$. Indeed every other edge from the component
   to $Q$ would still connect it to $*$. This proves the cell property.
4. For **any fixed nonempty tail** $T$ of this order (including the
   singleton $\{y\}$ if $x$ precedes $y$ last), contract $T$ to $*$,
   discarding loops and parallel edges. Denote this graph by $G/T$.
   It is a minor of $G$. Each prefix before $T$ is still a cell list
   in $G/T$ since the old cells are disjoint from $T$ and their boundary
   sizes can only decrease. The same observations apply when just
   processing a prefix ending before a specified vertex.

In particular all [walk bounds](Dichotomy/Top/Walks.lean) apply both
in $G$ and in these contracted graphs. The contraction is used **only
for counting**. The actual pin labels of $T$ remain independent
coordinates of the original function.

## 3. Two simultaneous invariants

Use QT §§2–5 with
$$
 \alpha=1/8,\qquad r=48/k,\qquad z=33r=1584/k,\qquad
 \beta=8zt.
$$
In particular $16zq\le1$, $\beta\le 1/128$. Start with positive
admissible matrices and a balanced law. At each stage the unnormalized
marginal is $\exp F$ times the remaining real edge factors. Recall
$$
 F=E_u F+b_u(x_u)+H,\quad b_u=E_Q(F-E_u F),\quad
 s=e^{b_u}/E_u e^{b_u},\quad
 I=E_u s e^H \prod_{i\in N} P_{ui},\quad
 F'=E_u F+\log E_u e^{b_u}+\log I ,
$$
where $N$ is the set of real neighbours of $u$ in $Q$. The matrix
arguments are $x_u,x_i$. We use $D_B$, $K_B$ and $d_B=\alpha D_B$ for
nonempty $B$ exactly as in QT (7)–(11). The star in $G/T$ is distinct
from the convolution operation on nonnegative arrays.

The first invariant is unchanged. For distinct active vertices
$$
 W_{ij}:=\sum_{B\supseteq\{i,j\}}d_B(F)
 \le r(R_{ij}-e_{ij}).                                           \tag{1}
$$
Here $e$ is the adjacency indicator of $G$. The symmetric matrix $R$
starts at $e$ and updates by $R'_{ij}=R_{ij}+zR_{iu}R_{uj}$.

For the second invariant fix a future tail $T$ as above and two arbitrary
assignments $\tau_0,\tau_1$ on **all** of $T$. Put $U=S\setminus T$ and
write $\delta F=F(\cdot,\tau_1)-F(\cdot,\tau_0)$ as a function on $U$.
For $i\in U$ set
$$
 Y_i=\sum_{B\subseteq U:\ i\in B} d_B(\delta F)
 \le R^T_{i*}-e^T_{i*}.                                         \tag{2}
$$
This sum includes the singleton. $R^T$ follows the same recurrence
on $G/T$, with $e^T$ its adjacency indicator. In particular
$e^T_{i*}$ is one if there is any real edge from $i$ into $T$, regardless
of multiplicity. On pairs in $U$ we have $R^T_{ij}=R_{ij}$ since
only vertices outside $T$ have been eliminated.

Both invariants hold initially by additivity of the fields. Maintain
(2) for all future tails and all pairs of assignments until the relevant
tail is reached. No sum over tails or assignments is ever taken.

**Payoff before a step.** Take $T=Q$ in (2). Only $u$ is left outside
$T$, so the bound $R^T_{u*}-e^T_{u*}\le\beta$ bounds the rectangular
difference of $F$ between any two labels at $u$ and any two entire
pin assignments. Averaging the reference label and assignment gives
$$
 \|H\|_\infty\le\beta .                                          \tag{3}
$$
This replaces QT (5). No factor $k$ is lost in going from an average
to a maximum here.

Let $a_B=d_{B\cup\{u\}}(F)+r\sum_{i\in N}{\bf1}_{B=\{i\}}$ for
nonempty $B\subseteq Q$ and $a_\varnothing=0$. As in QT, write $m_0$
for total array mass, $m_i$ for mass containing $i$, and
$A_i=m_i(a)=W_{ui}+re_{ui}\le r R_{ui}$. By (1) and QT (2),
$$
 m_0(a)\le r[8zq(t+q)+q]\le1/128.
$$
Indeed $t+q\le2q$ and $16zq\le1$. This use of the outgoing sum still
has its factor $r$. By [density_bounds](Dichotomy/Top/Dens.lean),
$|\log s|\le2\beta+16q/k$, so $s\le2$. These are all the smallness
assumptions for QT §§4–5. Thus QT (15) proves (1) for the next step.

## 4. Proof of the second invariant

For this update take any $T$ strictly inside the remaining pins, so
$u\in U$ and $i\in U-\{u\}$ survives outside $T$. For a fixed assignment
to $T$ use the QT norms only on the free pins $U-\{u\}$. Restriction
cannot increase any of the corresponding norms since the other
coordinates were already maximized over. Define
$$
 L_i=\sum_{B\subseteq U:\ i,u\in B}d_B(\delta F).
$$
From the exact update,
$$
 Y'_i\le Y_i-L_i+\alpha\,m_i(D(\delta\log I)).                   \tag{4}
$$
Indeed $E_u$ commutes with differences on surviving coordinates, and
averaging $u$ is bounded by taking a maximum over this spectator.
The scalar in the update drops out. We will prove
$$
 \alpha\, m_i(D(\delta\log I))
 \le L_i+33 A_i(e^T_{u*}+Y_u).                                   \tag{5}
$$

We give the constants, to keep track of the coefficient of $L_i$.
Write $H_\lambda=(1-\lambda)H(\cdot,\tau_0)+\lambda H(\cdot,\tau_1)$,
$0\le\lambda\le1$. Whenever the incident real factors are fixed at one
assignment, put $J_\lambda=e^{H_\lambda}\prod_{j\in N}P_{uj}$ using
that assignment. Set $I_\lambda=E_u[sJ_\lambda]$. For purposes of
bounding norms, real factors whose other endpoint is pinned cost at
most $1+4/k$ in sup norm and have no nonempty differences. QT (9)–(13)
give uniformly
$$
\begin{aligned}
 m_0(K(J_\lambda))&\le2,&
 m_i(K(J_\lambda))&\le2 A_i,\\
 m_0(D(I_\lambda-1))&\le1/4,&
 m_i(D(I_\lambda-1))&\le4 A_i.
\end{aligned}                                                    \tag{6}
$$
Here $K_B(H_\lambda)\le d_{B\cup\{u\}}(F)$ for $B\ne\varnothing$
by restriction and convexity, and $\|H_\lambda\|_\infty\le\beta$.
The empty entry in the second line uses the same column bounds as QT,
including for neighbours fixed inside $T$. The weighted average $E_u s$
is taken with the same $s$ at both assignments, because $b_u$ was
computed by averaging over **all** pins before restriction.

For any $I_\lambda$ in (6) the geometric and logarithmic series give
$$
 m_0(D(1/I_\lambda))\le2,\qquad
 m_i(D(1/I_\lambda))\le8 A_i,\qquad
 m_i(D(\log I_\lambda))\le8 A_i.                                 \tag{7}
$$
Indeed the total geometric series costs at most $4/3$, and marking
one factor in a power costs at most
$\sum_{n\ge1}n(1/4)^{n-1}=16/9<2$ times its single mass.
For two arrays the single mass of their convolution is at most the
single mass of each times the total mass of the other, summed in both
orders.

**Case 1.** If $u$ has any real neighbour in $T$, apply (7) separately
at the two endpoints with their own matrices. The difference costs at
most $16 A_i$ in single mass. After multiplication by $\alpha$ this is
$2 A_i$, which suffices for (5) because $e^T_{u*}=1$. The number of
neighbours in $T$ does not appear in this charge.

**Case 2.** If $u$ has no real neighbour in $T$, the real factors are
the same at both endpoints. Now
$$
 \delta H=(1-E_u)\delta F,\qquad
 m_0(K(\delta H))\le Y_u,\qquad m_i(K(\delta H))\le L_i.           \tag{8}
$$
For the empty entry use $\|(1-E_u)\delta F\|_\infty\le
d_{\{u\}}(\delta F)$. For each nonempty set $B$ of free pins, use
$K_B((1-E_u)\delta F)\le d_{B\cup\{u\}}(\delta F)$ exactly as in
QT (10), including the anchor exchange. Summing gives (8).

Differentiate along the segment. Set $B_\lambda=E_u[sJ_\lambda\delta H]$.
By the product rule for the arrays, (6), (8) and $s\le2$,
$$
 m_0(D(B_\lambda))\le4Y_u,\qquad
 m_i(D(B_\lambda))\le4(L_i+A_iY_u).
$$
The empty entry also satisfies $D_\varnothing(E_u[s f])\le
2K_\varnothing(f)$. Using (7) gives
$$
 m_i(D(B_\lambda/I_\lambda))
 \le 8L_i+40 A_iY_u.
$$
The integrand is exactly $\partial_\lambda\log I_\lambda$.
Integrate from zero to one and use the triangle inequality for the
finite-dimensional seminorms. After multiplication by $1/8$ the
bound is $L_i+5A_iY_u$. This proves (5).

Combining (4), (5), (1), (2),
$$
 Y'_i\le Y_i+33r R^T_{iu} R^T_{u*}
       \le (R^T_{i*})'-e^T_{i*}.
$$
This closes the simultaneous induction. Only tails wholly untouched
by the elimination are needed. At the final pair we may use $T=\{y\}$
in (2) with $i=x$, which gives (3) there as well.

### Alternative to differentiation for Lean

In Case 2 one can work with the two endpoint power series alone. Write
$H_0,H_1$ for the two restricted functions. Then
$$
 \delta e^H=(\delta H)\sum_{a,b\ge0}
               \frac{H_0^a H_1^b}{(a+b+1)!}.
$$
By $(a+b+1)!\ge a!b!$ the coefficient array for the sum is majorized by
the product of the two exponential majorants. Include the unaltered
real product just once. The result has total mass at most
$e^{2\beta+4q/k+2 m_0(a)}\le2$ and single mass at most $4A_i$,
since each marked input occurs at most twice. Thus
$m_0(D(\delta I))\le4Y_u$ and $m_i(D(\delta I))\le4L_i+8A_iY_u$.

Likewise factor $\delta I$ out of the difference of the log series
in $I_0-1,I_1-1$. The remaining double series has coefficients of
absolute value $1/(a+b+1)\le1$. Its total mass is at most
$(4/3)^2\le2$ by (6). Its single mass is at most
$2(4/3)^3\,4A_i\le 20 A_i$. Hence
$$
 m_i(D(\delta\log I))\le 8 L_i+96 A_iY_u .
$$
After division by eight this is still sufficient for (5). All series
converge absolutely in the indicated majorants. No division by a
function difference is used, so equal endpoint values are harmless.

## 5. The edge estimate and the comparison

Use QT §6 with $b_*\le\beta$ at the last pair. Its cavity $C_{xy}$ obeys
$$
 |\log C_{xy}|\le10\beta+64q/k\le1,\qquad
 |C_{xy}-1|\le20\beta+128q/k\le200000q/k .
$$
For the last inequality use $t\le q/3$ and $z=1584/k$.
The fields and partition averages stay bounded as required in the
positive approximation, since $|\log I|\le1$ and $|\log s|\le1$
hold at every step. Thus QT's limit argument applies without change.
Other components can be balanced independently by the same procedure
at any test edge of their own, and isolated vertices have zero fields.
This proves the edge estimate.

For the final comparison use `wecc_of_edgeEstimate_log` in
[Conditional.lean](Dichotomy/Conditional.lean). This part is proved in
Lean with factor 197.
In [Label.lean](Dichotomy/Label.lean) retain the harmonic sum in the
label discrepancy bound, as in [MinorDichotomy.md §4](MinorDichotomy.md).
It yields $d\le(1+2H_k)D$, where $D$ is the total one-sided list
discrepancy over edges, $d$ the total Hamming discrepancy after
labelling and $H_k=\sum_{\ell=1}^k1/\ell\le1+\log k$.
The same switch and entropy estimates need $k\ge64$, $C/k\le1/10$,
and
$$
 \frac Ck(5D/16+4d)\le D/16.
$$
Indeed the loss on the left divided by $k^2$ is the upper bound on
the change of balanced log partition average, and the gain is at least
$D/(16k^2)$. The stated condition $k\ge197 C(1+\log k)$ suffices,
since $16(5/16+4+8H_k)\le197(1+\log k)$. The older squared-threshold theorem follows as a corollary of the harmonic form.

For example all $k\ge 10^{10} q (1+\log q)$ suffice. The ratio
$k/(1+\log k)$ is nondecreasing for $k\ge1$, and at this endpoint
$1+\log k\le 25(1+\log q)$. This finishes the proof.

## 6. The Lean proof, and what remains

| here | in Lean |
|---|---|
| the order (§2) | layers built outwards from the test edge, one component after another; $G$ need not be connected (`Layers`) |
| the contraction $G/T$ (§2) | on the same vertex type, the other vertices of $T$ isolated (`Contract`) |
| fixed future tails $T$ (§3) | every set $T$ of remaining vertices containing $y$ (`Marked`); connectedness of $T$ is used only for the bound (3) |
| the segment $H_\lambda$ in Case 2 (§4) | products of pairs of functions, whose parameters add (`Dyp`), and the difference of two log series (`Mark`) |
| the comparison (§5) | `wecc_of_edgeEstimate_log`; the explicit range is $k\ge10^{10}(t+1)(1+\log(t+1))$ |

* Only $K_{2,t}$ exclusion **as an ordinary minor** justifies using the pair
  bounds on $G/T$. Absence of a subdivision is not preserved by that
  operation.
* The logarithm comes entirely from simultaneous labelling. It is removed in
  [LinearThreshold.md](LinearThreshold.md), which uses the order and the bounds of this note but no common labels.
  The bound here has the smaller constant and is better for moderate $t$.
* The remaining logarithm comes entirely from simultaneous labelling.
  The comparison needs control only of the weighted **sum** of losses.
  A uniform improvement of the cavity estimate for all admissible
  systems would be stronger than required.
  [LabellingBarrier.md](LabellingBarrier.md) rules out replacing the
  harmonic loss by an absolute constant for the unweighted sum of
  Hamming distances, even on graphs with at most $t$ vertices.

## 7. Reproduction

Run from the repository root with NumPy available.

```sh
lake build Outerplanar.Wecc.Dichotomy.Conditional
python3 -B Outerplanar/Wecc/check_connected_boundary.py
```

The structural check enumerates all 770 connected labelled graphs on
three to five vertices. It computes the largest ordinary minor width
by packing connected branch sets, then checks the order for every root
edge, covering 12,717 steps. The local check tests 128 small systems,
with and without direct edges to the marked boundary, using matrices
mixed toward one to meet the small-mass hypotheses at small alphabets.
These checks supplement the proof and do not certify the theorem.
