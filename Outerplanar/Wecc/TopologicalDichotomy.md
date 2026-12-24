# The topological-minor classification for ECC

24 December 2026. **The classification is proved in Lean:**
[`topMinorClosed_iff`](Dichotomy/Top/TopMinor.lean), without hypotheses.
[Topological.lean](Dichotomy/Topological.lean) proves necessity and reduces
sufficiency to the proposition `TopEdgeEstimate`, which is `topEdgeEstimate`
in [Top/Main.lean](Dichotomy/Top/Main.lean).

The argument below is the first proof (Codex). Claude reviewed it step by step
and found no error. It is not the proof formalized. The Lean proof is the one of
[QuadraticTopological.md](QuadraticTopological.md), which keeps the outline but
replaces the parts that rest on external theorems or limits of formal series and
gives a better threshold.

| Here | In Lean ([Dichotomy/Top](Dichotomy/Top)) |
|---|---|
| Weißauer's tree decomposition, two batches per bag (§2) | an order of the vertices from Menger's theorem and a least cut (`Menger`, `Order`) |
| cluster expansion over a batch (§4) | the logarithm for one vertex, with norms of finite differences (`Diff`, `Expo`, `Site`) |
| the pair inequality (7) (§5) | the same inequality for one vertex (`State.elim`) |
| counting walks (§6) | removal of one eliminated vertex at a time (`Walks`) |
| minimization over trial densities (§7) | a direct bound at balance for positive matrices, then a limit (`Dens`, `Balanced`, `Main`) |

With $q=2t+2$ the Lean threshold is $(336\cdot4\cdot10^6q)^2=O(t^2)$, which improves
$\exp(O(t^3))$ below. The first version in Lean (commit 05d7366) had $t^{O(t)}$.

The argument builds on the repository's minor dichotomy, the one-hub and
mixed-norm drafts by Claude and the pair counting argument by Codex. It
replaces §3 of the rejected topological draft. The estimates below include
all pin subsets, allow surviving pairs to acquire a new interaction without
a new simple path, and treat zero matrix entries directly.

## 1. Statement and reduction

**Theorem.** A finite simple graph containing no subdivision of
$K_{2,t}$ is weighted $k$-ECC for every $k\ge K(t)$, where one can take
$K(t)=\exp(O(t^3))$. The constants below are intentionally generous.

Let a class have the following extraction property for every $t$. If a member
contains a subdivision of $K_{2,t}$, then $K_{2,t}$ itself belongs to the
class. In particular every class closed under topological minors qualifies.
For such a class the following are equivalent.

1. Every member is $k$-ECC for one common $k\ge2$.
2. For some $t$, no member contains a subdivision of $K_{2,t}$.
   Under the extraction property this is equivalent to some $K_{2,t}$
   being absent from the class, since that graph is its own subdivision.
3. For all sufficiently large $k$, every member is weighted $k$-ECC.
4. For all sufficiently large $k$, every member is $k$-ECC.

For 1 ⇒ 2 apply [the obstruction](../Minor/ECCObstruction.lean) at the
common list size. For 2 ⇒ 3 apply the theorem. Unit weights give
3 ⇒ 4, and 4 ⇒ 1 is immediate. Two fixed distinct hubs with $t$ pairwise
disjoint connected sets avoiding them, each attached to both, are an
equivalent certificate for the subdivision. Take a simple path through
each such set, using at least one internal vertex. Conversely use the
interiors of the subdivided two-edge paths. Equivalently, the class has
a uniform bound on the number of internally vertex-disjoint paths of
length at least two between any two distinct vertices.

**Target for the proof.** Orient each edge arbitrarily. Give it a matrix
$P_e$ on $[k]^2$ satisfying [Adm](Dichotomy/Local.lean). The entries lie
in $[0,1+4/k]$, row and column means are one, and in each row and column
the sum of the absolute deviations from one is at most three. Transpose
as necessary when reading an edge backwards. Let $\mathbb E$ denote
independent uniform averages and put
$$
 W(x)=\exp\Big(\sum_v a_v(x_v)\Big)\prod_e P_e(x),\qquad Z=\mathbb E W.
$$
Fix a test edge $xy$. We seek centred real fields $a_v$ such that $Z>0$,
the law with density $W/Z$ has uniform single-site marginals, and
$$
 C_{xy}(i,j)=\mathbb E[W^{\setminus xy}\mid x_x=i,x_y=j]/Z,\qquad
 \|C_{xy}-1\|_\infty\le C/k.                                      \tag{1}
$$
Here the conditional average is with respect to the uniform product measure
and $W^{\setminus xy}$ omits the factor $P_{xy}$. This formula works on
zero cells as well. Testing it against every matrix gives precisely
[EdgeEstimate](Dichotomy/Gibbs.lean). The formalized
[conditional theorem](Dichotomy/Conditional.lean) gives weighted ECC if
$C\ge1$ and $k\ge(336C)^2$. Fields may depend on the tested edge. An
edgeless graph has no tests.

## 2. The batches and constants

Increase $t$ to at least two if needed. Write
$$
 D=2t(t+1),\qquad q=2t+1,\qquad A=4(t-1).
$$
There is no $(t+2)$-block. A nonadjacent pair in such a block would
have at least $t+2$ internally disjoint paths by Menger, and a clique of
size $t+2$ already contains $K_{2,t}$. By
[Weißauer, Theorem 1(i)](https://arxiv.org/pdf/1702.04245) with parameter
$t+1$, we have a tree decomposition of adhesion at most $t$ with at most
$t+1$ vertices of degree at least $D$ in each torso. Call them hubs of
that bag. We may take a finite tree by retaining a finite subtree covering
all vertices and edges. Each adhesion is a clique in the torso.

Root the tree at a bag containing $xy$. Visit bags in postorder. In each
bag keep its parent adhesion pinned, or $\{x,y\}$ at the root. Of the
remaining vertices eliminate first all non-hubs together, then all hubs
together. These are separate batches. Skip empty batches. Keep the test
pair as one final batch for purposes of ranking and field normalization.
Ranks increase strictly between batches.

At a step write $U$ for the batch and $Q$ for the remaining pins in the
bag, including the hubs if the non-hubs are being eliminated.
Then $|Q|\le q$. The following two properties follow by running intersection.

* Start with real edges as scopes. A step consumes the scopes meeting $U$,
  replacing them by subsets of $Q$. Other scopes stay unchanged. Each
  consumed scope lies in $U\cup Q$. Each $u\in U$ shares scopes with at
  most $D$ other active vertices. Indeed, before non-hub elimination child
  outputs live on adhesion cliques, so co-occurrence implies torso adjacency.
  During hub elimination at most $q$ vertices remain in the bag.
* For each vertex $v$, at most $D$ other vertices of at least its rank
  are reachable from it by a path whose internal ranks are strictly
  smaller than its own. Call these forward neighbours. At the non-hub
  step the path is a torso edge or traverses a child side between two
  vertices of its adhesion. It cannot leave through the parent side
  without first meeting a pinned vertex. At the hub step its endpoint
  must lie among the bounded set of remaining vertices in the bag.
  The last pair satisfies both bounds directly.

For fixed distinct endpoints the number of simple paths of length $\ell$
is at most $A^{\ell-1}$. Delete their direct edge and apply Menger to find
a separator of size at most $t-1$. Split each longer simple path at its
first separator vertex. The maxima satisfy $p_1\le1$ and
$p_\ell\le(t-1)\sum_{i=1}^{\ell-1}p_i p_{\ell-i}$. The Catalan bound gives
the claim.

Here are all constants used below, with $\theta=3/k$.
$$
\begin{aligned}
 M&=2D+2,& \lambda&=(16(D+1)^2 e^M)^{-2},\\
 L&=2\cdot4^q\lambda^{-(q+1)},& z&=L\theta,\\
 C_0&=48(A+D+1)L,& F&=2DC_0+22D,\\
 C&=2(4F+2C_0),& K(t)&=\lceil(336C)^2\rceil .
\end{aligned}                                                     \tag{2}
$$
Take $k\ge K(t)$. In particular $\theta\le\lambda$, $C_0/k\le1/4$,
$z\le1/[64(A+D+1)]$, and $F/k\le1/10$. Since $-\log\lambda=O(t^2)$
and $q=O(t)$ this gives the claimed growth.

## 3. Exact elimination with prescribed local densities

Prescribe independently for every vertex a density $s_v$ of average one
with values in $[1/2,2]$. These are the densities **at elimination time**.
We first prove all message bounds uniformly on this entire compact box.
Section 7 chooses densities giving balance.

A message on a scope $T$ of size at least two is a log factor $g_T$,
centred separately in each coordinate. Merge messages with identical
scope by addition, keeping real edges separate. For $B\subsetneq T$ put
$$
 \|g\|_B=\sup_{x_{T\setminus B}}\mathbb E_B|g|,\qquad
 w(g)=2\max_{B\subsetneq T}\theta^{-|B|}\|g\|_B .
$$
If $w(g)\le1$, then $f=e^g-1$ satisfies
$$
 \|f\|_B\le w(g)\theta^{|B|}\quad(B\subsetneq T).                \tag{3}
$$
The real edge deviation $f=P_e-1$ satisfies (3) with weight one. Let
$P^*_{ij}$ be the sum of weights of all active factors containing both
$i,j$, and $S_{ij}=P^*_{ij}-{\bf1}_{ij\in E}$. The induction will give
$S_{ij}\le C_0/k$ at every step, initially zero. Thus for a vertex of
the current batch the sum of incident weights is at most $2D$, by
summing $P^*$ over its at most $D$ neighbours.

Write $\mathcal F$ for the consumed factors of a batch. Form
$$
 I(x_Q)=\mathbb E_U \prod_{u\in U}s_u(x_u)
                      \prod_{f\in\mathcal F}(1+f).
$$
We will show $I>0$ for every pin assignment. Decompose $\log I$ by
applying $\prod_{i\in T}(1-\mathbb E_i)\prod_{i\in Q\setminus T}\mathbb E_i$
for all $T\subseteq Q$. Add its components of order at least two as new
messages. Record the unary components at their vertices. Constants only
affect overall normalization.

For each vertex $v$, let $b_v$ be the sum of all unary terms received
before its batch, including the final pair if applicable. Set
$$
 a_v=(1-\mathbb E_v)\log s_v-b_v.                                \tag{4}
$$
Then the actual elimination of the original system with fields $a$ is
exactly this procedure up to positive scalar factors. At its batch the
unary exponent $a_v+b_v$ is the log of $s_v$ plus a constant. The map
$s\mapsto a$ is continuous and triangular in batches, with continuous
inverse wherever these eliminations are positive. In fact one recovers
$s_v$ by normalizing $\exp(a_v+b_v)$, using only earlier batches for
$b_v$. This also works in a neighbourhood of each image point by strict
positivity and finiteness.

## 4. A local absolutely convergent expansion

Here we prove the local estimates from scratch. In particular the
convergence argument needs no cluster expansion theorem as a black box.

A polymer $\gamma$ is a nonempty subset of $\mathcal F$ connected by
sharing vertices of $U$. Its support $X_\gamma$ is the union of its scopes
intersected with $U$. Keep different factor families on the same support
distinct. Its activity is
$$
 a_\gamma=\mathbb E_{X_\gamma}\prod_{u\in X_\gamma}s_u
                                     \prod_{f\in\gamma} f.
$$
Expanding the product for $I$ groups selected factors uniquely into
polymers with disjoint supports. Thus $I$ is the disjoint-support
partition polynomial evaluated at these activities.

### 4.1 An absolute coefficient estimate

Let $Z_R$ be the formal partition polynomial in variables $p_\gamma$
for polymers with support contained in $R\subseteq U$. Write
$\log Z_U=\sum_{\nu\ne0} c_\nu p^\nu$ as a formal series.
A nonzero coefficient has connected overlap graph on its polymer copies,
where two copies are joined if their supports intersect. Indeed setting
the other variables to zero makes disconnected components factor, and
the formal log then adds. Write $Y_\nu$ for the union of the supports.

For **any** auxiliary weights $0\le v_f\le1$ with
$\sum_{f\ni u}v_f\le M$ at every $u\in U$, define
$$
 e(r)=\max(1,r-1),\qquad
 b_\gamma=2^{|X_\gamma|}\lambda^{e(|X_\gamma|)}
                         \prod_{f\in\gamma}v_f .
$$
We claim for every $u\in U$ that
$$
 \sum_{\nu:\,u\in Y_\nu}|c_\nu|b^\nu\le1.                        \tag{5}
$$

First, the supports of size $r$ containing $u$ number at most
$(D+1)^{2r}$. In the co-occurrence graph on $U$ they are connected, so
traverse a spanning tree from $u$ and pad by stays. For a fixed support
the sum of the products of $v_f$ over its families is at most
$\prod_{f:\,T_f\cap X\ne\varnothing}(1+v_f)\le e^{Mr}$.
Since $e(r)\ge r/2$ we get
$$
 \sum_{\gamma:\,u\in X_\gamma}2^{|X_\gamma|} b_\gamma
 \le\sum_{r\ge1}\big(4(D+1)^2 e^M\sqrt\lambda\big)^r=1/3 .
$$

Use the weighted absolute coefficient sum at $b$ as a submultiplicative
seminorm. For $u\in R$ write $Z_R/Z_{R-u}=1+H_{R,u}$. By deletion,
$$
 H_{R,u}=\sum_{u\in X_\gamma\subseteq R}
 p_\gamma\,Z_{R\setminus X_\gamma}/Z_{R-u}.
$$
Inductively every inverse one-site ratio on a smaller set has seminorm
at most two. Telescoping the quotient on the right gives at most
$2^{|X_\gamma|-1}$. Thus $\|H_{R,u}\|\le1/6$, proving the induction by
the geometric series, starting with the empty product. The log of this
ratio has seminorm at most $-\log(1-1/6)<1$. Since $Z_{U-u}$ is obtained
by setting all variables touching $u$ to zero, this is (5). The same
induction gives positive ratios at every real substitution
$|p_\gamma|\le b_\gamma$. Telescoping the logs gives absolute convergence
and agreement with the ordinary real log there. All arguments can first
be made with truncated formal series.

### 4.2 A product estimate with shared pins

Denote by $w_f$ the actual input weights. For a monomial with nonzero
coefficient let $r=|Y_\nu|$ and $E_\nu=\sum_\gamma \nu_\gamma e(|X_\gamma|)$.
Suppose its factors touch every pin of $T$ and $B\subsetneq T$. Then
$$
 \left\|\prod_\gamma a_\gamma^{\nu_\gamma}\right\|_B
 \le
 \theta^{\max(r+|B|,E_\nu)}
 \prod_\gamma\left(2^{|X_\gamma|}\prod_{f\in\gamma}w_f\right)^{\nu_\gamma}.
                                                                    \tag{6}
$$
In this formula other pins are held fixed, taking the supremum over all
of them. Each polymer copy has its own integrated variables. Averaged pins
are shared across copies.

To prove (6), take absolute values inside the averages and pay two per
integrated variable copy for the densities. Start with a polymer and a
factor touching a pin in $T\setminus B$. Order the other polymer copies
so each overlaps some predecessor. Within each copy order the factors so
each after the first meets a preceding factor through that copy's integrated
variables. Assign each averaged variable to its first factor in this order.
Integrate in **reverse** order. At a factor, previously processed factors
have disappeared and earlier factors do not involve the variables just
assigned. By (3) we gain one power of $\theta$ per assigned variable,
except that averaging an entire scope can lose one power (leave one
variable fixed in (3) and average the bound). Only the first factor in
a copy can incur this loss. The initial copy incurs none. Each later
copy adds at most $|X_\gamma|-1$ new vertices to the union. Thus at least
$r+|B|$ powers are gained.

Also each copy gains at least $|X_\gamma|-1$ powers. A singleton support
gains at least one, since its first factor includes a pin and either
averages at least two variables or retains a fixed or previously assigned
one while averaging the integrated vertex. This gives the second exponent
in (6). With all pins fixed, the same single-copy argument starting at
any factor gives $|a_\gamma|\le b_\gamma$ with $v=w$. This proves the
positivity and convergence required in §3.

## 5. From local coefficients to pairs

Fix two surviving vertices $i,j$ in $Q$. A component supported on
$T\supseteq\{i,j\}$ receives contributions only from monomials touching
all pins of $T$. Its projection costs at most $2^{|T|}$ in each norm
$\|\cdot\|_B$ since coordinate averaging is a contraction by Jensen.
For every contributing monomial choose a **shortest** incidence path
in its union of factors
$$
 i,f_0,u_1,f_1,\ldots,u_m,f_m,j,\qquad u_h\in U .
$$
The path exists because the polymer copies are overlap-connected through
$U$. Use only integrated vertices as intermediate variable nodes. Both
factors and intermediate vertices on this path are distinct. For $m=0$
one consumed factor contains both pins. In all cases $r\ge p=\max(1,m)$.

Fix the path, including its factors. Raise $v_f$ to one on the path and
use $v_f=w_f$ elsewhere. At most two path factors can meet any one
$u\in U$, even off the path. If two nonconsecutive ones met it, replacing
the intervening segment by this vertex would give a shorter walk, hence
a shorter path. Thus the auxiliary incidence sum is at most $2D+2=M$.

By $\theta\le\lambda$,
$$
 \theta^{\max(r+|B|,E_\nu)}
 \le (\theta/\lambda)^{r+|B|}\lambda^{E_\nu}.
$$
Extract one weight from each path factor in (6), bounding all additional
occurrences of those factors by one. The remainder is majorized by
$b^\nu$ with the auxiliary weights. The first factor touches some fixed
$u\in U$, so (5) bounds the entire sum of $|c_\nu|b^\nu$ for this path
by one. After division by $\theta^{|B|}$ we obtain at most
$$
 \lambda^{-q}(\theta/\lambda)^p \prod_{h=0}^m w_{f_h}.
$$
This uniform estimate permits taking the maximum over $B$ after summing.
Allow $2^q$ choices of $T$, a projection cost $2^q$, and a factor two
to convert to message weight. By (2) the total for this path is at most
$z^p\prod_h w_{f_h}$.

Let $L_{ij}$ be the part of $P^*_{ij}$ consumed by this batch. It consists
entirely of messages, since a real edge between survivors is untouched.
Summing over path factors independently only increases the bound. Together
with subadditivity of the merged message weights this proves
$$
 (P^*_{ij})'\le P^*_{ij}-L_{ij}+zL_{ij}
 +\sum_{m\ge1} z^m
 \sum_{\substack{u_1,\ldots,u_m\in U\\\text{pairwise distinct}}}
 P^*_{iu_1}P^*_{u_1u_2}\cdots P^*_{u_mj}.                          \tag{7}
$$
For a surviving pair outside $Q\times Q$ there is no new contribution
and the inequality still holds. The $m=0$ case is essential. It allows
a higher-order interaction containing the pair to produce a new pair term
without any fresh simple path. Removing the consumed weight pays for it
because $z\le1$.

## 6. Bounding (7) independently of depth

Start $R_{ij}={\bf1}_{ij\in E}$. Update by equality in (7), replacing
$P^*$ by $R$ and dropping both $L$ terms. This dominates $P^*$ for as
long as the induction assumptions hold. The same update gives a useful
exact enumeration. $R_{ij}$ counts walks of length $\ell\ge1$ from $i$
to $j$ with weight $z^{\ell-1}$ subject to two rules.

* All internal vertices have already been eliminated.
* Between repeated occurrences of any vertex there is a vertex of
  strictly greater rank.

Split at all occurrences of the batch just eliminated. They are distinct
by the second rule, and each resulting segment is an old walk. Conversely
repetitions across pieces have a greater rank between them, since all
piece interiors have lower rank than this batch. The $m$ splits account
for exactly the factor $z^m$. Walks avoiding this batch are carried once.

Drop the first rule. For lengths one to $N$, let $W_N$ be the maximum
weighted sum between fixed distinct endpoints and $\Lambda_N$ the maximum
weighted sum of nonempty closed walks at a fixed vertex. Both start at
zero for $N=0$. The second rule passes to every contiguous subwalk.

For a closed walk at $v$ split at the first vertex after the start of
rank at least that of $v$. This vertex exists before returning to $v$
and differs from $v$ by the second rule. Erasing loops in the prefix
shows it is a forward neighbour. Hence
$$
 \Lambda_N\le Dz W_{N-1}^2 .
$$
For distinct endpoints take the segment through the last visit to the
starting vertex, then one edge, and repeat on the suffix. This gives
a simple path of length $\ell$ together with $\ell+1$ possibly empty
closed pieces, each of length at most $N-1$. These data reconstruct the
walk. An insertion costs an extra $z\le1$ beyond the weight of the
closed walk. Thus with $B=1+\Lambda_{N-1}$,
$$
 W_N\le\sum_{\ell\ge1}(Az)^{\ell-1} B^{\ell+1}
      =B^2/(1-AzB).
$$
For walks of length at least two subtract one from the right side.
Indeed at $\ell=1$ the empty decoration is excluded, and if the edge
is absent that entire term can be dropped.

Inductively $W_N\le2$ and $\Lambda_N\le4Dz$. For $B\le1+4Dz\le17/16$
the bound for walks of length at least two is at most
$$
 (B^2-1+AzB)/(1-AzB)\le16(A+D+1)z=C_0/k\le1/4 .
$$
This proves the estimates for all lengths. In particular after each
batch $S_{ij}\le R_{ij}-{\bf1}_{ij\in E}\le C_0/k$. Every active message
weight is at most this bound by choosing any pair in its scope. This
closes the induction of §§3–5, uniformly for every trial density vector.

## 7. Balancing at zero entries by constrained minimization

After eliminating everything except $x,y$, the remaining density up to
a positive scalar is $s_x s_y P_{xy}\exp(g_{xy})$, where a missing log
message denotes zero. Its average is positive since $P_{xy}$ has mean
one. Together with §4 this proves $Z>0$ throughout the trial box.

Write $\rho_v(i)=k\Pr(X_v=i)$ under the full trial law. We claim
$$
 \exp(-F/k)\le \rho_v(i)/s_v(i)\le\exp(F/k)                       \tag{8}
$$
for every trial, including all boundary points. Consider the active law
just before the batch of $v$, with the final pair treated as a batch.
Condition on all other active variables. At every conditioning of positive
probability the conditional density of $v$ is proportional to
$$
 s_v(i)\exp(h_v(i))\prod_{w\in N_v}P_{vw}(i,X_w),
$$
where $N_v$ denotes the remaining real neighbours, $|N_v|\le D$, and
$|h_v|\le DC_0/k=:b$ by summing incident log message bounds. All factors
disjoint from $v$ cancel. There is no independence assumption on its
neighbours.

The normalizing average lies between $e^{-b}(1-6D/k)$ and
$e^{b+4D/k}$. For the lower bound use
$\prod_j p_j\ge1-\sum_j(1-p_j)_+$ for nonnegative entries and $s_v\le2$
with the row or column deviation bound. The upper bound uses the pointwise
entry bound. Thus
$$
 \rho_v(i)/s_v(i)\le e^{2b+4D/k}/(1-6D/k)\le e^{F/k}.
$$
Apply this to **every** vertex at its own batch first. Consequently every
marginal density is at most $2e^{F/k}\le3$. Marginalizing earlier batches
preserves these one-site laws. Now averaging the product over actual
neighbour assignments costs at most $9D/k$ in the same lower bound,
since each neighbour has density at most three. We get
$$
 \rho_v(i)/s_v(i)\ge e^{-2b-4D/k}(1-9D/k)\ge e^{-F/k}.
$$
These estimates use $-\log(1-u)\le2u$ for $0\le u\le1/2$.

Minimize $\log Z(a(s))$ on the compact trial box. Suppose some constraint
is tight and choose a vertex $v$ in the **last** batch with a tight
constraint. Let $d(i)$ be $-1$ on entries of $s_v$ equal to two, $+1$
on entries equal to one half, and zero elsewhere. Change only the original
field $a_v$ by $\epsilon(d-\mathbb E d)$ for small positive $\epsilon$.

By (4) earlier densities and those of other vertices in this batch stay
fixed. The new $s_v$ is the normalization of $s_v\exp(\epsilon d)$.
Its entrywise derivative is $s_v(i)(d(i)-\mathbb E[s_v d])$.
Every tight entry moves strictly inward, because $s_v$ is positive of
average one and $d$ cannot be constant. Later densities remain interior
by continuity of the triangular inverse. The variation is feasible.
But the derivative of $\log Z$ is
$$
 \mathbb E_i[(\rho_v(i)-1)d(i)]<0 .
$$
Indeed (8) gives $\rho_v>1$ at every upper endpoint and $\rho_v<1$ at
every lower endpoint. This contradicts minimality.

The minimizer is therefore interior relative to the normalization
constraints. The triangular inverse allows arbitrary small centred field
changes there. Vanishing of the same derivative for all directions gives
$\rho_v=1$ at every vertex. This proves balance directly for the given
nonnegative matrices.

## 8. The test edge

At balance (8) implies $|\log s_v|\le F/k$. Set
$H=s_xs_y\exp(g_{xy})$. Then $|\log H|\le(2F+C_0)/k$. Since the tested
edge is never consumed, the same positive scalar from the preceding
eliminations occurs with that factor present or omitted. Consequently
$$
 C_{xy}(i,j)=\frac{H(i,j)}{\mathbb E_{i,j} H(i,j)P_{xy}(i,j)} .
$$
The denominator lies between the minimum and maximum of $H$ because
$P_{xy}$ is nonnegative of mean one. Hence
$|\log C_{xy}|\le(4F+2C_0)/k\le1$, giving (1) by $|e^u-1|\le2|u|$
on $[-1,1]$. This proves the estimate and completes the argument.

## Reproducible checks

From the repository root run

```sh
lake build Outerplanar.Wecc.Dichotomy.Topological
python3 -B Outerplanar/Wecc/check_topological_walks.py
python3 -B Outerplanar/Wecc/check_topological_fields.py
```

The first script checks §6 coefficient by coefficient through length six
on 16,932 graph and batch cases up to five vertices. The second uses NumPy
to check the triangular inverse, feasible perturbations, the derivative
and the omitted-edge identity in 90 six-vertex systems including zeros.
These tests check finite identities. They do not certify the uniform bound.
