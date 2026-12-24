# A quadratic threshold for excluding a subdivision of $K_{2,t}$

24 December 2026. **Proved in Lean**, for topological minors
(`wecc_of_not_isTopMinor`) and for ordinary minors (`wecc_of_not_isMinor`), both in
[TopMinor.lean](Dichotomy/Top/TopMinor.lean). The argument is by Codex. Claude
reviewed it step by step, found no error, and formalized it; §7 lists where the
Lean proof differs.

**Follow-up paper proofs for review.** [LogTopological.md](LogTopological.md)
proposes an upper bound of order $t^2/\log(t+1)$ matching the
[three-group lower bound](TopologicalTripleCount.md) for subdivisions.
[ConnectedBoundary.md](ConnectedBoundary.md) proposes $O(t\log(t+1))$
for ordinary minors. The formalized theorem below is independent of both.

## 1. Claim and change of method

**Theorem.** Write $q=2t+2$. Every finite simple graph without a subdivision
of $K_{2,t}$ is weighted $k$-ECC whenever
$$
 k\ge (336\cdot 4\,000\,000\,q)^2 .
$$
In particular the uniform threshold is $O(t^2)$. The constant is generous.
For topological minors this is sharp up to a factor of order $\log t$
([TopologicalLowerBound.md](TopologicalLowerBound.md)). For ordinary minors the
known lower bound is only $(t-2)/2$ ([Lower.lean](Dichotomy/Top/Lower.lean)).
The same conclusion holds for exclusion as an ordinary minor, since
[every subdivision gives a minor](Dichotomy/Topological.lean).

The first one-site proof (in Lean at commit 05d7366, since replaced by the
present one) paid $(32q)^q$ in the edge estimate. Its product expansion
selected subsets of real edges. To keep the expansion small it gave each
selected real neighbour a discount $1/(32q)$, then had to undo all discounts
on a single scope.
Here we work with finite differences of the **whole** log interaction.
Only the neighbours at which a difference is taken need a discount.
All other real factors stay intact and have product bounded by $e^{4q/k}$.

The important order of operations is to take the maximum over unmarked
coordinates **inside** the average over marked coordinates. This lets
different factors share arbitrary unmarked arguments. One marked
coordinate is held fixed. It will be exchanged for the eliminated
vertex when averaging a product.

We use four results already formalized in the repository.

* [Order](Dichotomy/Top/Order.lean) and [Walks](Dichotomy/Top/Walks.lean)
  for the order and the pair recurrence.
* [Balanced](Dichotomy/Top/Balanced.lean) for positive matrices.
* [Dens](Dichotomy/Top/Dens.lean) for the one-site density bound.
* [Conditional](Dichotomy/Conditional.lean) for the reduction from an
  edge estimate with constant $C\ge1$ to weighted ECC for $k\ge(336C)^2$.

The new ingredient is §§3–5. All averages below use the uniform probability
measure unless explicitly weighted.

## 2. Setting, parameters and the induction

Orient the edges arbitrarily. Give each edge a matrix $P$ satisfying
[Adm](Dichotomy/Local.lean), transposed when read backwards. Entries are
between zero and $1+4/k$, all row and column means are one, and the sum
of absolute deviations from one in each row and column is at most three.
Fix a test edge $xy$. First assume all entries positive. Take centred
fields $a_v$ so the law proportional to
$$
 \exp\Big(\sum_v a_v(x_v)\Big)\prod_{e}P_e(x)
$$
has uniform one-site marginals. Such fields exist by the cited balance
theorem. We will bound the pair density with $P_{xy}$ omitted, normalized
by the **original** partition average, including in the limit at zeros.

Use the parameters
$$
 \alpha=1/8,\qquad r=6/(\alpha k)=48/k,\qquad
 z=33r=1584/k,\qquad C=4\,000\,000\,q .
$$
The edge estimate alone will use only $k\ge10^8 q^2$. This implies
$16zq\le1$. Take the order leaving $x,y$ to the end supplied by
`exists_elim_order`. Start $R_{ij}=e_{ij}={\bf1}_{ij\in E}$ and at
elimination of $u$ update surviving pairs by
$$
 R'_{ij}=R_{ij}+zR_{iu}R_{uj}.                                    \tag{1}
$$
The cited walk bounds give
$$
 R_{ij}-e_{ij}\le8zt,\qquad
 \sum_{i\ne u}(R_{ui}-e_{ui})\le8zq(t+q),\qquad
 \sum_{i\ne u} e_{ui}\le q.                                       \tag{2}
$$
The sums are over current survivors at the turn of $u$. The first
bound holds for any distinct active vertices, in particular the final pair.

At any time let $S$ be the remaining vertices. Write the unnormalized
marginal density exactly as
$$
 \exp(F(x_S))\prod_{ij\in E[S]}P_{ij}(x_i,x_j).
$$
Initially $F=\sum a_v$. At a step with vertex $u$ and pins $Q=S-\{u\}$
write
$$
 F=E_u F+b_u(x_u)+H,\quad
 b_u=E_Q(F-E_uF),\quad H=(1-E_Q)(1-E_u)F .
$$
Here $E_A$ averages all variables in $A$. Define $s=e^{b_u}/E_u e^{b_u}$,
$N=\{i\in Q:e_{ui}=1\}$ and
$$
 I(x_Q)=E_u\left[s(x_u)e^H\prod_{i\in N}P_{ui}(x_u,x_i)\right].
$$
The exact update is
$$
 F'=E_u F+\log E_u e^{b_u}+\log I.                                \tag{3}
$$
We use the whole set $Q$, which may be arbitrarily large.

## 3. Differences and their pair weights

For $B\subseteq S$, give each $v\in B$ two independent uniform labels
$x_v^0,x_v^1$. Let $\Delta_B$ be the product over $v\in B$ of evaluation
at $x_v^1$ minus evaluation at $x_v^0$. In particular $\Delta_\varnothing$
is the identity. For nonempty $B$ define
$$
 J_B(F)=\max_{p\in B}\max_{x_p^0,x_p^1}
 E_{\text{two labels at each }v\in B-\{p\}}
 \max_{x_{S\setminus B}}|\Delta_B F|,\qquad
 d_B(F)=\alpha^{1-|B|} J_B(F).
$$
Call $p$ the anchor. Define, for distinct $i,j$,
$$
 W_{ij}(F)=\sum_{B\supseteq\{i,j\}}d_B(F).
$$
Our invariant is
$$
 W_{ij}(F)\le r(R_{ij}-e_{ij}).                                  \tag{4}
$$
It holds initially since mixed differences kill additive functions.

**From averages to a pointwise bound.** For $i\ne u$ we have
$\|\Delta_{\{u,i\}}F\|_\infty\le 2k J_{\{u,i\}}(F)$. Fix the two labels
at $u$ and insert a uniform intermediate label at $i$ between two
prescribed labels. Each of the resulting two terms costs at most $k$
times the average over both labels at $i$. This argument also works with
the maximum over spectators. By telescoping a change of all pins one
coordinate at a time and averaging the reference labels,
$$
 \|H\|_\infty\le 2k\alpha \sum_{i\in Q} W_{ui}(F)
             = (k/4)\sum_{i\in Q} W_{ui}(F).                     \tag{5}
$$
Indeed $H$ is the average of the rectangular difference between the
given and reference labels at $u$ and at the whole pin vector.

For nonempty $B\subseteq Q$ set
$$
 a_B=d_{B\cup\{u\}}(F)+r\sum_{i\in N}{\bf1}_{B=\{i\}}.
$$
Set $a_\varnothing=0$. Denote its total, single and pair sums by $a_0$,
$A_i=\sum_{B\ni i}a_B$ and $L_{ij}=\sum_{B\supseteq\{i,j\}}a_B$, respectively.
In particular
$$
 A_i=W_{ui}+re_{ui}\le rR_{ui},\qquad
 L_{ij}=\sum_{D\supseteq\{u,i,j\}}d_D(F).
$$
By (2), (4), (5) we have
$$
 b:=\|H\|_\infty\le1/128,\qquad
 a_0\le\sum_{i\in Q}W_{ui}+rq\le1/128.                             \tag{6}
$$
For example $b\le12\cdot8zq(t+q)\le304128 q^2/k$.
Since $|N|\le q$, the [density bound](Dichotomy/Top/Dens.lean) applied
to this exact marginal gives $|\log s|\le 2b+16q/k$, hence $s\le2$.
The factor independent of $u$ in that lemma is proportional to
$\exp(E_u F)$ times the real matrices among the pins. The one-site
marginals required by the lemma are inherited from the original balanced law.

## 4. The product estimate with one integrated coordinate

Use two arrays of seminorms indexed by $B\subseteq Q$. For a function
$f$ on the pins alone put
$$
 D_B(f)=\alpha^{-|B|}J_B(f)\quad (B\ne\varnothing),\qquad
 D_\varnothing(f)=\|f\|_\infty .
$$
For a function $f$ of $u$ and the pins put $K_\varnothing(f)=\|f\|_\infty$.
For $B\ne\varnothing$ take $K_B(f)$ to be $\alpha^{-|B|}$ times the
larger of the following two quantities. Pin averages over marked
coordinates always average **both** labels.
$$
\begin{aligned}
 &\max_{x_u} E_B \max_{x_{Q\setminus B}}|\Delta_B f|,\\
 &\max_{p\in B}\max_{x_p^0,x_p^1}
          E_u E_{B-\{p\}} \max_{x_{Q\setminus B}}|\Delta_B f|.
\end{aligned}                                                     \tag{7}
$$
Thus either $u$ or one marked pin is held fixed. In the second line
$E_u$ is an average over a **single** label. In particular, for $B\ne\varnothing$,
$$
 D_B(E_u[s f])\le 2 K_B(f).                                      \tag{8}
$$

For nonnegative arrays write $(c*d)_B=\sum_{A\subseteq B}c_A d_{B-A}$.
We claim the coordinatewise inequalities
$$
 D(fg)\le D(f)*D(g),\qquad K(fg)\le K(f)*K(g).                     \tag{9}
$$
Apply the ordinary two-term difference rule once per marked coordinate.
For the split $A,B-A$, the first factor is differenced on $A$, with
coordinates of $B-A$ evaluated at one endpoint. The second is differenced
on $B-A$, with coordinates of $A$ evaluated at the other endpoint. There
is one term per split. In each factor maximize over **all** pins outside
its own difference set. This removes dependencies on the other group's
labels before taking the averages. For $D$, retain the anchor in its
group and average all labels in the other group, which is bounded by its
own anchored norm. For the first line of (7), condition on $u$ and
average the two disjoint label groups independently. For the second line,
at fixed $u$ average the group without the anchor first and bound it by
the first line, uniformly in $u$. The remaining average with $u$ is
exactly of the second kind. Empty groups cost just the sup norm.
The powers of $\alpha$ multiply exactly. This proves (9), even for
factors depending on every pin.

For $B\ne\varnothing$,
$$
 K_B(H)\le d_{B\cup\{u\}}(F).                                    \tag{10}
$$
Indeed $\Delta_B H=\Delta_B(F-E_uF)$ is the average over a new label
$u'$ of $\Delta_{B\cup\{u\}}F$ with the two labels at $u$ given by
$u,u'$ (up to sign). In the first line of (7) bound both labels at $u$
by the anchor maximum. In the second, averaging $u,u'$ gives the required
two independent labels, with anchor $p$. In both cases the maximum over
spectators moves inside the average over $u'$.

For a real matrix at $ui$ the only possible nonempty difference set
is $\{i\}$. At fixed $u$, the average absolute difference over two labels
at $i$ is at most $6/k$ by the row bound. At two fixed labels of $i$,
the average over $u$ is at most $6/k$ by the column bound. Hence
$$
 K_{\{i\}}(P_{ui})\le r,\qquad K_\varnothing(P_{ui})\le1+4/k.     \tag{11}
$$

## 5. The logarithm and the one-step bound

For an array $c$ of nonnegative numbers let $m_0(c)$ be the sum, $m_i(c)$
the sum over sets containing $i$, and $m_{ij}(c)$ the sum over sets
containing both $i,j$. Write $\delta$ for unit mass on $\varnothing$
and $\exp_* c=\sum_{n\ge0}c^{*n}/n!$, with $c^{*0}=\delta$. By (9), (10), (11), with
$J=e^H\prod_{i\in N}P_{ui}$,
$$
 K(J)\le e^{b+4q/k}\exp_* a.                                     \tag{12}
$$
To see this, majorize $K(e^H)$ by $\exp_* K(H)$ using the power series.
Each real matrix is majorized by $e^{4/k}$ times the convolution
exponential of mass $r$ on its singleton. Convolution is commutative
and associative since iterated splits are ordered disjoint partitions.
All seminorms are continuous in finite dimension. The scalar exponential
series at the total mass majorizes the array series.

For $a_\varnothing=0$ and distinct $i,j$,
$$
\begin{aligned}
 m_0(\exp_*a)&\le e^{a_0},\\
 m_i(\exp_*a)&\le e^{a_0} A_i,\\
 m_{ij}(\exp_*a)&\le e^{a_0}(L_{ij}+A_i A_j).
\end{aligned}
$$
In the $n$th power, choose a factor carrying $i$, or a factor carrying
both marks, or two ordered distinct factors carrying the marks separately.
This gives $n$, $n$, $n(n-1)$ choices, respectively. Dropping disjointness
then bounds the other factors by their total masses. The same estimates
hold for convolution allowing arbitrary unions.

Let $h=I-1$, $\omega=D(h)$. By (8), (12) and $e^{b+4q/k+a_0}\le2$,
$$
 m_i(\omega)\le4 A_i,\qquad
 m_{ij}(\omega)\le4(L_{ij}+A_iA_j).                              \tag{13}
$$
For the total, the contribution of nonempty sets is at most
$2 e^{b+4q/k}(e^{a_0}-1)\le 8a_0\le1/16$. The empty entry is small
separately. Nonnegativity and the column deviations give
$$
 e^{-b}(1-6q/k)\le I\le e^{b+4q/k},
$$
using $E_u s=1$, $s\le2$ and $\prod p_i\ge1-\sum|p_i-1|$ for nonnegative
entries. Thus $\|h\|_\infty\le1/16$, and $m_0(\omega)\le1/4$.

By the absolutely convergent log series, (9), and the existing
[power bound](Dichotomy/Top/Weights.lean) for union convolution,
$$
\begin{aligned}
 m_{ij}(D(\log I))
 &\le \sum_{n\ge0} m_{ij}(\omega^{*(n+1)})\\
 &\le \sum_{n\ge0} 2^{-n}
        \left[m_{ij}(\omega)+8m_i(\omega)m_j(\omega)\right]\\
 &\le 8L_{ij}+264A_i A_j .                                      \tag{14}
\end{aligned}
$$
Here the first line discards the denominator $n+1$. For the second
line the disjoint convolution is dominated by union convolution
`convW` of nonnegative arrays. Its estimate `wt₂_pwW` needs only
$m_0(\omega)\le1/4$. Equivalently, mark one or two factors as above
and use $(n+1)4^{-n}\le2^{-n}$ and $n(n+1)4^{1-n}\le8\cdot2^{-n}$.

For a surviving pair, the $E_u F$ part of (3) contributes at most
$W_{ij}-L_{ij}$, since $u$ is a spectator in every surviving difference
and all differences marked at $u$ disappear. The scalar in (3) contributes
zero. Since $d_B=\alpha D_B$ for nonempty $B$, (14) yields
$$
 W'_{ij}\le W_{ij}-L_{ij}+\tfrac18(8 L_{ij}+264 A_i A_j)
       \le W_{ij}+33r^2 R_{iu}R_{uj}.                             \tag{15}
$$
This is (4) after the update (1). In particular, repeated transformations
of an existing interaction cannot inflate the pair bound. We used all
differences of the active log function, so no choice of a representation
by scopes is needed.

## 6. Cavity estimate and the limit

At the final pair write
$F=c+b_x(x_x)+b_y(x_y)+H$ by uniform averaging, with $c=E F$,
$b_x,b_y$ centred, and $H=(1-E_x)(1-E_y)F$. Now use the pointwise pair
bound in (2), which is stronger than the outgoing sum used during elimination.
Equations (4) and (5) give
$$
 b_*:=\|H\|_\infty\le(k/4)W_{xy}\le12\cdot8zt=152064t/k .
$$
Apply the density lemma separately at $x$ and $y$ to get
$|\log s_x|,|\log s_y|\le2b_*+16q/k$, where $s_v=e^{b_v}/E e^{b_v}$.
Because the tested real edge was untouched, the cavity density is
$$
 C_{xy}=\frac{s_xs_y e^H}{E_{x,y}\,s_xs_y e^H P_{xy}}.
$$
The matrix has mean one. The denominator lies between the minimum and
maximum of the numerator. Thus $|\log C_{xy}|\le10b_*+64q/k\le1$,
and
$$
 |C_{xy}-1|\le20 b_*+128q/k\le C/k .
$$

For the limit at zeros the following bounds depend only on the fixed
graph and $k$. At a step each surviving centred unary projection
$(1-E_v)E_{S-\{v\}} F$ changes by at most $2\|\log I\|_\infty\le2$
by (3). At its own turn, including at the last pair, the same projection
is $b_v=(1-E_v)\log s_v$ of norm at most two. Since its initial value
was $a_v$, all original fields are bounded by $2|V|+2$. Also $E F$
starts at zero and decreases by at most one per step by Jensen applied
to the centred $b_u$ and the bound on $\log I$. Therefore the original
partition average is at least $e^{-|V|-5}$ by the final representation
and the mean-one property of the last edge.

Approximate every matrix by $(1-\epsilon)P+\epsilon$ for $\epsilon\downarrow0$.
These positive matrices remain admissible. Extract a subsequence of
the bounded fields and cavities, then pass to the limit in the finite
identities for balance and the omitted-edge average against every test
matrix. The partition average stays positive. This is exactly the
[balanced_limit](Dichotomy/Top/Main.lean) argument. No division by a
matrix entry occurs. The result is the edge estimate with constant $C$,
which implies the claim by the cited reduction. With no edges the edge
estimate is vacuous.

## 7. Review and formalization

The points checked with most care in the review were the two versions of the
product rule (9), the interchange of the anchor at (10), and the passage from
(12) to the moment bounds (13). In particular taking a maximum **after**
averaging the marks would invalidate the product proof. The factor $2k$
in (5) follows from the triangle inequality for actual differences. An
arbitrary array on $k^2$ points could lose the full factor $k^2$.

| Here | In Lean ([Dichotomy/Top](Dichotomy/Top)) |
|---|---|
| differences and the arrays $D$, $K$ (§§3–4) | one norm `nm R B`, with $R=\varnothing$ for $D$ and $R=\{u\}$ for $K$; the two labels of a vertex form one configuration on `V × Bool` (`Diff`) |
| the product rule (9) | `dif_mul`, `nm_mul`, `arr_mul` (`Diff`) |
| the array exponential (12) | moment bounds whose parameters add under products (`Typ.mul`), applied to $(1+H/n)^n$ (`Expo`) |
| the logarithm (14) | the same with partial sums and `wt₂_pwW` (`Expo`, `Weights`) |
| (5), (10), (13) | `abs_inter_le` (`State`), `nm_inter`, `Site.wt₁_le`, `Site.wt₂_le` (`Site`) |
| one step (15) | `Quadratic.pair_update`, `State.elim` |
| the cavity and the limit (§6) | `cavity_of_pos`, `balanced_limit` (`Main`) |

`Quadratic.lean` (Codex) contains the pointwise bound (5) from averages, the
pair update and the graph estimates at this rate. The Lean proof stores the
single function $F$, as here, without a representation by scopes.

### Reproduction

Run the following from the repository root with NumPy available.

```sh
lake build Outerplanar.Wecc.Dichotomy.Top.TopMinor
python3 -B Outerplanar/Wecc/check_quadratic.py
```

The script enumerates every marked subset, anchor and label assignment
on three pins in 80 systems with alphabets of sizes three through six.
The product tests use overlapping functions. The tests of (11) and (12)
include hard zeros. For the small-mass logarithm checks it mixes the
matrices toward one and uses the resulting smaller deviation bounds.
These checks exercise the local estimates independently of the graph
order. They give no numerical evidence for the value of a sharp threshold.

### What still costs a quadratic factor

For topological minors the quadratic factor is necessary up to $\log t$
([TopologicalLowerBound.md](TopologicalLowerBound.md)). The question remains for ordinary minors.
The two losses occur in different parts of the proof.

1. At an intermediate site, (5) uses the outgoing sum in (2). Its scale
   after multiplying by $k/4$ is $O(q^2/k)$. The final pair uses only
   $O(t/k)$. To relax the first requirement, one would need control of
   the normalized site law for a large interaction, or a better bound
   than the sum over its individual pin variations.
2. Even for a cavity error of order $t/k$, the existing
   [comparison](Dichotomy/Conditional.lean) pays a factor of order
   $\sqrt{k}$ from [simultaneous labelling](Dichotomy/Label.lean).
   Replacing the coarse final sum of reciprocal free-label counts by
   the harmonic sum can improve this second loss independently. It
   would leave the first one in place.
