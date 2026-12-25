# The threshold for ordinary minors is linear

25 December 2026. **Proved in Lean**: `wecc_of_not_minor_linear` in
[Linear.lean](Dichotomy/Top/Linear.lean). The linear bound was proposed by Codex in
[LinearMinor.md](LinearMinor.md) and [PairPieces.md](PairPieces.md), with a proof by local
expansions along separating pairs. The proof below is a different one, by Claude. It uses the
elimination order and the bounds of [ConnectedBoundary.md](ConnectedBoundary.md) (Codex), abbreviated
CB. The proof in Codex's two notes was read but **not checked in full**, and nothing here depends on it.

## 1. Result

**Theorem.** A finite graph without a $K_{2,t}$ minor is weighted $k$-ECC for every
$k\ge10^{13}(t+1)$.

With the lower bound $t\le2K+2$ of [Lower.lean](Dichotomy/Top/Lower.lean) the uniform threshold for
these graphs has order $t$ (`threshold_linear`). The constant is not optimized. For moderate $t$ the bound
$10^{10}(t+1)(1+\log(t+1))$ of CB is better: at $t=4$ it is about $1.3\cdot10^{11}$, against $5\cdot10^{13}$.

Notation: $F(P)$ is the minimum over centred fields of the log partition average for the
matrices $P$, attained at balanced fields; $C_e$ is the cavity at an edge $e$;
$\delta_e=|L_x\setminus L_y|$ for $e=xy$, and $D=\sum_e\delta_e$. The entropy gain from the missing
colours is $D/(16k^2)$ as before. We need a comparison of $F$ for the given lists with $F$ for equal
lists, with a loss of $O(t/k)\,D/k^2$. CB labels all lists at once, which costs a factor $\log k$, and by
[LabellingBarrier.md](LabellingBarrier.md) some loss of this kind is unavoidable. Here no simultaneous
labelling is used.

## 2. Matrices of two lists

Put $a=k/(k-1)$ and
$$
 P_{xy}(i,j)=\begin{cases}0&\text{equal colours,}\\ a(1-1/\delta_e)&
 \text{both colours missing in the other list,}\\ a&\text{otherwise.}\end{cases}
$$
This matrix is admissible. It depends only on the two lists, not on labels. It is not changed by renaming the
colours of both lists. Hence exchanging two colours $p,q$ in the lists of any set of vertices
changes only the matrices of edges leaving this set, and nothing at an edge to a list without $p$
and $q$. (In Lean the matrices are first mixed with the constant one, to make them positive.)

## 3. Replacing one colour

Let $B$ be the lists with $p$ and not $q$, $A$ those with $q$ and not $p$, and $Z$ those with both. Replace $p$
by $q$ in all lists of $B$. Only the matrices at edges $AB$ and $BZ$ change. An edge $AB$ costs
$O(t/k)/k^2$ by the edge estimate of CB, since its matrix changes by at most $5$ in total.

For the edges $BZ$ let $F_{\alpha\beta}$, $\alpha,\beta\in\{0,1\}$, be the value of $F$ if the colours are
exchanged at the edges $AZ$ when $\alpha=1$ and at the edges $BZ$ when $\beta=1$. Exchanging $p$ and $q$ in all
lists of $Z$ only permutes labels. Hence $F_{11}=F_{00}$ and $F_{10}=F_{01}$, and
$$
 2(F_{01}-F_{00})=F_{10}-F_{00}-F_{11}+F_{01}.
$$
So the change is a **second difference**. Change the edges $e$ of type $AZ$ one at a time. The
contribution of $e$ is the integral, along the segment between its two matrices, of
$$
 \mathbf E\,[\dot P_e\,(C_e-C'_e)],
$$
where $C_e,C'_e$ are the cavities at $e$ in two systems which differ exactly at the edges $BZ$. Since the total
change of $P_e$ is at most $12$, it is at most $(12/k^2)\,\|C_e-C'_e\|_\infty$.

## 4. Inserting the colours one at a time

Write $\ell_m(x)$ for the number of colours below $m$ in $L_x$. For $m=0,1,\dots$ replace the colour $m$
in $L_x$ by a new colour $\ell_m(x)'$: first where $\ell_m(x)=0$, then where $\ell_m(x)=1$, and so on. At the end
every list is $\{0',\dots,(k-1)'\}$. The step $(m,j)$ is a replacement as in §3 with $p=m$, $q=j'$ and
$$
 B=\{m\in L_x,\ \ell_m(x)=j\},\quad A=\{m\notin L_x,\ \ell_m(x)>j\},\quad
 Z=\{m\in L_x,\ \ell_m(x)>j\}.
$$

* An edge of type $AZ$ or $AB$ has the colour $m$ in **exactly one** of its lists. This happens for
  $2\delta_e$ values of $m$.
* For given $m$ an edge is of type $AB$ for at most one $j$.
* For given $m$ an edge is of type $BZ$ for **at most one** $j$, namely the smaller of the two numbers $\ell_m$.

Fix $m$ and an edge $e$ with $m$ in exactly one list. The terms of §3 for all $j$ involve pairs of systems which
differ on **disjoint** sets of edges, one for each $j$. The next section bounds the sum over $j$ of
$\|C_e-C'_e\|_\infty$ by $O(t/k)$. The total loss is thus $O(t/k)\sum_e2\delta_e/k^2$, as required.

## 5. Influence of disjoint changes

**Proposition.** Let $(P^j,Q^j)$, $j\in J$, be pairs of admissible systems which agree at $e$, such that every
edge has $P^j_f\ne Q^j_f$ for at most one $j$. Then
$\sum_j\|C_e(P^j)-C_e(Q^j)\|_\infty\le O(t/k)$.

Eliminate the vertices in the order of CB, ending with $e=xy$, in all systems. Let $D^j$ be the difference of the
two log functions of the pair $j$. The norms of CB take maxima over spectators, and maxima chosen separately for
every $j$ would cost a factor $t$. Therefore we decompose $D^j=\sum_BD^j_B$ into functions of the coordinates in
$B$, and measure $D^j_B$ by its largest average with at most one label held fixed. Only the factors common to both
systems are measured by the norms of CB. The product of a component $D_B$, $u\in B$, with such a factor $g$
decomposes, after averaging at $u$, along the sets $(B\setminus u)\cup S$ with norms at most
$\|D_B\|\,\|g\|_S$.

Let $N_{ii'}$ be the sum over $j$ and over $B\ni i,i'$ of $8^{|B|}\|D^j_B\|$, let $R$ be the pair recursion of
CB, and $r=48/k$. Eliminating $u$ gives, with $c=1100$,
$$
 N'_{ii'}\le N_{ii'}+c\,[N_{ui}\,rR_{ui'}+N_{ui'}\,rR_{ui}+\mu_u(r^2Y_{uii'}+r^2R_{ui}R_{ui'})]
$$
up to terms for the edges at $u$ of the same form. Here $r^2Y$ bounds the weights of triples in a single system.
These satisfy a recursion of the same kind, in which the weights of four vertices cancel. The number $\mu_u$ is at
most $4(1+\mathcal V)$ if the changes of the density at $u$ have the sum $\mathcal V$ over $j$. The
sum of $Y_{uii'}$ over the steps is controlled by adding a multiple of $r\sum_cY_{cii'}$ to $N_{ii'}$. The
result is
$$
 N_{ii'}\le8r(1+\mathcal V)(\bar R_{ii'}-e_{ii'}),
$$
where $\bar R$ is the pair recursion with the larger step $6700r$. At the last pair this is $O(1+\mathcal V)\,rt/k$, and
passing from an average to the value at one pair of labels costs a factor $k$.

## 6. The densities

It remains to bound $\mathcal V$. The density at $u$, when $u$ is about to be eliminated, is given by the unary
part of the log function at $u$. It depends on the balanced fields, hence on all of the graph.

**Postpone $u$ to the end** of the order. When only $u$ remains, balance makes the function constant, so
its unary part vanishes in all systems. Each later step $w$ changes the unary part at $u$, summed over $j$, by
$O(r(1+\mathcal V'))\bar R_{wu}$, where $\mathcal V'$ is the sum of the changes of the density at $w$ with $u$
postponed. The sum over $w$ of $\bar R_{wu}$ is at most $4q$, $q=3t+3$: each step decreases the
outgoing weight of $u$ by at least half of $\bar R_{wu}$.

The density at $w$ with $u$ postponed differs from the density in the original order by the effect of
eliminating $u$, which is again controlled by the unary part at $u$. So let $\mathcal E$ be the largest sum
over $j$ of the changes of the unary part at a postponed vertex, at any time. Then all densities needed
have sums at most $2\mathcal E+1$, and
$$
 \mathcal E\le O(q/k)\,(1+\mathcal E).
$$
Since $\mathcal E$ is finite, $\mathcal E=O(q/k)$.

## 7. The Lean proof

| here | in Lean (`Dichotomy/Top/`) |
|---|---|
| matrices of two lists (§2) | `cm`, `cm_adm` (`ListMat`) |
| the four systems (§3) | `two_move` (`Move`), `FF_relabel` (`Second`) |
| second differences (§3) | `second_difference` (`Second`). The segment is divided into $n$ steps, the error of order $1/n$ telescopes, and $n\to\infty$. No derivative is taken. |
| the insertion (§4) | `insert_colour`, `insertion` (`Insert`) |
| the proposition (§5) | `edge_influence` (`Edge`), `Fam.influence` (`Closing`) |
| the decomposition of differences | `Atom`, `Atom.spread` (`Atom`); one step: `vary` (`Vary`) |
| difference quotients of $\exp$ and $\log$ | `Typ.dslope_exp`, `Typ.dslope_log` (`Mult`) |
| weights of triples | `third_update` (`Third`), `Y`, `Ysum_cons` (`Backg`) |
| postponed vertices (§6) | `Plan`, `exists_plan` (`Plan`), `Fam.closing` (`Closing`) |
| conclusion | `wecc_of_loss` (`Conditional`), `wecc_of_not_minor_linear` (`Linear`) |

[check_linear_threshold.py](check_linear_threshold.py) tests §§2–4 on small random systems, namely the two
equalities of §3 and that each step of the insertion is the replacement described there. It does not test §§5–6.

## 8. What remains

* The constant. For $t=4$ the threshold is far from the expected small values.
* For topological minors a linear threshold is impossible
  ([TopologicalLowerBound.md](TopologicalLowerBound.md)). The threshold has order $t^2/\log t$, also
  proved in Lean ([LogTopological.md](LogTopological.md)).
