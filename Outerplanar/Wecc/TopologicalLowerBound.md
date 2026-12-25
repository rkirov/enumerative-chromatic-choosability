# The threshold for topological minors is at least of order $t^2/\log t$

24 December 2026. **Proved in Lean** (`exists_not_eccAt_of_log`, `sq_lt_of_threshold_top` in
[Ordered.lean](Dichotomy/Top/Ordered.lean)). By Claude. Lean uses ordered pairs of core vertices, with
$2\mu$ connectors each, and the constant $200$ in place of $168$.

[QuadraticTopological.md](QuadraticTopological.md) shows that a graph without a subdivision of $K_{2,t}$ is
$k$-ECC for all $k\ge C t^2$. A linear bound is impossible for topological minors: the quadratic bound
is sharp up to a factor of order $\log t$, and an upper bound of the same order $t^2/\log t$ is in
[LogTopological.md](LogTopological.md).

**Theorem.** Let $k\ge20$ be divisible by four and $k\log k\le t^2/168$. Some graph without a subdivision of
$K_{2,t}$ is not $k$-ECC.

## 1. The graph

Let $\nu\ge1$ and let $m$ be even. Take a core of $n=3\nu$ vertices in three groups of size $\nu$. Join
every pair of core vertices by $m$ paths of length two. Call the middle vertices connectors.

If $t\ge3$ and there is a subdivision of $K_{2,t}$, its two branch vertices $a,b$ of degree $t$ are core
vertices, as connectors have degree two. Each of the $t$ disjoint $a$–$b$ paths uses a connector of $ab$
or a further core vertex. Hence $t\le m+n-2$.

## 2. The lists

Let $k=4s$. Take disjoint colour sets $T_1,T_2,T_3$ of size $2s$ and halve each,
$T_j=T_j^0\cup T_j^1$.

* A core vertex of group $i$ has the list $L_i=\bigcup_{j\ne i}T_j$.
* A connector inside group $i$ has the list $L_i$.
* For a pair in different groups $i,l$ let $j$ be the third index. Half of its connectors have the list
  $T_j\cup T_i^0\cup T_l^0$, the other half $T_j\cup T_i^1\cup T_l^1$.

All lists have size $k$.

## 3. The count for these lists

Fix colours $x$ of the core. A connector of the pair $ab$ has $k-2+g$ choices, where $g$ counts the
coincidences and missing colours. Let $g_{ab}$ be the average of $g$ over the connectors of $ab$. Within a
group, $g_{ab}=1$ if $x_a=x_b$, otherwise $0$. Let $a,b$ be in different groups $i,l$. Call $x_a$ shared if
$x_a\in L_l$, and likewise for $x_b$.

* Both shared: $g_{ab}\le1$, with equality if $x_a=x_b$, otherwise $0$.
* One shared: $g_{ab}=1/2$. The other colour is missing from half of the connector lists.
* None shared: $g_{ab}=1$.

**Lemma.** $\sum_{ab}g_{ab}\le 3\binom\nu2+\tfrac52\nu^2$. This is $\nu^2/2$ less than the number
$P=3\binom\nu2+3\nu^2$ of pairs.

*Proof.* Let $p_i$ be the number of vertices of group $i$ whose colour is shared with group $i+1$ (indices
mod 3). The others are shared with group $i-1$. Two vertices of a group with the same colour are of the
same kind, so the pairs within groups contribute at most $\sum_i\big[\binom{p_i}2+\binom{\nu-p_i}2\big]$.
Put $\alpha_i=p_i/\nu$. In group $i+1$ the proportion shared with group $i$ is $1-\alpha_{i+1}$. The bounds
above are $1$ if both or none are shared, and $1/2$ otherwise. So the pairs between the groups $i$ and
$i+1$ contribute at most
$$\tfrac{\nu^2}2\big(1+\alpha_i(1-\alpha_{i+1})+(1-\alpha_i)\alpha_{i+1}\big).$$
The total is convex in each $p_i$, so its maximum is attained with every $\alpha_i\in\{0,1\}$. There the
first part is $3\binom\nu2$. In the second part $\alpha_i\ne\alpha_{i+1}$ for at most two of the three
$i$, which gives at most $\frac{\nu^2}2(3+2)$. $\square$

As $k-2+g\le(k-2)e^{g/(k-2)}$, with $M=mP$ connectors the number of colourings is at most
$$k^{3\nu}(k-2)^M\exp\Big(\frac{m(P-\nu^2/2)}{k-2}\Big).$$

## 4. Comparison with equal lists

With equal lists, count only the colourings whose core has a single colour. There are
$$k(k-1)^M\ge k(k-2)^M\exp\Big(\frac{mP}{k-1}\Big).$$
Since $P\le\frac92\nu^2$, for $k\ge20$
$$\frac{mP}{k-1}-\frac{m(P-\nu^2/2)}{k-2}
 \ge\frac{m\nu^2}{2(k-2)}\Big(1-\frac9{k-1}\Big)>\frac{m\nu^2}{4(k-2)} .$$
If $m\nu\ge12\,k\log k$ this exceeds $3\nu\log k$, so the lists of §2 have fewer colourings than equal
lists and the graph is not $k$-ECC.

Given $t$, let $\nu=\lfloor t/6\rfloor$ and let $m$ be the largest even number with $m\le t-3\nu+1$. Then
$m+n-2<t$ and $m\ge t/2$. The assumptions of the theorem force $t\ge100$, hence $\nu\ge t/7$ and
$m\nu\ge t^2/14\ge12k\log k$. $\square$

## 5. What it means

* **Mechanism.** The pairs of core vertices attract: equal colours leave each connector one more choice. The
  attraction of a pair is only of order $m/k$. The core has $n$ vertices, and at $k\ll mn/\log k$ the total
  attraction beats the entropy $n\log k$, so the core freezes in one colour. The lists prevent this
  without giving the disordered phase enough in return. The loss $q^2/k$ at intermediate sites in the
  quadratic proof is therefore real, apart from the logarithm.
* **Ordinary minors are different.** Splitting the core in two halves and contracting each (with some
  connectors) gives a $K_{2,t'}$ minor with $t'$ of order $mn^2$. So this example says nothing beyond the
  linear lower bound of [Lower.lean](Dichotomy/Top/Lower.lean). A linear upper bound for ordinary minors
  is now proved ([LinearThreshold.md](LinearThreshold.md)).
* **Upper bounds**, both proved in Lean. The threshold for topological minors has order $t^2/\log t$
  ([LogTopological.md](LogTopological.md)), the one for ordinary minors has order $t$
  ([LinearThreshold.md](LinearThreshold.md)).

## 6. A shorter count, by triples

By Codex, on paper. It replaces §§3–4 and gives a better constant: **for $t\ge42$ and $k$ divisible by
four, $84\,k\log k\le t^2$ suffices.**

Fix the colours of the core. Each core vertex points to the one other group with which it shares its colour.
Call a pair in different groups mixed if exactly one of its vertices points to the group of the other. Let a
connector $w$ have $(k-1)-d_w$ choices. The deficits $d_w$ of a pair have a nonnegative sum, and the sum is
$m/2$ for a mixed pair (these are the three cases of §3).

Choose one vertex from each group. The three vertices issue three arrows. If no pair were mixed, every
pair would receive none or two of them, which is impossible by parity. So each of the $\nu^3$ triples
contains a mixed pair. A mixed pair lies in $\nu$ triples, so there are at least $\nu^2$ mixed pairs, and
$\sum_wd_w\ge m\nu^2/2$. As $1-x\le e^{-x}$ for all real $x$, the number of colourings is at most
$$k^{3\nu}(k-1)^M\exp\Big(-\frac{m\nu^2}{2(k-1)}\Big).$$
Equal lists give at least $k(k-1)^M$, which is more as soon as $m\nu\ge6k\log k$. With $\nu$ and $m$ as in §4,
$m\nu\ge t^2/14$.

## 7. Reproduction

`python3 Outerplanar/Wecc/check_topological_lower.py` counts all colourings exactly for $k=4,8$ and cores of
$3,6,9$ vertices, compares one case with a direct count, and confirms the maximum in the Lemma. For example
at $k=4$ with six core vertices and $m=6$ the lists of §2 win ($t=11$). It also evaluates the bounds
of §§3–4 for large $t$. The failing $k$ exceeds $t$ from $t=1000$ on in the table, with
$k\log k/t^2$ tending to $1/72$.
