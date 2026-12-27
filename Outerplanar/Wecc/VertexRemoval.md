# Removing one vertex: weighted ECC for $K_{2,4}$-minor-free graphs, nine colours up

26 December 2026. Research proof by Claude. **Reviewed once by an independent Claude agent (no gap; its repairs are included). Not in Lean.**
Checker: [check_vertex_removal.py](check_vertex_removal.py).

## 1. Results

Let $z$ be a vertex of a graph $G$. A pair of non-adjacent neighbours of $z$ is *good* if one of the two, its *light end*, has
at most two neighbours besides $z$ (if both ends qualify, choose one). Call $z$ **removable** if $s=\deg z\le3$, all non-adjacent pairs $b=\{i,j\}$ of its neighbours are
good, and their number $e$ is at most 2. Put $H=G-z$, and let $K_b=H/ij$ be $H$ with $i$ and $j$ identified.

**Theorem 1.** Let $z$ be removable, and let $H$ and all $K_b$ be weighted $k$-ECC. Then $G$ is weighted $k$-ECC if

* $s\le2$ and $k\ge6$ (for $s=0$ this is trivial, and we assume $s\ge1$ below), or
* $s=3$, $e\le1$ and $k\ge8$, or
* $s=3$, $e=2$ and $k\ge9$.

**Theorem 2.** Every $K_{2,4}$-minor-free graph is weighted $k$-ECC, hence $k$-ECC, for every $k\ge9$.

Theorem 2 uses the structure theorem of Ellingham, Marshall, Ozeki and Tsuchiya (EMOT, arXiv 1409.4632), the graph $K_{3,3}$ (Lean,
`wecc_K33`, $k\ge4$), and $K_5$ (Lean, `cliqueZ_ge`). No labellings, strip inequalities or treatment of the infinite families are needed.
What it gives for $k=6,7,8$ is in §7.

$H$ and $K_b$ are minors of $G$: to get $K_b$ contract $zi$ and $zj$. So in a minor-closed class Theorem 1 is an induction step.

## 2. Set-up

$L_v$ are $k$-lists, $\omega_v>0$ weights, $Z(G)$ the weighted number of proper list colourings, $g_v$ the geometric mean of $\omega_v$ on
$L_v$, $P(G)$ the number of $k$-colourings. The claim is $Z(G)\ge P(G)\prod g_v$. We may assume $P(G)>0$. Notation:

$$ n=k-s,\qquad \lambda=\frac{k^2}{n},\qquad \gamma=\frac1s\Big(2\log\frac kn-\frac sn\Big),\qquad w_0=1-\frac sn,\qquad M=n(k-2). $$

Always $s/n\le3/5$, and $\gamma>0$ because $2\log(1+x)>x$ on $(0,3/5]$.

**Counting.** At most two of the neighbours of $z$ have the same colour, and only on one pair $b$: for $s=3$, $e=2$ the two pairs share a vertex and the
third pair is adjacent. Hence
$$ P(G)=nP(H)+\sum_bP(K_b),\qquad \theta_b:=P(K_b)/P(H)\le\frac1{k-2}. \tag{1}$$
For the bound colour the light end last: it has at least $k-2$ choices, at most one of which is the colour of the other end.

**Critical weights.** Put $F=\log Z(G)-\sum\log g_v$, a convex function of the logarithms $t$ of all weights. Its derivative at $(v,c)$ is
$\Pr(\psi_v=c)-1/k$ for the Gibbs law of the weights. $F$ is bounded below by $\log P(H)$: let $p_1\ge p_2\ge p_3\ge p_4$ be the four largest
weights at $z$, at the colours $c_1,\dots,c_4$, and put $a(c_m)=p_{m+1}/p_m$ for $m\le3$ and $a=1$ elsewhere. Let $c_m$ be the first of these colours that is not used on
$N(z)$; then $m\le s+1\le4$, and the weight left for $z$ is at least $p_m=p_1a(c_1)\cdots a(c_{m-1})\ge p_1\prod_{i\in N(z)}a(\psi_i)$. As $H$ is weighted $k$-ECC,
$Z(G)\ge P(H)\prod_{v\ne z}g_v\cdot p_1(p_4/p_1)^{s/k}$, and $g_z\le p_1^{3/k}p_4^{1-3/k}\le p_1(p_4/p_1)^{s/k}$ because $k\ge s+3$. Now minimise $F+\eta|t|^2$. The minimum is attained, and there $|\nabla F|=2\eta|t|\le2\sqrt{\eta(F(0)-\inf F)}\to0$ as $\eta\to0$, while $F$ tends to
$\inf F$. So **it suffices to bound $F$ at weights for which every vertex has a uniform marginal**, up to an error that tends
to 0. I write the proof for exactly uniform marginals. All inequalities that use this are strict or continuous in the marginals,
see the end of §5.

Normalise $\sum_c\omega_z(c)=1$, write $p_c=\omega_z(c)$, and $p_c=0$ for $c\notin L_z$. Write $\beta^j=\omega_j$ for the light ends $j$.

**Lemma 1 (critical weights are not extreme).**
(a) $p_c\le1/n$ for every $c$.
(b) Let $j$ be a light end, $\beta_1$ the largest value of $\beta^j$, and $R$ the sum of all values except the two largest. Then
$((k-3)w_0-1)\beta_1\le R$.

*Proof.* Let $W(\psi)=\sum\{p_c:c\ \text{not used on}\ N(z)\}$. (a) Given the colours of $N(z)$, $z$ gets a free colour $c$ with
probability $p_c/W\ge p_c$, and $c$ is free with probability at least $1-s/k$. So $1/k\ge p_c(1-s/k)$.
By (a), $w_0\le W\le1$ always. (b) Fix the colours outside $\{j,z\}$, and let $B$ be the set of the at most two colours of the other neighbours of $j$. A colour
$y\notin B$ appears at $j$ with probability $\beta_yW_y/\sum_{y'\notin B}\beta_{y'}W_{y'}\ge w_0\beta_y/(w_0\beta_y+\sum_{y'\ne y}\beta_{y'})$. As $\Pr(y\in B)\le2/k$,
$\frac1k\ge(1-\frac2k)\frac{w_0\beta_1}{w_0\beta_1+\beta_2+R}$, that is, $(k-3)w_0\beta_1\le\beta_2+R\le\beta_1+R$. $\square$

## 3. The decomposition

For a proper colouring $\psi$ of $H$ put $m(\psi)=1-\sum_{i\in N(z)}p_{\psi_i}$. By Lemma 1, $m\ge w_0$. By (1),
$$ W(\psi)=m(\psi)+\sum_b\sum_cp_c\,[\psi_i=\psi_j=c]. $$
By AM–GM $m(\psi)\ge\prod_{i\in N(z)}\alpha(\psi_i)$ with $\alpha(c)=(1-sp_c)^{1/s}$.

For a pair $b$ let $j$ be the light end and $i$ the other end. Put $I_b=L_i\cap L_j\cap L_z$ and $D_b=k-|I_b|$. So each of
$L_i\setminus I_b$, $L_j\setminus I_b$, $L_z\setminus I_b$ has $D_b$ elements. Let $\delta\in(0,1)$, $\delta'=\delta$ if $e\le1$, and $\delta'=\delta(1-\delta/2)$ if $e=2$.
Put $\tau(\psi)=\#\{b:\psi_i\notin I_b\}$. Since $1-(1-\delta)^\tau\ge\delta'\tau$ for $\tau\le e$,
$$ W(\psi)\ \ge\ (1-\delta)^{\tau(\psi)}\prod_{i}\alpha(\psi_i)\ +\ \sum_b\Big(\sum_{c\in I_b}p_c[\psi_i=\psi_j=c]+\delta'\,[\psi_i\notin I_b]\,m(\psi)\Big). \tag{2}$$

Multiply by the weights and sum over $\psi$.

* The first term is the partition function of $H$ with the weights multiplied by functions of single vertices. By hypothesis it is at least $P(H)$ times the
  product of the geometric means.
* In the term of $b$ sum over $\psi_j$ first, with the other colours fixed. Keep only colourings with $\psi_i\notin B$, where $B$ are the colours of the
  neighbours of $j$ in $H$. If $\psi_i=c\in I_b$, then $\psi_j=c$ is allowed and contributes $\beta^j_cp_c$. If $\psi_i\notin I_b$ the contribution is at
  least $\delta'w_0R_j$, because at most two colours are forbidden at $j$. So the term is at least the partition function of $K_b$, where the merged
  vertex has the list $L_i$ and the weight $\omega_i\zeta_b$, with $\zeta_b(c)=\beta^j_cp_c$ on $I_b$ and $\zeta_b(c)=\delta'w_0R_j$ on $L_i\setminus I_b$.

Divide by all geometric means. With $n_c$ the number of $i\in N(z)$ with $c\in L_i$, this gives $Z(G)/\prod g_v\ge X\,P(H)+\sum_bY_bP(K_b)$, where
$$ k\log X=\sum_{c\in L_z}\Big(\frac{n_c}s\log(1-sp_c)-\log p_c\Big)-\ell\sum_bD_b,\qquad \ell=-\log(1-\delta), \tag{3}$$
$$ -k\log Y_b=\sum_{c\in L_z\setminus I_b}\log p_c+\sum_{y\in L_j\setminus I_b}\log\beta^j_y-D_b\log(\delta'w_0R_j). \tag{4}$$

By (1) the theorem follows if
$$ n\Big(\frac Xn-1\Big)+\sum_b\theta_b(Y_b-1)\ \ge\ 0 . \tag{5}$$

## 4. One tangent line

On $(0,1/n]$ put
$$ f(p)=\log(1-sp)-\log p+\lambda p-\log n-\tfrac kn,\qquad g(p)=-\log p+\lambda p-\log n-\tfrac kn . $$

**Lemma 2.** $f\ge0$ and $g\ge s\gamma$ on $(0,1/n]$, with $f(1/n)>0$.

*Proof.* $g$ is smallest at $p=1/\lambda$, with value $1+\log\lambda-\log n-k/n=s\gamma$. $f(1/k)=f'(1/k)=0$. $f$ is convex on
$(0,1/(2s)]$ and concave after it. So it is enough that $f(1/n)>0$. With $x=s/n\le3/5$, $f(1/n)=\log(1-x)+x+x^2>\frac{x^2}2-\frac{x^3}{3(1-x)}\ge0$. $\square$

As $\sum p_c=1$ and $k(\log n+k/n)-\lambda=k\log n$, (3) reads
$$ k\log\frac Xn=E:=\sum_{c\in L_z}\frac{(s-j_c)f(p_c)+j_c\,g(p_c)}s-\ell\sum_bD_b,\qquad j_c=s-n_c. \tag{6}$$
A colour $c\in L_z\setminus I_b$ has $j_c\ge1$. It contributes at least $\gamma+\frac1s(g(p_c)-s\gamma)$ to the sum.

If $D_b=0$ for all $b$ (in particular if $e=0$), then $E\ge0$, and $Y_b=1$ by (4), since then $I_b=L_i=L_j=L_z$. So (5) holds. This covers $s\le1$, and constant lists.

## 5. The end of the proof

Since $n(X/n-1)\ge nE/k$, $1-Y_b\le-\log Y_b$ and $\theta_b\le1/(k-2)$, (5) follows from
$$ E\ge0\quad\text{and}\quad M\,E\ \ge\ \sum_{b\in\mathcal B}(-k\log Y_b)\ \text{ for every set }\mathcal B\text{ of pairs}. \tag{7}$$
By Lemma 1(b), $\beta^j_y/(w_0R_j)\le1/s_0$ with $s_0=w_0((k-3)w_0-1)$. So the right side is at most $\sum_{b\in\mathcal B}\sum_{c\in L_z\setminus I_b}(\log p_c-\log(\delta's_0))$, a sum over colours. Compare colour
by colour. For a colour $c$ that lies in $L_z\setminus I_b$ for $t\ge1$ pairs $b$, of which $t'$ are in $\mathcal B$, we need
$$ M\big(\gamma+\tfrac1s(g(p_c)-s\gamma)-t\ell\big)\ \ge\ t'\big(\log p_c-\log(\delta's_0)\big),\qquad 0\le t'\le t\le e. $$
This is linear in $t'$. For $t'=0$ it follows from $\gamma\ge e\ell$, which holds for our $\delta=1/M$. For $t'=t$ the worst case is $t=e$ (divide by $t$). With $\varepsilon=se/M$,
$$ \frac1\varepsilon(g(p)-s\gamma)-\log p\ \ge\ \log\lambda-\frac\varepsilon2 , \tag{8}$$
because with $u=\lambda p$ the left side is $\frac1\varepsilon(u-1-\log u)-\log u+\log\lambda$, smallest at $u=1+\varepsilon$, and $(1+\frac1\varepsilon)\log(1+\varepsilon)\le1+\frac\varepsilon2$.
So (7) follows from
$$ C(s,e,k):=\frac{M\gamma}e+M\log(1-\delta)+\log\delta'+\log\lambda-\frac{se}{2M}+\log s_0\ \ge\ 0,\qquad\delta=\frac1M . \tag{9}$$

**Lemma 3.** $C(2,1,k)>1$ for $k\ge7$, $C(3,1,k)>0.3$ for $k\ge8$, $C(3,2,k)>0.7$ for $k\ge10$.

*Proof.* Use $\log(1-\delta)\ge-\delta-\delta^2$, $\log(1-\delta/2)\ge-\delta$ and the Taylor polynomial of degree 4 for $\log(1+s/n)$. For $s=3$, where $M=n(n+1)$,
$$ C\ge\frac1e\Big(n-2+\frac3n-\frac{7.5}{n^2}-\frac{13.5}{n^3}\Big)-1-\frac{2+1.5e}{n(n+1)}+\log\frac{(n+3)^2(n-3)(n-4)}{n^3(n+1)} , $$
and for $s=2$, where $M=n^2$,
$$ C\ge n-2+\frac8{3n}-\frac4{n^2}-1-\frac2{n^2}+\log\frac{(n+2)^2(n-2)(n^2-4n+2)}{n^5} . $$
Both right sides increase with $n$. For $s=3$ the logarithm has derivative $\frac2{n+3}+\frac1{n-3}+\frac1{n-4}-\frac3n-\frac1{n+1}\ge\frac1{n^2}$, by
$\frac2{n+3}\ge\frac2n-\frac6{n^2}$, $\frac1{n-3}\ge\frac1n+\frac3{n^2}$, $\frac1{n-4}\ge\frac1n+\frac4{n^2}$, and the rest has derivative at least $\frac1e(1-\frac3{n^2})$. For $s=2$ it is
$\frac2{n+2}+\frac1{n-2}+\frac{2n-4}{n^2-4n+2}-\frac5n\ge\frac2{n^2}$, by $\frac2{n+2}\ge\frac2n-\frac4{n^2}$ and $\frac{2n-4}{n^2-4n+2}\ge\frac2{n-2}\ge\frac2n+\frac4{n^2}$, and the rest has derivative at least $1-\frac8{3n^2}$. At $n=5$ they are $0.307$ ($s=3$, $e=1$) and $1.18$ ($s=2$), and at $n=7$ the value for $s=3$, $e=2$ is $0.70$. $\square$

This proves Theorem 1 except for $(s,k)=(2,6)$ and $(s,e,k)=(3,2,9)$, treated in §6.

*The case $t'=0$.* $\gamma\ge e\ell$ holds in all cases of Theorem 1: by the same Taylor bounds $M\gamma\ge n-2+\frac3n-\frac{7.5}{n^2}-\frac{13.5}{n^3}$ for $s=3$ and
$M\gamma\ge n-2+\frac8{3n}-\frac4{n^2}$ for $s=2$, both increasing, while $Me\ell\le e(1+\frac1M)$. The smallest cases are $3.19>1.04$ ($n=5$, $e=1$), $4.23>2.05$ ($n=6$, $e=2$) and $2.41>1.07$ ($s=2$, $n=4$).

*Approximately uniform marginals.* Lemma 1 then holds with constants that tend to the stated ones. $f$ is still $\ge0$ on the slightly longer interval, since
$f(1/n)>0$. In the case $D_b=0$ for all $b$ nothing else is used. In the other cases (9), or in §6 the final
inequality of each case, is strict for the given lists, so (5) still holds. (In §6 the interval for $p$ gets slightly longer too; the convexity and monotonicity used there are
needed only up to an error that tends to 0.)

## 6. The two remaining cases

We keep the terms $f(p_c)\ge0$ that were dropped. Let $j(L)=\sum_cj_c$, so $D_b\le j(L)$ for each $b$.

**$s=2$, $k=6$** ($n=4$, $M=16$, $\theta\le\frac14$). If $j(L)\ge3$, drop the $K$-term and put $\delta=0$: $4(e^{3\gamma/6}-1)>0.32>\frac14$. Let $j(L)\le2$, so $D\le2$, and
let $D\ge1$. Let $C_0=C(2,1,6)-\log s_0=0.81696\ldots$ Let $p_1\ge p_2$ be the two largest values of $p$, and
$q$ the mean of $\max(p_1,\frac16)$ and $\max(p_2,\frac16)$. Lemma 1(b) holds with $w_0$ replaced by $w=1-2q\le1-p_1-p_2\le W$. In (2) the $\delta'$-term uses $m(\psi)$ only when $\psi_i\notin I_b$, and there $m\ge w$ as well: if $\psi_i\ne\psi_j$
this is clear, and if $\psi_i=\psi_j=c$, then $c\notin L_z$ and $m=1$. So $w_0$ may be replaced by $w$ throughout. We have $w(3w-1)=(1-2q)(2-6q)$. A colour with $j_c=0$ gives an additional $16f(p_c)$ in $ME$. For a colour with
$j_c\ge1$ the excess in (8) is $h(p)=8(g(p)-2\gamma)-\log p-\log\lambda+\frac1{16}\ge0$, and $h\ge16f$ on $[\frac16,\frac14]$: this holds at $\frac16$, and
$h'-16f'=-72+\frac7p+\frac{32}{1-2p}>0$. As $f(\frac16)=0$ and $f$ is convex, the two largest colours give at least $32f(q)$. So (7) follows from
$$ D\big(C_0+\log((1-2q)(2-6q))\big)+32f(q)\ge0,\qquad \tfrac16\le q\le\tfrac14,\ D\in\{1,2\}. $$
On $[\frac16,0.2]$ the bracket is positive. On $[0.2,0.22]$, $[0.22,0.24]$, $[0.24,0.25]$ the left side is at least $0.097$, $0.062$, $0.36$, by monotonicity of both terms.

**$s=3$, $e=2$, $k=9$** ($n=6$, $M=42$, $\theta_b\le\frac17$). If $j(L)\ge5$, put $\delta=0$ and drop the $K$-terms: $6(e^{5\gamma/9}-1)>0.35>\frac27$. Let $j(L)\le4$, so
$\sum_bD_b\le8$. Let $p$ be the largest weight. If $p\le0.16$, then $w_0$ may be replaced by $1-3p\ge0.52$, and $C$ increases from $-0.054$ to more than $0.04$.
If $p>0.16$, the deficit is at most $8\cdot0.0541<0.44$, and the colour with weight $p$ pays it: if $j_c=0$ it gives $42f(p)\ge42f(0.16)>1.9$ ($f$ is increasing
on $[\frac19,\frac16]$). If $j_c\ge1$ its excess in (8), times $t'\le2$, is at least $14(g(p)-3\gamma)+2(\log6-\log\lambda)>3$. $\square$

## 7. $K_{2,4}$-minor-free graphs

**Lemma 4.** Let $G$ be a 2-connected $K_{2,4}$-minor-free graph with at least three vertices, different from $K_5$ and $K_{3,3}$. Then $G$ has a removable vertex.

*Proof.* By EMOT, Theorem 3.5, one of the following holds.

*(i) $G$ is outerplanar.* If it is a cycle, take any vertex. Otherwise take a face with exactly one inner edge. If this face is a triangle, its vertex off the inner
edge has two adjacent neighbours. Otherwise it has two adjacent vertices of degree 2, and each of them is removable.

*(ii) or (iii): $G$ contains an $xy$-outerplanar strip with an interior vertex.* Here (ii) is a union of three such strips with common ends, possibly with the edge $xy$, and (iii) arises from a 3-connected
$K_{2,4}$-minor-free graph $G_0$ by replacing some edges by strips. If a strip has an inner edge, or its path has at least two
interior vertices, argue as in (i) in the strip together with the edge $xy$, choosing the face away from $xy$ if there is an inner edge. So let every strip be a path $xzy$. If $xy\in E(G)$ for one of them, its $z$ is removable. Otherwise we need that $x$ or $y$ has degree at
most 3. In (ii) both have degree 3. In (iii) the degrees are those in $G_0$.

*(iii) with $G_0$ on at most 8 vertices.* Contract all strips except one. This gives a $K_{2,4}$-minor-free graph on at most 9 vertices with exactly one vertex $z$ of degree 2. Part C of the checker verifies for all such graphs that $z$
is removable, so $x$ or $y$ has degree at most 3. This includes the nine sporadic graphs.

*(iii) with $G_0=G^{(+)}_{N,a,b}$, $N\ge7$*: a path $v_1\dots v_N$, $p=v_1$ joined to $v_{N-a},\dots,v_{N-1}$, $q=v_N$ joined to $v_2,\dots,v_{b+1}$, and possibly $pq$, with $a,b\ge1$. Here $a+b\le N-1$ (EMOT), and
$a+b\ge N-2$ since inner vertices have degree at least 3. A vertex other than $p,q$ has degree 3, except $w=v_{b+1}=v_{N-a}$ if $a+b=N-1$, which has degree 4 (then $a,b\ge2$).
If $a=1$ or $b=1$ only one vertex has degree more than 3. Let $a,b\ge2$, and suppose the edge $xy$ is replaced by $xzy$, where $x,y\in\{p,q,w\}$ have degree at least 4. We find a $K_{2,4}$ minor, a contradiction.
For $\{p,q\}$ take $z$, $v_2$, $v_{N-1}$, and $w$ or the pair $v_{b+1}v_{b+2}$. For $\{p,w\}$ take $z$, the path $v_2\dots v_b$, the vertex $v_{b+2}$, and $q$. The latter is adjacent to $w$. If $pq$ is an edge this is enough. Otherwise
$\deg p\ge4$ gives $a\ge3$, and we use the pair $qv_{N-1}$. The case $\{q,w\}$ is symmetric.

*$G=G_0$, no strip.* At most 8 vertices: part C of the checker. For $N\ge7$ one of $a,b$ is at least 3, say $b\ge3$. Take $z=v_3$, with the neighbours $v_2,v_4,q$. Both $v_2$ and $v_4$
are adjacent to $q$, they are not adjacent to each other, and $v_2$ has degree 3, since $p$ is joined to $v_2$ only along the path ($a\le N-4$). So $e=1$ and $z$ is removable. $\square$

*Check.* Part C of the checker tests all 34,541 graphs of our list of 2-connected $K_{2,4}$-minor-free graphs on 3 to 10 vertices. Only $K_5$ and $K_{3,3}$ have no removable vertex, and only seven others need $e=2$: the
prism and the cores $A,A^+,B,B^+,C,C^+$. (The list was generated by our own program. It is a local file, not in the repository. The reviewer's
separate enumeration gives the same graphs.)

**Proof of Theorem 2.** Induction on the number of vertices. If $G$ is disconnected or has a cut vertex $r$, combine laws on the parts: they are taken independent given
the colour of $r$, all marginals stay uniform, and the entropies add up to at least $\log(P_1P_2/k)=\log P(G)$. $K_1$, $K_2$, $K_5$ and $K_{3,3}$ are weighted $k$-ECC. Otherwise $G$ has a removable vertex $z$. The
graphs $H$ and $K_b$ are smaller minors of $G$, so Theorem 1 applies. $\square$

**Fewer colours.** For $k=6,7,8$ the same induction works, but some 3-connected graphs have to be supplied, without any strips:

| $k$ | needed | status |
|---|---|---|
| 8 | the prism, $A,A^+,B,B^+,C,C^+$ | prism, $B$, $C$: paper, refereed. $A,A^+$ ([StarStrips](StarStrips.md)), $B^+,C^+$ ([PlusCores](PlusCores.md)): paper by Codex, not reviewed |
| 6, 7 | these, all $G^{(+)}_{N,a,b}$, and $D$ | $G^{(+)}_{N,a,b}$: paper, refereed (local notes). $D$ = prism plus a vertex joined to a triangle: **open here** |

So everything about strips is settled for $k\ge6$: partial rims and spines, spokes, lists with blocks, strips on sporadic cores.
For $k=5$ the inequality of §3 still holds in numerical tests over the critical weights for $s=2$, with margin about $0.01$, but the estimates of §5 are too weak. I have no proof for $k=5$.

## 8. Remarks

* The condition on the light end cannot be dropped: $K_{2,m}$ arises from $K_{2,m-1}$ by adding a vertex of degree 2, and it is not $k$-ECC for large $m$. There both ends have many neighbours.
* Why it is short: the earlier proofs constructed a law on the whole graph for every list assignment. Here the laws of $H$ and $K_b$ are black boxes, and
  different lists are paid for locally. A colour that is missing at one end costs a part of the $K$-term of order $k^{-2}$ and gives a gain of order $k^{-2}$ in the $H$-term. The $\delta$-term recovers most of the cost,
  because the $k$-th root makes even a small weight at the missing colours count almost fully.
* Lean: Theorem 1 needs no labellings and no certificates. Critical weights (§2) are not in the repository, but they are elementary. Lemma 4 is the expensive part: it needs the
  EMOT structure theorem, which is not in Lean and rests on further classification results, and a finite check. So Theorem 1 should be formalized first, and Theorem 2 with
  the existence of a removable vertex as an explicit hypothesis.
