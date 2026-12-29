# Removing one vertex: weighted ECC for $K_{2,4}$-minor-free graphs, seven colours up

27 December 2026. Research proof by Claude. **Both theorems are proved in Lean**, with the standard axioms only: Theorem 1 is `wecc_of_removable` ([VertexRemoval/Isolated.lean](VertexRemoval/Isolated.lean)), and Theorem 2 is
`wecc_of_not_K24` and `ecc_of_not_K24` ([VertexRemoval/K24/Theorem.lean](VertexRemoval/K24/Theorem.lean)). An independent Claude agent reviewed an earlier version, for $k\ge9$ and with another proof of Lemma 4. The present §§3–6 are newer than this review
and were checked by Lean only. Checker: [check_vertex_removal.py](check_vertex_removal.py).

The case $s=3$, $k=7$ of Theorem 1 is by Codex and has [its own note](VertexRemovalSeven.md). It is also proved in Lean, and the two Lean theorems include it. A paper proof of Theorem 2 for $k=6$ is in [VertexRemovalSix](VertexRemovalSix.md); it is not in Lean.

## 1. Results

Let $z$ be a vertex of a graph $G$. A pair of non-adjacent neighbours of $z$ is *good* if one of the two, its *light end*, has
at most two neighbours besides $z$ (if both ends qualify, choose one). Call $z$ **removable** if $s=\deg z\le3$, all non-adjacent pairs $b=\{i,j\}$ of its neighbours are
good, and their number $e$ is at most 2. Put $H=G-z$, and let $K_b=H/ij$ be $H$ with $i$ and $j$ identified.

**Theorem 1.** Let $z$ be removable, and let $H$ and all $K_b$ be weighted $k$-ECC. Then $G$ is weighted $k$-ECC if

* $s\le2$ and $k\ge6$ (for $s=0$ this is trivial, and we assume $s\ge1$ below), or
* $s=3$ and $k\ge7$. (Sections 2–5 treat $k\ge8$. For $k=7$ see [VertexRemovalSeven](VertexRemovalSeven.md).)

**Theorem 2.** Every $K_{2,4}$-minor-free graph is weighted $k$-ECC, hence $k$-ECC, for every $k\ge7$.

Theorem 2 uses Menger's theorem, the graph $K_{3,3}$ (`wecc_K33`, $k\ge4$) and $K_5$. No structure theorem for the class is needed, and no labellings, strip inequalities or infinite families.
What Theorem 1 gives for $k=6$ is in §6.

$H$ and $K_b$ are minors of $G$: to get $K_b$ contract $zi$ and $zj$. So in a minor-closed class Theorem 1 is an induction step.

## 2. Set-up

$L_v$ are $k$-lists, $\omega_v>0$ weights, $Z(G)$ the weighted number of proper list colourings, $g_v$ the geometric mean of $\omega_v$ on
$L_v$, $P(G)$ the number of $k$-colourings. The claim is $Z(G)\ge P(G)\prod g_v$. We may assume $P(G)>0$. Notation:

$$ n=k-s,\qquad \lambda=\frac{k^2}{n},\qquad M=n(k-2),\qquad a=1-\frac{s-1}n . $$

Always $s/n\le3/5$. If there is a pair, then $s\ge2$, and always $e\le s-1$.

**Counting.** Two different pairs cannot both have equal colours: for $s=3$, $e=2$ they share a vertex and the third pair is adjacent. Hence
$$ P(G)=nP(H)+\sum_bP(K_b),\qquad P(K_b)\le\frac{P(H)}{k-2}. \tag{1}$$
For the bound colour the light end last: it has at least $k-2$ choices, at most one of which is the colour of the other end.

**Nearly critical weights.** Let $\Phi=Z(G)/\prod g_v$.

*$\Phi$ has a positive lower bound.* Let $c_1$ have the largest weight $p_1$ at $z$, and let $q$ be the fourth largest weight. Put $a_1(c_1)=q/p_1$, and $a_1=1$ elsewhere. What is left at $z$ is at least
$p_1\prod_{i\in N(z)}a_1(\psi_i)$: if $c_1$ is used by a neighbour, this is at most $q$, and one of the four largest colours is free; otherwise $c_1$ is free. As $H$ is weighted $k$-ECC,
$Z(G)\ge P(H)\prod_{v\ne z}g_v\cdot p_1(q/p_1)^{s/k}$, and $g_z\le p_1^{3/k}q^{1-3/k}\le p_1(q/p_1)^{s/k}$ because $k\ge s+3$. So $\Phi\ge P(H)>0$.

*Marginals.* Let $k'<k$. Multiply one weight $\omega_v(c)$ by $y^k$, $y<1$. This multiplies $\prod g_v$ by $y$ and $Z$ by $1-(1-y^k)\mu$, where $\mu=\Pr(\psi_v=c)$ in the law with weights $\omega$. If
$\Phi(\omega)<T\inf\Phi$, then $y\le T(1-(1-y^k)\mu)$. For $y$ close to 1 and then $T$ close to 1 this gives $\mu\le1/k'$. So **it suffices to prove $\Phi(\omega)\ge P(G)$ for weights with all marginals
at most $1/k'$**, for one fixed $k'<k$: if $\inf\Phi<P(G)$, take $T$ with $T\inf\Phi<P(G)$. No minimiser and no compactness is needed. Lean uses $k'=k-\frac1{100}$. Here I write the
proof for $k'=k$. All estimates below that use it are strict, with room for the change.

Normalise $\sum_c\omega_z(c)=1$, write $p_c=\omega_z(c)$, and $p_c=0$ for $c\notin L_z$. Write $\beta=\omega_j$ for a light end $j$, and $S_j=\sum_y\beta_y$.

**Lemma 1 (critical weights are not extreme).**
(a) $p_c\le1/n$ for every $c$.
(b) Let $j$ be a light end. Then $\beta_y\big(1+(k-3)(1-p_y/a)\big)\le S_j$ for every $y\in L_j$.

*Proof.* Let $W(\psi)=\sum\{p_c:c\ \text{not used on}\ N(z)\}$. (a) Given the colours of $N(z)$, $z$ gets a free colour $c$ with
probability $p_c/W\ge p_c$, and $c$ is free with probability at least $1-s/k$. So $1/k\ge p_c(1-s/k)$.
(b) Fix the colours outside $\{j,z\}$, let $B$ be the set of the at most two colours of the other neighbours of $j$, and let $w$ be what the other neighbours of $z$ leave at $z$. By (a), $w\ge a$. If $j$ gets the colour
$y'$, what is left at $z$ is at most $w$, and for $y'=y$ it is at least $w-p_y\ge w(1-p_y/a)$. So for $y\notin B$ the colour $y$ appears at $j$ with conditional probability at least $q/(q+S_j-\beta_y)$, where
$q=\beta_y(1-p_y/a)$. As $\Pr(y\in B)\le2/k$, $\frac1k\ge(1-\frac2k)\frac q{q+S_j-\beta_y}$, that is, $(k-3)q\le S_j-\beta_y$. $\square$

Consequently the sum of $\beta$ over $L_j$ without two colours is at least $\eta S_j$, where $\eta=1-\dfrac2{1+(k-3)(1-\frac1{an})}$.

## 3. The decomposition

For a proper colouring $\psi$ of $H$ put $m(\psi)=1-\sum_{i\in N(z)}p_{\psi_i}$. By Lemma 1, $m\ge a-p_{\psi_i}>0$ for each $i\in N(z)$. By the argument for (1),
$$ W(\psi)=m(\psi)+\sum_b\sum_cp_c\,[\psi_i=\psi_j=c]. $$
By AM–GM $m(\psi)\ge\prod_{i\in N(z)}\alpha(\psi_i)$ with $\alpha(c)=(1-sp_c)^{1/s}$.

For a pair $b$ let $j$ be the light end and $i$ the other end. Put $I_b=L_i\cap L_j\cap L_z$. The sets
$L_i\setminus I_b$, $L_j\setminus I_b$, $L_z\setminus I_b$ have the same size. Let $\delta=1/M$ and $\delta'=\delta(1-\delta/2)$.
Put $\tau(\psi)=\#\{b:\psi_i\notin I_b\}$. Since $1-(1-\delta)^\tau\ge\delta'\tau$ for $\tau\le2$,
$$ W(\psi)\ \ge\ (1-\delta)^{\tau(\psi)}\prod_{i}\alpha(\psi_i)\ +\ \sum_b\Big(\sum_{c\in I_b}p_c[\psi_i=\psi_j=c]+\delta'\,[\psi_i\notin I_b]\,m(\psi)\Big). \tag{2}$$

Multiply by the weights and sum over $\psi$.

* The first term is the partition function of $H$ with the weights multiplied by functions of single vertices. By hypothesis it is at least $P(H)$ times the
  product of the geometric means.
* In the term of $b$ sum over $\psi_j$ first, with the other colours fixed. Keep only colourings with $\psi_i\notin B$, where $B$ are the colours of the
  neighbours of $j$ in $H$. If $\psi_i=c\in I_b$, then $\psi_j=c$ is allowed and contributes $\beta_cp_c$. If $\psi_i=x\notin I_b$ the contribution is at
  least $\delta'(a-p_x)\eta S_j$. So the term is at least the partition function of $K_b$, where the merged
  vertex has the list $L_i$ and the weight $\omega_i\zeta_b$, with $\zeta_b(c)=\beta_cp_c$ on $I_b$ and $\zeta_b(x)=\delta'(a-p_x)\eta S_j$ on $L_i\setminus I_b$.

Divide by all geometric means. This gives $Z(G)/\prod g_v\ge X\,P(H)+\sum_bY_bP(K_b)$, where
$$ k\log X=\sum_{c\in L_z}\Big(\frac1s\sum_{i\in N(z),\,c\in L_i}\log(1-sp_c)-\log p_c\Big)+\sum_b|L_z\setminus I_b|\log(1-\delta), \tag{3}$$
$$ k\log Y_b=\sum_{x\in L_i\setminus I_b}\log\big(\delta'(a-p_x)\eta S_j\big)-\sum_{y\in L_j\setminus I_b}\log\beta_y-\sum_{c\in L_z\setminus I_b}\log p_c. \tag{4}$$

## 4. One tangent line

On $(0,1/n]$ put
$$ f(p)=\log(1-sp)-\log p+\lambda p-\log n-\tfrac kn,\qquad g(p)=-\log p+\lambda p-\log n-\tfrac kn . $$

**Lemma 2.** $f\ge0$ on $(0,1/n]$ and $g\ge g_0:=2\log\frac kn-\frac sn>0$ on $(0,\infty)$.

*Proof.* $g$ is smallest at $p=1/\lambda$, with value $g_0$, and $2\log(1+x)>x$ on $(0,3/5]$. With $x=s/n$ and $v=np/(1-sp)$ we have $f(p)=\frac{(1+x)(v-1)}{1+xv}-\log v$. This vanishes at $v=1$, and its derivative
$\frac{(v-1)(1-x^2v)}{v(1+xv)^2}$ is negative for $v<1$ and positive for $1<v<x^{-2}$. The largest $v$ is $\frac1{1-x}\le x^{-2}$, as $x^2+x<1$. $\square$

As $\sum p_c=1$ and $k(\log n+k/n)-\lambda=k\log n$, (3) reads
$$ k\log\frac Xn=\sum_{c\in L_z}\frac1s\sum_{i\in N(z)}\big(f(p_c)\text{ if }c\in L_i,\ g(p_c)\text{ if }c\notin L_i\big)+\sum_b|L_z\setminus I_b|\log(1-\delta). $$
A colour outside some $I_b$ is missing at some neighbour, so its first part is at least $g(p_c)/s$. There are at most $s-1$ pairs. So
$$ k\log\frac Xn\ \ge\ \sum_bE_b,\qquad E_b=\sum_{c\in L_z\setminus I_b}\Big(\frac{g(p_c)}{s(s-1)}+\log(1-\delta)\Big). \tag{5}$$

## 5. The end of the proof

By Lemma 1(b), $\beta_y(k-2)(1-p_y/a)\le S_j$. Insert this in (4); the $S_j$ cancel. A colour of $L_z\setminus I_b$ is not in both $L_i$ and $L_j$, colours outside $L_z$ have $p=0$, and $\log(1-p/a)\le0$. So
$$ -k\log Y_b\ \le\ \sum_{c\in L_z\setminus I_b}\Big(\log p_c-\log\big(\delta'a\eta(k-2)\big)-\log\big(1-\tfrac{p_c}a\big)\Big). \tag{6}$$

**Lemma 3.** For $s=2$, $k\ge6$ and for $s=3$, $k\ge8$, and all $p\in(0,1/n]$,
$$ \frac{g(p)}{s(s-1)}+\log(1-\delta)\ge0,\qquad
 \log p-\log\big(\delta'a\eta(k-2)\big)-\log\big(1-\tfrac pa\big)\ \le\ M\Big(\frac{g(p)}{s(s-1)}+\log(1-\delta)\Big). $$

By (5), (6) and Lemma 3, $E_b\ge0$ and $-k\log Y_b\le ME_b$. Hence $X\ge n(1+\frac1k\sum_bE_b)$ and $Y_b\ge1-\frac{ME_b}k$, and by (1), as $M=n(k-2)$,
$$ XP(H)+\sum_bY_bP(K_b)\ \ge\ nP(H)+\sum_bP(K_b)+\sum_b\frac{E_b}k\big(nP(H)-MP(K_b)\big)\ \ge\ P(G).\qquad\square $$

*Proof of Lemma 3.* Put $u=\lambda p$ and $A=\frac M{s(s-1)}$. Then $g(p)=u-1-\log u+g_0$, and $-\log(1-\frac pa)\le\frac p{a-p}\le\sigma u$ with $\sigma=\frac1{\lambda(a-1/n)}$. So the second inequality follows from
$$ A(u-1-\log u)-\log u-\sigma u+Ag_0+M\log(1-\delta)+\log Q\ \ge\ 0,\qquad Q=\lambda\delta'a\eta(k-2). $$
The part with $u$ is at least $-\frac{1+2\sigma+A\sigma}{A-\sigma}$. Use $\log(1+x)\ge\frac{2x}{2+x}$ in $g_0$, $M\log(1-\delta)\ge-\frac M{M-1}$ and $\log Q\ge1-\frac1Q$. For $s=2$: $\sigma\le\frac9{40}$, $A\ge8$, $Ag_0\ge2.4$, $Q\ge0.53$, and the
sum is positive. For $s=3$, $k\ge9$: $\sigma\le\frac15$, $A\ge7$, $Ag_0\ge2.1$, $Q\ge\frac45$, again positive. For $s=3$, $k=8$ the logarithms are estimated more closely ($\log\frac85\ge0.469$, $\log\frac54\le0.2296$); the smallest value of the difference of the two sides is
about $0.19$, with the 1% margins of the Lean version. The first inequality follows from $Ag_0\ge\frac M{M-1}$. $\square$

## 6. $K_{2,4}$-minor-free graphs

This section replaces the first proof of Lemma 4, which used the structure theorem of Ellingham, Marshall, Ozeki and Tsuchiya (EMOT, arXiv 1409.4632). The proof below uses Menger's
theorem only. It is the proof in Lean (folder [VertexRemoval/K24](VertexRemoval/K24/Theorem.lean)).

**Lemma 4.** Let $G$ be a 2-connected $K_{2,4}$-minor-free graph with at least three vertices, different from $K_5$ and $K_{3,3}$. Then $G$ has a removable vertex.

Let $G$ be 2-connected and $K_{2,4}$-minor-free without a removable vertex. $N(W)$ is the set of vertices outside $W$ with a neighbour in $W$. By definition of "removable":

> **(F)** A vertex of degree at most 3 has two non-adjacent neighbours of degree at least 4, or it has degree 3 and its neighbours are independent.

A connected set $W$ is *big* if $|N(W)|\ge4$; for one vertex this means degree at least 4. A *double link* from $a$ to $b$ consists of disjoint connected sets $A\ni a$, $B\ni b$ (the poles) and $L,M$, where $L$ and
$M$ both touch $A$ and $B$. Two double links with the same poles and disjoint $L,M,L',M'$ are a $K_{2,4}$ minor.

**Separations.** Let $W,Y$ be disjoint connected sets with no edge between them. By Menger there are four disjoint connected sets touching $W$ and $Y$, which is a $K_{2,4}$ minor, or at most three vertices separate $W$ from $Y$.
So there are disjoint connected sets $S\supseteq W$ and $F\supseteq Y$ with $N(S)=N(F)=:C$ and $|C|\le3$. (Take components twice.)

**Step 1 (minimal sides).** *Suppose there are such $S,F$ which both contain a big set. Choose $S$ minimal. Then every big $W\subseteq S$ has $C\subseteq N(W)$.* Otherwise some $c\in C$ is not adjacent to $W$. Then $W$ and
$Y=F\cup\{c\}$ are not joined by an edge, and the separation of $W$ from $Y$ has a smaller side.

**Step 2 (pieces with two neighbours).** *Let $S$ be connected and $N(S)=\{a,p\}$. Then $S\cup\{a,p\}$ contains a double link from $a$ to $p$, with $L,M\subseteq S$, or $|S|=1$.* Induction on $|S|$. If there is no such link, some $q\in S$ separates $a$ from
$p$ in $S$. Each component of $S-q$ has the neighbours $\{a,q\}$ or $\{q,p\}$. Two components of the same kind give a double link, and so does a double link in one component. By induction there is at most one component of each kind, and it is a single vertex. If, say,
$\{a,q\}$ occurs, (F) for this vertex gives $\deg q\ge4$ and $q\not\sim a$. But $q$ has at most three neighbours: the two single vertices and $p$. So $S=\{q\}$.

**Step 3 (minimal sides are doubly linked).** *Let $S$ be as in Step 1. Then for all $a\ne b$ in $C$ there is a double link from $a$ to $b$ in $S\cup\{a,b\}$.*
If $|C|=2$ use Step 2; $|S|=1$ is impossible because $S$ contains a big set. Let $|C|=3$.

*(a) $S$ has two vertices $x,x'$ of degree at least 4.* By Step 1 both are adjacent to all of $C$, so $L=\{x\}$, $M=\{x'\}$ work.

*(b) $S$ has exactly one such vertex $x$.* This is impossible. By Step 1, $x$ is adjacent to all of $C$. Let $z\in S$ be a neighbour of $x$.
If $z$ has another neighbour $z'\in S$, then the first case of (F) fails for $z$, since the two neighbours would be $x$ and a vertex of $C$. So $N(z)$ is independent, hence misses $C$. By (F) $z'$ has degree 3, so $\{z,z'\}$ is big, and $C\subseteq N(z')$ by Step 1. This is
too much for a vertex of degree 3 adjacent to $z$. So $S$ consists of $x$ and neighbours $z$ of $x$ whose other neighbours are in $C$, and by (F) $N(z)=\{x,a,b\}$ with $a,b\in C$, $a\not\sim b$, both of degree at least 4.
Two such vertices $z,z'$ have a common neighbour $e\in C$. With the poles $\{x\}$ and $F\cup\{e\}$ and the sets $\{z\},\{z'\}$ and the two other vertices of $C$ this is a $K_{2,4}$ minor. So $S=\{x,z\}$; let $C=\{a,b,c\}$.
There is no double link from $a$ to $b$ outside of $S$, so a single vertex $p$ separates $a$ from $b$ in $G-S$. By symmetry $c$ is not on the side of $a$. Let $A_0\ne\emptyset$ be this side without $a$. Then $N(A_0)=\{a,p\}$. By Step 2 there is a double link from
$a$ to $p$ through $A_0$: if $A_0$ is a single vertex, then $a\sim p$ because $\deg a\ge4$, and (F) fails for this vertex. Extend the pole of $p$ to $b$ through $F$, and add $x$ and $z$: a $K_{2,4}$ minor.

*(c) All vertices of $S$ have degree at most 3.* By (F) they have degree 3, as each of them has a neighbour in $S$. An edge $zz'$ in $S$ is in no triangle: otherwise (F) gives $S=\{z,z'\}$, which contains no big set. So $\{z,z'\}$ is big and
$C\subseteq N(z)\cup N(z')$. There is one more neighbour $t\in S$, say of $z'$, and $N(z)=\{z',a,b\}$, $N(z')=\{z,t,c\}$. The same for the edge $z't$ gives $N(t)=\{z',a,b\}$. So $S\cup C$ is $K_{3,3}$ without a vertex, up to edges in $C$. The sets $\{z\},\{t\}$ link $a$ and $b$, and also $a$ (or
$b$) and $\{c,z'\}$.

**Step 4.** *There are no two sides as in Step 1.* Let $S$ be minimal, and let $S'\subseteq F$ be minimal on the other side, with separator $C'$. As $G$ is 2-connected, two disjoint paths join $C$ to $C'$ outside of $S\cup S'$. By Step 3 there are double links between their ends in $S$ and in $S'$. Together this is a $K_{2,4}$ minor.

**Step 5 (the end).** So any two disjoint big sets are joined by an edge. In particular the vertices of degree at least 4 are pairwise adjacent, and by (F) all others have degree 3 and independent neighbours. Two adjacent vertices of degree 3 form a big set.
If all degrees are at least 4, $G$ is complete, and $G=K_5$. Otherwise there is an edge $zy$ with both degrees 3. Let $N(z)=\{y,a,b\}$, $N(y)=\{z,p,q\}$. Suppose there is another vertex $r$. It is not adjacent to $z,y$, so it has degree 3, and its neighbours are
among $a,b,p,q$ (a neighbour $s$ elsewhere has degree 3 too, and $\{r,s\}$ is not joined to $\{z,y\}$).
Say $N(r)=\{a,b,p\}$. Then $q$ has degree 3, since otherwise it would be joined to $\{r,p\}$. We may assume $\deg a=3$. The sets $\{y,q\}$ and $\{r,a\}$ show $q\sim a$, so $N(a)=\{z,r,q\}$. The third neighbour $s$ of $p$ is another vertex like $r$, and $N(s)=\{b,p,q\}$.
If $\deg b=3$, also $q\sim b$, and $b$ has four neighbours $z,r,s,q$. If $\deg b\ge4$, then $\deg p=3$, and $b$ has another neighbour $t$, again like $r$. But $a,p,q$ have their three neighbours already, a contradiction. So $V=N(z)\cup N(y)$. Both sets are
independent, and all degrees are at least 3: $G=K_{3,3}$. $\square$

*Check.* Part C of the checker tests all 34,541 graphs of our list of 2-connected $K_{2,4}$-minor-free graphs on 3 to 10 vertices. Only $K_5$ and $K_{3,3}$ have no removable vertex, and only seven others need $e=2$: the
prism and the cores $A,A^+,B,B^+,C,C^+$. (The list was generated by our own program. It is a local file, not in the repository. A separate enumeration by the reviewer gives the same graphs.)

**Proof of Theorem 2.** Induction on the number of vertices. An isolated vertex can be removed. If a set $S$ has at most one outer neighbour and does not contain all other vertices, glue at this vertex: $K_1$, $K_2$ and hanging blocks that are weighted $k$-ECC are allowed
(`Wecc/Hanging.lean`). $K_5$ is a hanging clique and $K_{3,3}$ is `wecc_K33`. Otherwise $G$ has a removable vertex $z$. The graphs $H$ and $K_b$ are smaller minors of $G$, so Theorem 1 applies. $\square$

**Fewer colours.** For $k=6$ the argument works with vertices of degree 2, but the 3-connected graphs have to be supplied, without any strips. By the classification of EMOT (arXiv 1409.4632) these are:

| $k$ | needed | status |
|---|---|---|
| 6 | all $G^{(+)}_{N,a,b}$, the prism, $A,A^+,B,B^+,C,C^+$, and $D$ | $G^{(+)}_{N,a,b}$, prism, $B$, $C$: paper, refereed (local notes). $A,A^+$ ([StarStrips](StarStrips.md)), $B^+,C^+$ ([PlusCores](PlusCores.md)): paper by Codex, not reviewed. $D$ = prism plus a vertex joined to a triangle, now covered by [the triangle extension](VertexRemovalSix.md) |

So everything about strips is settled for $k\ge6$: partial rims and spines, spokes, lists with blocks, strips on sporadic cores.
For $s=3$, $k=7$ the bound $f\ge0$ fails at $p=\frac1n$, so the tangent of §4 alone does not suffice. The [proof for seven colours](VertexRemovalSeven.md) uses the edge between two neighbours and keeps some slack in AM–GM.
For $k=5$ the inequality of §3 (in its first form) still holds in numerical tests over the critical weights for $s=2$, with margin about $0.01$, but the estimates of §5 are too weak. I have no proof for $k=5$.

## 7. Remarks

* The condition on the light end cannot be dropped: $K_{2,m}$ arises from $K_{2,m-1}$ by adding a vertex of degree 2, and it is not $k$-ECC for large $m$. There both ends have many neighbours.
* Why it is short: the earlier proofs constructed a law on the whole graph for every list assignment. Here the laws of $H$ and $K_b$ are black boxes, and
  different lists are paid for locally. A colour that is missing at one end costs a part of the $K$-term of order $k^{-2}$ and gives a gain of order $k^{-2}$ in the $H$-term. The $\delta$-term recovers most of the cost,
  because the $k$-th root makes even a small weight at the missing colours count almost fully.
* Lean: `VertexRemoval/Scalar.lean` (Lemmas 2 and 3), `Marginals.lean` (resampling, nearly critical weights), `Critical.lean` (lower bound, Lemma 1), `Decompose.lean` (§3, with general parameters), `Main.lean` (counting, the end, (5), (6)), `SevenScalar.lean`, `SevenBounds.lean`, `Seven.lean` ($s=3$, $k=7$),
  `Isolated.lean` (Theorem 1 for the graphs $H$ and $K_b$ themselves). For §6, in the folder `K24`: `Sets.lean` (separations, Step 1), `Strip.lean` (Step 2), `Ends.lean` and `Sides.lean` (Steps 3 and 4), `Finish.lean` (Step 5),
  `Theorem.lean` (minors, gluing, the induction).
