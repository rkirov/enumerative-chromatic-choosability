# Wheels with any set of rim edges replaced by strips

26 December 2026. Research proof by Claude. **Not independently reviewed and not in Lean.** It uses earlier
results of this programme, listed in §2 with their status. Checker: [check_partial_wheels.py](check_partial_wheels.py).

## 1. Statement

**Theorem.** Let $k\ge5$, and let $G$ be a wheel with hub $h$ and rim $r_1,\dots,r_q$, $q\ge3$, in which any set $F$ of
rim edges is replaced by strips ($xy$-outerplanar pieces). Then $G$ is weighted $k$-ECC.

Known before: $F$ empty (cone), $|F|=1$, $F$ all rim edges, and the case in which at most one kept rim edge is
*isolated*, that is, has strips on both sides. New is any number of isolated kept edges.

Not covered: a spoke replaced by a strip in addition to a proper subset of the rim, and $k=4$.

Notation. $\rho=(k-1)/(k-2)$. A strip whose face has $m\ge1$ interior vertices has $A_m$ colourings for unequal and
$D_m=A_m+(-1)^{m+1}$ for equal end colours, $A_m=((k-1)^{m+1}-(-1)^{m+1})/k$. Put $t_m=D_m/A_m$, so
$t_2\le t_m\le t_1=\rho$ and $t_2=1-1/(k^2-3k+3)$.

## 2. What is used

| Input | Status |
|---|---|
| (Φ) For lists $B,M_1,\dots,M_N$ there are bijections $\ell_h:B\to[k]$, $\ell_i:M_i\to[k]$ with $\ell_i=\ell_h$ on $M_i\cap B$, such that no $\tau_i=\ell_{i+1}^{-1}\ell_i$ has a cycle of length $\ge2$ inside $M_i\cap M_{i+1}$ | Lean, `lemmaPhi` |
| (R1) Row plans at list size $n\ge5$ | Lean, `fr_row`, `r1Hyp_of_five` |
| (R1) at $n=4$, for $s\in[9/10,4/3]$, $t\in[12/13,4/3]$ | exact certificate, §5 |
| Theorem P0: the case without isolated kept edges. Its proof is used, not only its statement | paper, refereed (local notes `FABLE_R16A_PARTIAL.md`, `REFEREE_R16A.md`) |
| The case $\lvert F\rvert=1$ | paper, refereed (`FABLE_SIT.md`, Corollary 1) |

(R1) says the following. Let $U,V$ be sets of $n$ colours, $d_0\in U$, $e_0\in V$, and let $C$ be the $n\times n$ matrix with
zero diagonal, $s$ in the other cells of row 0, $t$ in the other cells of column 0, and 1 elsewhere. If $e_0=d_0$ or
$U\ne V$, there is a nonnegative matrix on $U\times V$, zero on equal colours, with the line sums of $C$ (where $d_0$ and $e_0$
have the special sums) and with entropy at least that of $C$.

## 3. Set-up

Let $|F|\ge2$. The *junctions* $u_1,\dots,u_N$ are the rim vertices at an end of a strip, in cyclic order, with lists
$M_i$. Here $N\ge3$. Between consecutive junctions the rim is a *segment*: a strip, an isolated kept edge, or an
arc of at least two kept edges. After an isolated edge the next segment is always a strip.

Take the labels of (Φ) for $B=L_h$ and the $M_i$. Let $\varphi$ be a uniform proper $k$-colouring of $G$ and $\mu^0$ the law of the
labels $(b,x_1,\dots,x_N)$ of the hub and the junctions. We use a new law $\mu$ of labels, and the colours $\psi_h=\ell_h^{-1}(b)$,
$\psi_i=\ell_i^{-1}(x_i)$. Under $\mu^0$ these colours are uniform on their lists, and $\psi_i\ne\psi_h$. They are proper on an
isolated edge only if the labels happen to be consistent there. This is what $\mu$ repairs.

The proof of P0 gives the theorem for every law $\mu$ with these properties:

1. $\psi_i\ne\psi_h$ always, and $\psi_i\ne\psi_{i+1}$ on every isolated edge $u_iu_{i+1}$;
2. every $\psi$ is uniform on its list;
3. for every strip and every arc, the law of $(b,x_i,x_{i+1})$ is the same as under $\mu^0$;
4. $H(\mu)\ge H(\mu^0)$.

Indeed Jensen's inequality for $\mu$ gives
$$
\log Z\ \ge\ H(\mu)+\sum_{h,\,u_i}\log g+\sum_{\text{strips}}\mathbf E\log W_i+\sum_{\text{arcs}}\mathbf E\log V_i ,
$$
the bounds for $W_i$ and $V_i$ in P0 depend only on the laws in 3 and on (Φ), and with $H(\mu^0)$ their constants add up to
$\log P(G,k)$. An isolated edge has no interior vertices and contributes 0.

*Ratios.* P0 needs bounds for the ratio of each strip and arc. These depend only on the multiset of the other
segments, in which all kept edges combine to $(J-I)^L$, where $L$ is their total number. If $L\ge2$, Lemma R^arc of
P0 applies verbatim, since its proof uses only $L\ge2$. For $L=1$ use Lemma R¹⁺ of the same note. For an arc the
other segments contain two strips, and further kept edges only improve the bound.

## 4. The new law

For an isolated edge $e=u_iu_{i+1}$ write $u=u_i$, $v=u_{i+1}$, and $w=u_{i+2}$ for the other end of the strip after $v$. As
$N\ge3$, $u,v,w$ are different. **We change only the labels $x_v$**, one for each isolated edge.

**The law at one edge.** Fix the hub label $b$ and the label of $w$. Under $\mu^0$ the pair $(x_u,x_v)$ has mass
proportional to
$$
 (1+(s-1)[x_u=x_w])\;[x_u\ne x_v]\;(1+(t-1)[x_v=x_w]),\qquad x_u,x_v\in[k]\setminus b ,
$$
where $t=t_m$ belongs to the strip $vw$, and $s=(a+d)/a$ with $aJ+dI$ the product of the matrices of the remaining segments
(those from $w$ around to $u$). This is the matrix $C$ of (R1) for $n=k-1$, with special row and column $x_w$.

Put $U=M_u\setminus\ell_u^{-1}(b)$, $V=M_v\setminus\ell_v^{-1}(b)$, $d_0=\ell_u^{-1}(x_w)$, $e_0=\ell_v^{-1}(x_w)$. If $U=V$, then
$\tau=\ell_v^{-1}\ell_u$ maps $U$ onto itself, and $U\subseteq M_u\cap M_v$. By (Φ) it has no cycle of length $\ge2$ there. So $\tau$ is the
identity on $U$ and $e_0=d_0$. Hence (R1) applies in every case. It gives a law of $(x_u,x_v)$, given $b$ and $x_w$, with

* the same law of $x_u$ and the same law of $x_v$ as before,
* different colours at $u$ and $v$,
* entropy at least the previous one.

Let $\kappa_e(x_v\mid b,x_u,x_w)$ be its conditional probabilities, and $\kappa^0_e$ those of $\mu^0$.

**The whole law.** Let $v_1,v_2,\dots$ be the second ends of the isolated edges and $y$ the labels of the hub and of all other
junctions. Every $u$ and every $w$ above belongs to $y$: the vertex $u$ is preceded by a strip, and $w$ is the end of a strip, so
neither is the second end of an isolated edge. The rim neighbours of $v_j$ in the cycle of segments are its own
$u$ and $w$. So under $\mu^0$ the labels $x_{v_j}$ are independent given $y$, and
$\mu^0(y,x)=\mu^0(y)\prod_e\kappa^0_e$. Define
$$
 \mu(y,x)=\mu^0(y)\prod_e\kappa_e(x_{v}\mid b,x_u,x_w).
$$

**Verification.** The law of $(b,x_u,x_w)$ is unchanged, so for each $e$ the law of $(b,x_u,x_v,x_w)$ is the one constructed
above.

1. $\psi_u\ne\psi_v$ by construction. All $x_i\ne b$ as before, so $\psi_i\ne\psi_h$: a common colour has the same label in both lists.
2. The law of $(b,x_v)$ is unchanged, and so are those of all labels in $y$.
3. The strip after $v$ has the pair $(x_v,x_w)$, whose law given $b$ is unchanged. All other strips and all
   arcs have both ends in $y$.
4. By the chain rule
   $H(\mu)-H(\mu^0)=\sum_e\big(H_\kappa(x_v\mid b,x_u,x_w)-H_{\kappa^0}(x_v\mid b,x_u,x_w)\big)$.
   The law of $(b,x_u,x_w)$ is common, so each term is the average over $(b,x_w)$ of the entropy differences in (R1), which are $\ge0$.

**The range of $s$ and $t$.** Here $t\in[t_2,\rho]$. The segments from $w$ to $u$ contain a strip, since $u$ is preceded by one.
If they contain only strips, $s\in[t_2,\rho]$. This is clear for one strip. For $j\ge2$ strips $a\ge(k-1)(k-2)^2-2(k-2)$ by the product formula
$(aJ+dI)(a'J+d'I)=((k-1)aa'+ad'+a'd)J+dd'I$ on $k-1$ labels, and $|s-1|=1/a$, which is smaller than $1-t_2$. If they also contain kept edges,
Lemmas R^arc and R¹⁺ give $s\ge1-1/((k-2)^2+1)$ and $s\le\rho$. So always
$$
 1-\tfrac1{(k-2)^2+1}\le s\le\rho,\qquad t_2\le t\le\rho .
$$

* $k\ge6$: with $n=k-1\ge5$, Lean has (R1) for $s\in[\frac{n-1}{n+1},\frac{n-1}{n-3}]$ and
  $t\in[1-\frac1{n^2-3n+3},\frac{n-1}{n-2}]$. Both contain our ranges, since
  $\frac1{(k-2)^2+1}\le\frac2k$ and $\frac{k-1}{k-2}\le\frac{k-2}{k-4}$, and since $\rho$ and $1-t_2$ decrease in the list size.
* $k=5$: the ranges are $[9/10,4/3]$ and $[12/13,4/3]$, covered by §5.

This proves the theorem for $|F|\ge2$. $\square$

## 5. The certificate at list size four

The checker gives rational matrices for the three zero patterns of `R1Hyp` at the four corners of
$[9/10,4/3]\times[12/13,4/3]$, with exact line sums. Bilinear interpolation keeps zeros and line sums, and the entropy
$\sum-x\log x$ is concave. The reference entropy $-(n-1)(s\log s+t\log t)$ exceeds its interpolation by at most
$(n-1)\big((b-a)^2/a+(d-c)^2/c\big)/8<0.147$ on $[a,b]\times[c,d]$. After subtracting this, the smallest margin is $0.346$.

## 6. Tests

* The gain in (R1) per unit of mass was computed for all zero patterns that (Φ) allows, for $k=4,5,6,7,9$ and three values each of $s$ and $t$. It is positive in every row for $k\ge5$, at
  least $0.038$ at $k=5$. At $k=4$ a few rows are negative, but the average over $x_w$ is positive for every pattern tested. (The $k=4$ run is not part of the checker.)
* The complete law $\mu$ was built for random lists at $k=5$ on wheels with segment sequences such as strip, edge, strip, edge and with three
  isolated edges. Properties 1–4 held in all cases.

These are floating point tests. They do not replace the proof.

## 7. Remarks

* Why the earlier method stopped: it made the labels consistent at every isolated edge by swapping two labels, depending on the hub colour. Three
  isolated edges can force such swaps to create a cycle on a strip, where the strip inequality fails. Here
  the labels stay fixed, so the strips keep the good bijections of (Φ). The cost moves to a single vertex, where it is a gain.
* The step at an isolated edge does not limit $k=4$: the average above is positive there. The strip inequalities do.
* For Lean, $k\ge9$ needs no new certificate: the one-vertex strip range $R\le\rho^2(1+1/a_+)$ of P0, $a_+=(k-1)(k-2)(k-3)+2k-5$, is below the
  proved bounds $1.31$ ($k=9$, `ch1_extended_plus`) and $1.27$ ($k\ge10$, `ch1_extended`). For $5\le k\le8$ it slightly exceeds the formalized bound $\rho^2(1+1/(k(k-2)(k-3)))$, so the certificates would have to be regenerated.
* Next: the same step for partial spines with two hubs, and for a replaced spoke. In the second case the vertex without a spoke may have the label $b$,
  so the matrix gets an extra row. That is not done here.
