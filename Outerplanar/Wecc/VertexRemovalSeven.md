# Seven colours by vertex removal

28 December 2026. Research proof by Codex, pending independent review. The general scalar certificate lemma is [proved in Lean](VertexRemoval/Seven.lean). The endpoint evaluations and graph argument still need formalization.
[Exact rational checker](check_vertex_removal_seven.py). The existing [Lean theorem](VertexRemoval/K24/Theorem.lean) covers eight colours and up.

**Claim.** The degree-three case of [VertexRemoval, Theorem 1](VertexRemoval.md) holds for $k=7$.
Consequently every $K_{2,4}$-minor-free graph is weighted $k$-ECC and hence $k$-ECC for every $k\ge7$.

Indeed, use the induction in §6 of that note. Its structural lemma, exceptions $K_5$ and $K_{3,3}$, gluing argument and smaller minors are unchanged. Degrees at most two already work at seven. Only the following local assertion needs proof.

Let $z$ have three neighbours. There are at most two nonedges among them, and each nonedge $b$ has an endpoint $j$ with at most two neighbours besides $z$. Write $i$ for the other endpoint. Suppose $H=G-z$ and every $K_b=H/ij$ are weighted 7-ECC. We prove the same for $G$.

Choose **any adjacent pair** of neighbours $u,v$ and call the third neighbour $w$. Every nonedge joins $w$ to a member of $\{u,v\}$. Either end can be the light end $j$ if both qualify. Put
$$D_i=|L_z\setminus L_i|,\qquad E=D_u+D_v.$$
The key is that $u,v$ always block distinct colours. If $E$ is small this bounds the largest weight at $z$. If $E$ is large, each omission at $u,v$ contributes to at most one nonedge. When $E=0$ we also keep some slack in AM–GM.

## 1. Nearly critical weights

Use §2 of [VertexRemoval](VertexRemoval.md), including the positive lower bound for the normalized partition function. We can assume $P(G)>0$ and it suffices to prove the result with all marginals at most $1/K$, where
$$K=6.9999,\qquad N=K-3=3.9999.$$
Finite decimals in this note are exact. Normalize weights separately at each vertex to sum to one. Write $p_c$ for the weights at $z$, extended by zero off its list, $r=\max p_c$, and $W$ for the mass at $z$ left by its neighbours. Probabilities are under the weighted law on proper colourings of $G$.

At any vertex of degree at most three a colour is free with probability at least $N/K$. Conditional on the other colours its probability, when free, is at least its weight. Thus each weight there is at most $1/N<.2501$. At a light end $j$ a colour outside $L_z$ has weight at most $1/(N+1)$ since only two neighbours can block it.

Also $p_c\ge U=.0524$ on $L_z$. Indeed $W\ge1-3(.2501)$ and
$\mathbb E(1-W)\le3/K$ by the marginal bounds at the neighbours. Hence
$$
1-6/K\ \le\ \Pr(z=c)\ \le\ p_c\,\mathbb E(1/W)
\ \le\ p_c\left(1+\frac{3}{K(1-3(.2501))}\right).
$$

We will use the following parameters. The last three columns enter in §§3–4.

| $E$ | upper bound $R$ on $r$ | $t$ | $b_0$ | $d$ |
|---|---|---|---|---|
| 0 | .201 | 1 | 0 | 0 |
| 1 | .219 | .65 | .065 | .001 |
| 2 or 3 | .234 | .65 | .22 | .0095 |
| at least 4 | .2501 | .65 | .5 | .025 |

**Proof of the second column.** Scale the probability measure by $K$. Restrict to the event that a colour of weight $r$ is free, then scale down to total mass exactly $N$ and denote this submeasure by $\nu$. Each vertex-colour event has mass at most one. By resampling $z$, $r\int 1/W\,d\nu\le1$. Cauchy–Schwarz gives
$$
N^2 r\le\int W\,d\nu\le N-\int(p_{\psi_u}+p_{\psi_v})\,d\nu .
$$
The last inequality uses the edge $uv$. For a side $i=u,v$, at most $D_i$ mass uses colours outside $L_z$, so its integral is at least $(N-D_i)U$. If $D_i=0$, the unused portions of the seven unit capacities sum to $7-N$, giving the stronger lower bound $1-(7-N)r$. Thus the sum of integrals is at least
$$
\begin{cases}
2-2(7-N)r & E=0,\\
1-(7-N)r+(N-1)U & E=1,\\
(2N-E)U & E=2,3.
\end{cases}
$$
Solving gives the displayed bounds. For $E\ge4$ use $1/N$.

## 2. The two partition function terms

Use the counting identity and inequality (1) of the original proof, with $P$ the ordinary seven-colouring count,
$$P(G)=4P(H)+\sum_b P(K_b),\qquad 5P(K_b)\le P(H).$$
Take $a=1-2R$, $\delta=.05$, $\delta'=.04875$, $I_b=L_z\cap L_i\cap L_j$ and $J_b=L_z\setminus I_b$.
For a proper colouring $\psi$ of $H$ put
$$m=1-\sum_{i\sim z}p_{\psi_i},\quad \tau=\#\{b:\psi_i\notin I_b\},\quad \alpha(c)=(1-3p_c)^{1/3}.$$
For now let $A_i=\alpha$ on each neighbour list. Below we modify $A_i$ when $E=0$. The only requirement besides positivity is $\prod_{i\sim z} A_i(\psi_i)\le m$, which holds by AM–GM for the original choice. As in (2) there,
$$
W\ge .95^\tau\prod_{i\sim z} A_i(\psi_i)
 +\sum_b\left(\sum_{c\in I_b}p_c[\psi_i=\psi_j=c]
 +\delta'[\psi_i\notin I_b]m\right).
$$
Indeed $1-.95^\tau\ge\delta'\tau$ and the only possible repeat is a single equal nonedge.

Multiplying by the weights and summing gives
$$\frac{Z(G)}{\prod g_i}\ge X P(H)+\sum_b Y_b P(K_b),$$
where $g_i$ is the geometric mean at vertex $i$. For the first term, apply weighted ECC of $H$ to the modified neighbour weights. Write
$$
\ell(x)=-\tfrac13\log(1-3x),\quad
F(x)=\log\frac{1-3x}{4x}+(12.25+b_0)(x-1/7).
$$
Let $h_c=[c\notin L_w]$ and $s_c=[c\notin L_u]+[c\notin L_v]$ for $c\in L_z$. Taking logarithms gives
$$
7\log(X/4)=\sum_{c\in L_z}\big(F(p_c)+(h_c+s_c)\ell(p_c)\big)
 +\sum_b |J_b|\log .95+T,
\qquad T=\sum_{i\sim z}\sum_{c\in L_i}\log(A_i(c)/\alpha(c)).
$$
The linear term sums to zero, allowing a separate slope in each row.

For the term of $b$ write $\beta$ for the normalized weights at $j$. Sum over $j$ first, retaining only colourings where the colour at $i$ is allowed by all neighbours of $j$ in $H$. This gives a lower bound by the weighted count on $K_b$ with merged list $L_i$ and weights at $i$ multiplied by
$$
\zeta(c)=
\begin{cases}
\beta_c p_c & c\in I_b,\\
\delta'(1-2/N)(a-p_c) & c\in L_i\setminus I_b .
\end{cases}
$$
For the second line at most two colours at $j$ are forbidden, and $m\ge a-p_c$. Using weighted ECC of $K_b$ and cancelling the common colours gives
$$
Y_b^7=\frac{\prod_{x\in L_i\setminus I_b}\zeta(x)}
 {\prod_{y\in L_j\setminus I_b}\beta_y\prod_{c\in J_b}p_c}.
$$
Match each $c\in J_b$ to itself on each end where present. On each end separately match the remaining slots bijectively to colours outside $L_z$. If $c$ is present at $i$, its mate at $j$ lies outside $L_z$ and has weight at most $1/(N+1)$. Otherwise $p_x=0$ on its matched slot at $i$ and $\beta_y\le1/N$. As
$\delta'(1-2/N)N\ge2(.04873)$ and $\delta'(1-2/N)(N+1)\ge2.5(.04873)$, this proves
$$
-7\log Y_b\le\sum_{c\in J_b} M(p_c),\qquad
M(x)=\max\left(0,\log\frac{x}{.04873\cdot 2a},\log\frac{x}{.04873\cdot 2.5(a-x)}\right).
$$

## 3. Paying for the nonedges

Define
$$
C_t=1-t+t\log t,\qquad q(x)=-\log .95+\frac{t}{20}M(x),\qquad
n_c=\#\{b:c\in J_b\}.
$$
The tangent to the exponential at $\log t$ gives
$$7(1-Y_b)\le 7 C_t+t\sum_{c\in J_b} M(p_c).$$
The right side is nonnegative. Since $X\ge4(1+\log(X/4))$ and $5P(K_b)\le P(H)$, it suffices that
$7\log(X/4)\ge\sum_b(7C_t+t\sum_{c\in J_b}M(p_c))/20$.
There are at most two nonedges. Substitution reduces this to
$$
\boxed{\quad
\sum_{c\in L_z}\left(F(p_c)+(h_c+s_c)\ell(p_c)-n_c q(p_c)\right)+T
\ \ge\ .7 C_t .\quad} \tag{*}
$$

**When $E>0$**, take $T=0$. We have $n_c\le 2$ and, when $h_c=0$, $n_c\le s_c$.
For $0<x\le R$ the following three scalar bounds hold in each of the last three rows of the table. Section 5 proves them.
$$
 F\ge-d,\qquad F+\ell-2q\ge-d,\qquad
 F+2\ell-2q-.12\ge-d. \tag{A}
$$
They imply a contribution of at least $.06s_c-d$ for each colour. When $h_c=0$ interpolate linearly between $s_c=0,2$ using the first and third bounds. When $h_c=1$ use the second bound at $s_c=0$ and the third at $s_c=2$, discarding one extra $\ell\ge0$ at the latter endpoint. This also covers $s_c=1$. Summing gives $.06E-7d\ge.7C_{.65}$ in every row, as required.

## 4. When both adjacent lists equal the list at z

Now $E=0$, $t=1$, and $s_c=0$ throughout. The only omissions are at $w$, each potentially charged twice. For $0<x\le .201$ put
$$
L(x)=\log(1-2x)-\tfrac23\log(1-3x),\qquad B=.022,\qquad
D(x)=\max(0,B-L(x)).
$$
Multiply $\alpha(c)$ at $u,v$ by $\exp(-D(p_c)/2)$ and at $w$ by $\exp(B)$ on colours outside $L_z$ only. These are the new $A_i$. When $\psi_w\in L_z$ their product has only decreased. Otherwise put $x=p_{\psi_u},y=p_{\psi_v}$. The log of the ratio of $m$ to the old product is at least
$$
\log(1-x-y)-\tfrac13\log((1-3x)(1-3y))
\ \ge\ \tfrac12(L(x)+L(y))
\ \ge\ B-\tfrac12(D(x)+D(y)).
$$
The middle inequality is AM–GM for $1-2x,1-2y$. Thus the required product bound survives. Since $|L_w\setminus L_z|=\sum_c h_c$,
$$T=\sum_{c\in L_z}(B h_c-D(p_c)).$$
The first row of the table has the scalar bounds
$$
 F\ge0,\qquad F+L-B\ge0,\qquad
 F+\ell-2q+B\ge0,\qquad F+\ell-2q+L\ge0. \tag{B}
$$
The first two give $F-D\ge0$ for a present colour. The last two give $F+\ell-2q+B-D\ge0$ for a missing colour. This proves (*) because $C_1=0$, completing the reduction.

## 5. A finite certificate for (A) and (B)

Here is a reproducible proof over the entire intervals. Run from the repository root

```sh
python3 Outerplanar/Wecc/check_vertex_removal_seven.py
```

Move $d$ to the left in (A). Expand every occurrence of $-2q$ into three alternatives, one for each branch of $M$. The minimum of the three is the desired expression. This gives $8+3\cdot7=29$ smooth functions $J$. Each is a linear function plus a negative multiple of $\log x$ and nonnegative multiples of $\log(1-3x),\log(1-2x),\log(a-x)$, with constants. Consequently $J'$ is concave on $(0,R]$, being a constant minus a sum of nonnegative multiples of reciprocals of positive affine functions.

For each function take $r_0$ from the table below and $s_0=r_0+.001$. Entries are in thousandths except for the explicit fraction. Branch order is $0$, then the denominator involving $2a$, then the one involving $2.5(a-x)$.

| $E$ | $F$ | $F+L-B$ | $F+\ell-2q$ (add $B$ if $E=0$) | last bound in (A) or (B) |
|---|---|---|---|---|
| 0 | $1/7$ | 125 | 107, 120, 124 | 102, 113, 116 |
| 1 | 140 | | 106, 114, 117 | 91, 97, 99 |
| 2 or 3 | 134 | | 104, 112, 115 | 90, 96, 97 |
| at least 4 | 126 | | 101, 108, 111 | 87, 93, 95 |

The checker verifies
$$
0<r_0<s_0<R,\qquad J'(r_0)\le0<J'(s_0),\qquad
J(r_0)+.001J'(r_0)\ge0,\qquad J(R)>0 .
$$
By concavity $J'$ is nonpositive to the left of $r_0$, and at least $J'(r_0)$ between $r_0$ and $s_0$. This proves $J\ge0$ up to $s_0$. To its right the nonnegative set of $J'$ is an interval containing $s_0$, so the minimum is at $s_0$ or $R$.

All arithmetic in the checker uses integers and rational numbers. For $1\le y\le2$ use $z=(y-1)/(y+1)$ and
$$
0\le\log y-2\sum_{i=0}^9\frac{z^{2i+1}}{2i+1}
\le\frac{2z^{21}}{21(1-z^2)}
$$
by summing the geometric tail. Smaller arguments are doubled, subtracting an enclosure of $\log 2$ each time. The only equality in the left endpoint tests is $F(1/7)=F'(1/7)=0$ for $E=0$, evaluated symbolically. All other endpoint lower bounds exceed $.00087$ after including $d$. The checker also verifies the numerical implications in §1, the two coefficients in §2 and the budget in §3.

## Lean handoff

* [Marginals.lean](VertexRemoval/Marginals.lean) already takes an arbitrary $K<k$ in `wecc_of_near_min`. Use [Critical.lean](VertexRemoval/Critical.lean) for `lower_bound` and the resampling identities. The restricted measure in §1 is a scaled finite sum. One can avoid Cauchy–Schwarz by summing $W+(Nr)^2/W\ge2Nr$ against it.
* Keep [Scalar.lean](VertexRemoval/Scalar.lean)'s `Adm` for the existing proof. Several consequences of `Adm` fail at seven. Separate the new scalar lemma from the graph argument. [Seven.lean](VertexRemoval/Seven.lean) proves `Seven.branch_nonneg` for the logarithmic normal form in §5, including derivative concavity. For each checker tuple $(q,h,o,j)$ in `branches` use the following parameters in Lean
  $$
  A=12.25+b_0,\quad B=1+\tfrac{t}{10}[j=1\text{ or }2],\quad
  C=q,\quad D=h,\quad E=\tfrac{t}{10}[j=2].
  $$
  Start the constant $k$ at $-A/7-\log 4+o+d$. For a branch with $j\ne\mathrm{None}$ add $2\log .95$. For $j=1$ add $(t/10)\log(.04873\cdot 2a)$, for $j=2$ add $(t/10)\log(.04873\cdot 2.5)$. Here $B,E,k$ are local parameter names in `branch`. The slope tests are rational and only `hleft` and `hright` require log bounds.
* Parameterize [Decompose.lean](VertexRemoval/Decompose.lean)'s product bound by $A_i$, the cap by $R$ and the remaining light mass by $1-2/N$. The terms `Tb`, the graph `mrg` and the resampling step retain their meaning. The matching in §2 can instead be done by splitting each list difference into its inside and outside parts and comparing cardinalities.
* Reuse `count_G` and `count_le` from [Main.lean](VertexRemoval/Main.lean). The isolated-vertex conversions in [Isolated.lean](VertexRemoval/Isolated.lean) and the induction in [K24/Theorem.lean](VertexRemoval/K24/Theorem.lean) need a case split at degree three and seven colours. The structural argument has no new cases.
