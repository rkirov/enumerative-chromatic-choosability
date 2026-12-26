# Weighted ECC for the sporadic cores B⁺ and C⁺

26 December 2026. Research proof by Codex with finite certificates. Awaiting
independent review and Lean formalization. This continues [StarStrips](StarStrips.md)
and uses the covariance repair from the local R21A notes.

**Claim.** Both unsubdivided cores below are WECC for every $k\ge4$, for
arbitrary positive weights and arbitrary $k$-lists. The usual [ear and block
closure](Hanging.lean) applies. Replacing a leg by a path while deleting
the original edge remains open.

Start with independent roots $f,e,g$ and an edge $cd$ whose two ends see
all three roots. Complete the graph in one of the following ways.

* $B^+$ has an edge $ab$ with $a$ seeing $f,e$ and $b$ seeing $e,g$.
* $C^+$ has a triangle with one distinct root adjacent to each vertex.

The main simplification for $C^+$ is to use the [triangle law](TriLaw.lean)
inside the piece. This leaves just **30 local configurations** for all
$k\ge6$. For $B^+$ we condition on the label at $e$, then average the
entropy over this label. Some conditional bounds on their own are negative.

## 1. Common reduction and repair

Let $t=(x,y,z)$ be the root labels and $n=k-|\{x,y,z\}|$.
In ordinary colours the extension counts of the two pieces are $n(n-1)$ and

$$
 W_B=(k-|\{x,y\}|)(k-|\{y,z\}|)-n,\qquad
 W_C=(k-1)(k-2)(k-3)+(k-2)\sum_{i<j}[t_i\ne t_j]-[n=k-3].
$$

Use root masses $N(t)=n(n-1)W(t)$, total $P$, and law $\nu=N/P$.
Every coordinate is uniform. Ignore zero mass triples.
By [StarStrips §1](StarStrips.md), it suffices on each piece to achieve
conditional entropy at least its mean log ordinary count, with each vertex
marginal uniform on its list after mixing. Indeed for each root choice
the log-sum inequality gives entropy plus expected log weights, so these
piece laws give the weighted bound. A direct bound on the mean log weighted
extension count by the same expression suffices as well.

At $k\ge5$ label the roots in order $(f,e,g)$ by [the three-list
labelling](K33Label.lean). The two pairs involving $e$ agree on common
colours. StarStrips §2 proves the required weighted bound for $cd$ in both
cases under exactly these masses. Only the other piece remains. Section 4
treats $k=4$ separately.

### Covariance repair

For a law on rows, take the uniform law $u_t$ on each row's allowed outputs.
Write $G$ for the average of log actual row size minus log ordinary row size,
$d$ for the vector of mixed vertex marginals minus uniform, and $H$ for the
mean within-row covariance matrix of the vertex-colour indicators.
On vectors of mean zero at each vertex suppose $H\ge\lambda I$, $\lambda>0$.

Put $a=-H^{-1}d$ on that subspace, and $F(c)=\sum_i a_i(c_i)$. Multiply
$u_t(c)$ by $1+F(c)-E_{u_t}F$. These are probability laws if the multiplier
is nonnegative. The marginal change is $Ha=-d$. The loss of entropy from
uniform is at most the chi-squared divergence by $\log x\le x-1$.
Thus the repaired excess over the target is at least

$$
 G-a^THa\ \ge\ G-\|d\|^2/\lambda . \tag{1}
$$

For $h$ output vertices, $\sqrt{2h}\|d\|\le\lambda$ suffices for nonnegativity
by summing the ranges of $a_i$. If every allowed marginal value is at least
half the largest at that vertex, $\sqrt h\|d\|\le\lambda$ suffices. Indeed
$\|\mathbf e_j-p\|^2=1-2p_j+\|p\|^2\le1$ at each allowed value.

## 2. C⁺ for k ≥ 5

### Triangle counts

By [TriLaw](TriLaw.lean) we may restrict the triangle outputs to

$$
 D=\{(x,y,z):x\ne y,\ y\ne z,\ p(x)\ne z,\ (y,z)\ne(p(x),x)\},
$$

in suitable coordinates, for an involution $p$ of the labels. Each projection
on two positions is the complement of a matching with multiplicity $k-2$.
Write $\pi_{ij}$ for the forbidden matching from position $i$ to $j$,
identity on consecutive positions and $p$ on the outer pair.
Each root-to-triangle constraint can be extended to a perfect matching
by filling in the partial matching of actual shared colours. Thus the pins
to avoid are $t_i=s_i(\text{root label}_i)$ for three arbitrary permutations.
In this section $t$ denotes the **pins** in triangle coordinates.

Let $c(t)$ count matched pairs of pins, $D_t$ the outputs avoiding the
corresponding pins, and $J=(k-1)(k-2)(k-3)$. Inclusion-exclusion gives

$$
 a_t=|D_t|=J+(k-2)(3-c(t))-[t\in D].
$$

For a value $x\ne t_i$ the number of such outputs at vertex $i$ with value $x$ is

$$
 n_{ix}(t)=(k-2)\left(k-3+\sum_{j\ne i}[x=\pi_{ji}(t_j)]\right)
             +[t^{i\gets x}\in D].
$$

Use zero for $x=t_i$. The possible sizes are
$J,H=J+k-2,V=J+2(k-2),W=V+k-3,U=W+1$, in order for three,
two, one, zero matches in $D$, and zero matches outside $D$.
The last case consists of $(x,p(x),x)$ for moved $x$.

### Lower bound for the covariance

We use $\lambda=2/(7k)$. For $k=5,6,7$, **spectrum** checks every involution
up to simultaneous relabelling and every pin triple. On the three surviving
$(k-1)$-sets the conditional covariance is at least
$2(k-1)/(7k(k-2))$ on centred vectors. Use the basis of differences with
the last available value, multiply by $7k(k-2)a_t^2$, then verify positive
definiteness by integer symmetric elimination. Deleting a uniformly chosen
value and recentering retains expected squared norm $(k-2)/(k-1)$ of
a centred vector. This proves the bound after averaging.

For $k\ge8$ let $F$ be as in §1, and take the uniform measure on $D$.
Its mean is zero, and the pair projections give
$E F^2\ge (k-3)\|a\|^2/(k(k-1))$ by Cauchy–Schwarz.
For fixed pins let $B=D\setminus D_t$ have probability $b\le3/k$.
Using $E(F1_{D_t})=-E(F1_B)$ gives

$$
 (1-b)\operatorname{Var}_{D_t} F
 \ge E F^2-E(F^2 1_B)/(1-b).
$$

For each output the probability of deletion over the pins is at most $3/k$.
Averaging and dropping the factor $1-b$ on the left gives at least
$(k-6)\|a\|^2/(k(k-1))$, as needed.

### Independent pins

We need exact control of the contribution from all $k^3$ triples with unit
mass. Let $\mu$ be the number of moved labels of $p$, and $m_x=[p(x)\ne x]$.
Compared to $p=1$, the counts of sizes $(J,H,V,W,U)$ change by
$\mu(-1,3,-3,0,1)$. Indeed the sum of $c$ is $3k^2$, the sum of
$\binom c2$ is $3k$, and $k-\mu$ triples have three matches.
The log gain is nonnegative since $UH^3\ge V^3J$, checked as a polynomial.

For each output vertex the summed marginal minus uniform is
$\beta(m_x-\mu/k)$, where

$$
 \beta=(k-3)\left[
 2(1/H-2/V+1/W)+(k-2)(1/J-3/H+3/V-1/W)
 +(4-k)(1/U-1/W)\right]. \tag{2}
$$

Here is a derivation. Fix $d\in D$ and sum $1/a_t$ over $t$ avoiding $d$
coordinatewise. Expand $1/a_t$ in the functions
$1,c,\binom c2,[c=3],[a_t=U]$. The first two sums are independent of $d$.
Let $m(d)$ count moved coordinates of $d$ and $r(d)$ count pairs of its
coordinates in the same two-element orbit. All three cannot be in that
orbit, by the definition of $D$. The last three sums are respectively

$$
 3(k-3)+r(d),\qquad k-\mu-3+m(d),\qquad \mu-m(d)+r(d).
$$

For two specified matches the three pins are functions of one free label.
Two exclusions of that label coincide exactly when the two endpoints of the
specified path of matches lie in the same moved orbit in $d$. For three
matches the label must be fixed. For a size $U$ triple it must be moved,
and two coordinates in one moved orbit forbid the same choice.
These observations give the three sums.

Over $d$ with $d_i=x$, summing $m(d)$ gives coefficient
$(k-2)(k-3)$ on $m_x$, up to an additive constant, by the pair projections.
Summing $r(d)$ gives coefficient $2(k-3)$. The two pairs containing $i$
each contribute $(k-2)m_x$ and the opposite one contributes $\mu-2m_x$.
Indeed each moved value on that opposite pair determines a unique compatible
partner in its orbit, and permits $x$ precisely outside that orbit.
Taking the three remaining coefficients of the expansion gives (2).

### Repeated pins and local tests

Write $A,B,C$ for the root masses on all equal, exactly two equal, and all
distinct triples respectively. These are $(k-1)(k-2)J,(k-2)(k-3)V$ and
$(k-3)(k-4)W$. Put $e=B-C$ and $b=A-3B+2C$.
Beyond the independent contribution with mass $C$, for each label $\ell$
there is a signed contribution on pins $u=(s_1\ell,s_2\ell,s_3\ell)$.
For any array $f$ it takes the form

$$
 L_u f=b f(u)+e\sum_{i=1}^3\sum_x f(u^{i\gets x}).
$$

This is an identity for linear statistics. Only the original nonnegative
law is used for covariance repair.

Let $g_u=L_u\log a$ minus the same expression on three identical fixed
labels in the ordinary model. Put $v_{ix}(t)=n_{ix}(t)/a_t$ and
$\eta_x=\mathbf e_x-\mathbf1/k$. In the ordinary model at $u=(x,x,x)$,
$L_u v_i$ is $(b+3ke)\mathbf1/k+B_0\eta_x$, where $B_0$ is the difference
of the entry at $x$ and any other entry. Define the local vectors

$$
 d_{u,i}=L_u v_i-(b+3ke)\mathbf1/k-B_0\eta_{u_i}
 + C\beta m_{u_i}\eta_{u_i}
 +\frac{B_0}{k-2}\sum_{j\ne i}(\eta_{\pi_{ji}(u_j)}-\eta_{u_i}).
$$

The last adjustment sums to zero because the $s_i$ and $\pi_{ji}$ are
bijections. Its purpose is to reduce the squared norms before applying
Cauchy–Schwarz. By (2) and the independent gain bound,

$$
 Pd=\sum_\ell d_u,\qquad PG\ge\sum_\ell g_u.
$$

The checker proves for every local type

$$
 7 k^2\|d_u\|^2\le2P g_u,\qquad
 6\cdot49 k^4\|d_u\|^2\le4P^2. \tag{3}
$$

The first inequality summed over labels and
$\|\sum_\ell d_u\|^2\le k\sum_\ell\|d_u\|^2$ give (1) with nonnegative
excess. The second gives the range condition by the triangle inequality.

To verify (3), only the orbits of the three entries of $u$ matter.
Introduce each new orbit at its first occurrence as a fixed point or
a transposition. There are 30 types after dropping the ordinary zero
case, one of which needs six labels. For a free coordinate outside these
orbits the size $a$ is independent of its value. For a marginal entry
outside the orbits, say $x$, it is safe to count it as an extra fixed
point. If replacing the free coordinate in the numerator, the test is
just equality to $x$. Otherwise one original pin remains in the numerator,
so the only possible match with $x$ from outside is at a single free
value $\pi(x)$ or $x$. The denominator is constant there and no exceptional
two-element triple is possible. Thus all outside entries have the same sum.

The code clears the denominator $D_0=k(k-2)JHVWU$ of $d_u$. To lower bound
$2D_0^2 g_u$, combine the signed coefficients of each size and use

$$
 -z-\frac{z^2}{2(1-z)}\le\log(1-z)\le-z-z^2/2,\qquad z=1-a/U .
$$

The coefficients sum to zero. The integer tests in **c_checks** are (3)
after this substitution. The branch on coefficient signs is discussed in §5.

## 3. B⁺ for k ≥ 5

### Conditioning on the central root

Write $q=k-1$. The root labelling on $(f,e,g)$ agrees on both overlaps
with $e$. Consider the list at $a$. For each label, record the colours
in this list forbidden by the two corresponding root entries at $e,f$.
A colour cannot belong to two rows. With just one colour in a row we can
forbid it in both positions. Assign unused colours to empty rows in the
same way. This leaves rows of three kinds, singleton, split (two distinct
colours), and empty. There are equally many split and empty rows, say
$l\le k/2$. On the right side $b$ obtain $r$ of each.

Fix the central root label $y$. Delete one colour at $a$ according to the
$e$ entry of its row. For empty rows complete to a bijection by using the
$f$ colours from split rows, in any order. Do the same on the right.
Thus each side retains $q$ colours, every colour being deleted once as $y$
varies. Identify the two retained sets with one $q$-set so that common
colours correspond, and require different outputs.

Call the leaf label equal to $y$ special. On the left, leaf labels now
impose a partial injection of forbidden values, called pins. Exactly $l$
of the $q$ ordinary labels have no pin. The special label imposes a pin
precisely when the row at $y$ was split. To check the count, a singleton
row deletes its own leaf pin, a split row deletes no leaf pin, and an
empty row deletes one pin of another row. The analogous counts on the
right are $r$ and its own special indicator. Call the two indicators
$I,U$. They sum over the $k$ values of $y$ to $l,r$ respectively.

The following table gives the ordinary extension counts and the unnormalized
conditional masses. Each mass is per ordered pair of leaf labels.

| Leaf labels | Size | Mass |
|---|---|---|
| both special | $F=q(q-1)$ | $A=F^2$ |
| one special | $L=(q-1)^2$ | $B=LM$ |
| ordinary, equal | $M=(q-1)(q-2)$ | $C=M^2$ |
| ordinary, different | $N=M+1$ | $D=(q-2)(q-3)N$ |

The total is $T=A+2qB+qC+q(q-1)D$. For each $y$ we seek uniform mixed
marginals on the retained sets. The entropy excess over the table needs
to be nonnegative **in sum over** $y$. This suffices because $y$ is uniform
and each original colour occurs in $q$ of the retained sets.

### Finite test for q = 4 through 7

For fixed $y$ draw an arrow from each ordinary right pin to the left pin
with the same label when both are present. The components are directed
cycles (including loops) and paths (including isolated vertices).
At the start of each path the left colour is either unused, pinned by
a one-sided ordinary label, or pinned by the special label. At the end
make the analogous right choice. The special choice can occur at most
once per side. These data reconstruct all ordinary labels up to permutation
after adding labels with no pins on either side to reach $q$. This
justifies the enumeration in **classes**, including its left-right symmetry.

For each $(l,r,I,U)$ use the smallest certified conditional entropy excess
$E_{IU}$ over these patterns. With no holes the fully aligned case has
excess zero by symmetry, and all other cases pass directly. Otherwise
let $v$ be the number of rows split on both sides. Check

$$
 (k-l-r+v)E_{00}+(l-v)E_{10}+(r-v)E_{01}+vE_{11}\ge0
$$

at $v=0,\min(l,r)$, omitting terms with zero coefficient. Interpolation
covers all overlaps. The 257, 967, 2345 and 7074 patterns respectively
give summed excess at least 0.081 for nonzero hole counts.

### Uniform bound for q ≥ 8

In the following calculations event masses have denominator $T$ suppressed.
Write $\alpha=A+qB,\ \beta=B+C+(q-1)D,\ j=C+(q-1)D$.
A special and an ordinary label have masses $\alpha$ and $\beta$ respectively.

For one output colour, record its left and right status as absent, ordinary,
or special. Let $x,y'$ be the corresponding pin masses, each $0,\beta$ or
$\alpha$. Let $J,K$ be the mass of the left, respectively right, pin of
this colour occurring together with **any** pin on the other side.
Let $h$ be the mass of both sides pinning this same colour simultaneously.
The possibilities for $J$ are

| Left status | $J$ |
|---|---|
| absent | $0$ |
| ordinary | $s=C+(q-1-r)D+UB$ if the right label also has a pin, otherwise $(q-r)D+UB$ |
| special | $(q-r)B+UA$ |

Swap sides to obtain $K$ and the counterpart $t$ of $s$. The value of $h$
is zero if either status is absent, $A$ for two special, $B$ for special
and ordinary, and $C$ or $D$ for two ordinary. In the $C$ case $J=s,K=t$.
Write $o$ for the number of absent statuses and $p$ for the number of
special statuses at this colour.

**Log gain.** Starting with $\log F$, each pin adds $\log(L/F)$,
two pins together add a further $\log(FN/L^2)$, and equal pins also add
$\log(M/N)$. The third term has positive coefficient since
$FN/L^2=1+1/(q-1)^3$. Relative to the ordinary model, the two-pin mass
can lose at most $(l+r)j$ by a union bound over missing ordinary labels.
Since $\sum(o+p)=l+r$, the gain $G$ is at least the sum over colours of

$$
 g=\big((2\beta-x-y')\log(F/L)
       -(o+p)j\log(FN/L^2)+(C-h)\log(N/M)\big)/T. \tag{4}
$$

**Defect.** Relative to uniform, the left marginal of a row with only
a left pin $i$ changes by $-\eta_i/(q-1)$, and with only a right pin $j'$
by $\eta_{j'}/L$. Equal pins give the first expression. Distinct pins
give $(-(q-2)\eta_i+\eta_{j'})/N$, by counting completions.
Consequently the coefficient on the centred vector of this colour is

$$
 R(x,y',J,K,h)=
 \left(-\frac{x}{q-1}+\frac{J-h}{N(q-1)}
       +\frac{y'-K}{L}+\frac{K-h}{N}\right)/T .
$$

Subtract $R(\beta,\beta,s,t,C)$ to obtain $d_1$ and do the same with
the sides interchanged for $d_2$. The subtracted quantities are constant
over colours. The actual mixed defect is the orthogonal projection of
these arrays onto the centred subspace.

**Covariance.** Use $\lambda=13/(20q)$. For fixed pins, centre each
test vector on its available set. Write $m,n$ for the two available sizes
and $a$ for the number of allowed pairs. The sum of squares of the
additive test function on the whole box is $n\|u\|^2+m\|v\|^2$.
Removing the diagonal costs at most $2(\|u\|^2+\|v\|^2)$.
The remaining sum of the function itself is zero when the available sets
coincide. Otherwise it is a sum of at most one unmatched value per side
and at most one in total in the single-pin case. Thus a lower bound
for variance per unit squared norm in the four size cases is, respectively,

$$
 (q-2)/F,\quad(q-3-1/L)/L,\quad(q-3)/M,\quad(q-3-2/N)/N .
$$

The second is smallest. Deleting a value and recentering costs
$q/(q-1)$ times that value squared. Since no value is pinned with
probability above $\alpha/T$, the averaged lower bound is at least
$(q-3-1/L)(1-q\alpha/((q-1)T))/L\ge\lambda$.

**Local tests.** The checker verifies the covariance comparisons and

$$
 -0.64/q^2\le d_i\le1.06/q^2,\qquad
 g-(d_1^2+d_2^2)/\lambda\ge(o-qp)/(4q^2). \tag{5}
$$

For the status choices above, the $d_i$ are affine in $l,r$. Test both
ends of $[0,(q+1)/2]$ independently since the last left side is concave.
The indicators $I,U$ are binary. The tests allow extra combinations, while
enforcing the presence of a special pin for its status and $J=s,K=t$
when $h=C$ for ordinary pins. Bound $\log(1+1/w)$ between $1/(w+1)$ and
$1/w$ with the correct sign in (4).

By the range bound and centering, $2\|d\|^2\le q(1.70/q^2)^2\le\lambda^2$.
Within a row the positive marginal probabilities at each vertex differ
by at most a factor of two, by the completion counts. Hence the second
form of the repair criterion applies. Sum (5) over colours and central
labels. Each side with $l$ split rows contributes $l$ special statuses
and $kl-l=ql$ absent statuses in total. Thus the right side sums to zero.
This proves the required averaged bound.

## 4. Four colours

### C⁺

The root law is supported on triples using at most two labels. The
triangle argument up to the definition of $D_t$ in §2 allows arbitrary
root labellings. Conjugate to one of the three involutions of four labels
up to cycle type. Relabel the common root alphabet to make the first pin
permutation identity. Enumerate both remaining permutations, leaving
1,727 cases after dropping the ordinary case.

For $cd$, if the lists agree, label each root list to agree with that
common list on its intersection. Then the ordinary exclusion problem
dominates the actual one. Otherwise let $r<4$ be the intersection size.
We may replace any root colours outside the union by distinct unused
union colours for purposes of this piece only. This adds exclusions.
Record the three-bit incidence signature of each union colour on the
three resulting root lists. Within the shared, left-only and right-only
sets enumerate multisets of signatures with each root list of size four.
The two exclusive sets can be interchanged. Label each root row to agree
with the first list where possible and fill remaining labels in order.
Use these same positions for the original root colours. The triangle
argument accepts whatever labelling results.

The checks on these 1,975 edge patterns and the triangle patterns use
the transport certificate of §5. The smallest nonordinary lower bounds
are greater than 0.105 and 0.019 respectively.

### B⁺

Use the connected-support reduction of StarStrips §6 on the seven
vertices. First give each connected component of a colour's support a
distinct name. This preserves all edge conflicts and weights. If two
disjoint supports are joined by an edge, rename the first colour to the
second throughout the first support. Reversing this embeds new colourings
into old ones while preserving weights. No edge intersection size
decreases and at least one increases. The merged support is connected.
Iterate to termination. A singleton support would allow such a move,
since a neighbour misses its colour and has an equally large list.
Thus all supports have at least two vertices, and any disjoint pair
of supports has no edge between them.

Fill the first deficient vertex in increasing support mask order with
repetitions, modulo swapping $c,d$ and simultaneously swapping $f,g$
and $a,b$. For palette sizes 4 through 8 the counts are
1, 226, 22,735, 85,106 and 2,711 respectively. The recursion uses no palette cutoff
other than the 28 total slots. The four-colour palette is ordinary.
For each other case enumerate proper colourings and certify a probability
law with uniform marginals and sum of squared probabilities at most
$1/384$. Its entropy is at least $\log384$ by Jensen, and the ordinary
count is 384. This proves WECC by weighted AM–GM.

## 5. Reproduction and formalization

Run from the repository root, with NumPy available.

~~~sh
python3 -B Outerplanar/Wecc/check_star_strips.py
python3 -B Outerplanar/Wecc/check_plus_cores.py
g++ -O3 -std=c++17 Outerplanar/Wecc/check_bplus_four.cpp -o /tmp/check_bplus_four
/tmp/check_bplus_four
~~~

* The [Python checker](check_plus_cores.py) reuses the [integer transport
  verifier](check_star_strips.py) with up to three output coordinates.
  Matrix scaling proposes a law. After rounding and transfers, Python
  integers check the support, every row sum and every marginal. Directed
  log bounds use the enclosing 16-bit mantissas and the existing decimal
  log routine. Negative individual excesses in §3 are retained.
* For §2, the log coefficients in each local type have degree at most six
  since they are sums of the mass differences $e,b$ times counts affine
  in $k$. The checker first verifies each coefficient has a single weak
  sign on $k\ge6$ using its signed forward differences. This makes the
  lower-bound expression polynomial even at zeros. The products in (3)
  after clearing denominators have degree at most 56. Indeed $D_0$ has
  degree 17, $P$ degree 8, and each scaled local entry degree at most 24
  by the count formulas. The squared norm includes at most one extra
  factor of $k$. The five-colour test is separate.
* For §3 the local defect denominator is $R=2TNL$ of degree 10. Log
  bounds are scaled by $MR^2$. The signs in (4) follow from
  $\beta\le\alpha\le2\beta$ and $D\le C\le B\le A$, also checked.
  Degree 32 suffices by multiplication in (5), including the factor
  $4q^2$ and the reciprocal covariance bound. In both sections the
  initial forward differences of all orders up to the degree are
  nonnegative at the cutoff, so the binomial expansion proves the
  inequalities at every subsequent integer. An extra difference is
  checked to vanish.
* The [four-colour checker](check_bplus_four.cpp) uses floating point
  only to propose masses. Every accepted certificate has denominator
  $2^{42}$, integer marginals exactly $2^{40}$ and an integer second
  moment check using 128-bit accumulation. The only mass transfers used
  for repair change one vertex colour at a time between proper assignments.
* For Lean, the reusable steps are the covariance repair lemma, the
  restricted triangle with its pair projections, and conditioning on a
  root with a different deleted output colour for every label. Keep the
  signed decomposition in §2 separate from entropy inequalities. Only
  the former is linear. The new arguments and certificates have not yet
  been kernel checked.
