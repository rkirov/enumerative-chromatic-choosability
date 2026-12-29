# Six colours by extension over a triangle

28 December 2026. Research proof by Codex, on paper. Claude read §§1–4 and found no error, and reran the checks of §6 with the same results (29 December). The coverage argument in §6 and several inputs in §5 were not reviewed.
[Six.lean](VertexRemoval/Six.lean) verifies the entropy estimates. The kernel construction and graph arguments below are on paper.

**Result.** For $k\ge6$, adding a vertex adjacent to the three vertices of a triangle preserves weighted $k$-ECC. This gives the missing sporadic graph $D$ from the prism. Together with the earlier core results listed in §5 it yields weighted $k$-ECC, hence $k$-ECC, for all $K_{2,4}$-minor-free graphs at $k\ge6$.

This route uses earlier computer-assisted results and the classification of the 3-connected graphs. Section 6 supplies an integer check for the one- and two-vertex inequalities of the two-hub family. The [seven-colour proof](VertexRemovalSeven.md) avoids all these inputs. We do not prove the general degree-three removal step with one or two nonedges at six.

## 1. A kernel on available colours

Let $k=n+3$, $n\ge3$, and let $F$ be a random subset of a $k$-set $L$. Suppose
$$|F|\ge n,\qquad \Pr(i\in F)\ge n/k\quad(i\in L).$$
**Lemma.** We can choose a random colour $Y\in F$ uniformly distributed on $L$ with
$H(Y\mid F)\ge\log n$. Entropies use natural logarithms.

Scale the row probabilities by $k$, writing $\mu$ for this measure of total mass $k$. For now each row is an available set. We can discard available colours and split rows into subrows, preserving the lower bound $n$ on both row sizes and column masses. Minimize the sum of column masses over these choices. A minimum exists by compactness of the finite system of nonnegative splitting masses indexed by pairs $F'\subseteq F$ with $|F'|\ge n$. Equivalently, process each colour once, deleting it from rows of size above $n$ until its column reaches $n$ or no such rows containing it remain. Other deletions cannot increase any row size or change this column.

In the resulting rows write
$$
\mu\{F:i\in F\}=n+x_i,\qquad X=\sum_i x_i=\int (|F|-n)\,d\mu.
$$
Call columns with $x_i>0$ donors, and the rest recipients. A row of size $m>n$ contains only recipients, since otherwise some positive mass of that row could lose a donor. If $X=0$, uniform choice in each row already works. Otherwise there is a donor and at least $n+1$ recipients, so **there are at most two donors and $m\le n+2$**.

Start with uniform choice in each row. In the scaled measure the target output mass is one per column. Donor $j$ has excess $x_j/n$ because it occurs only in rows of size $n$. Recipient $i$ has shortfall
$$
d_i=\int_{F\ni i}\left(\frac1n-\frac1{|F|}\right)\,d\mu,
\qquad 0\le d_i\le\frac{X}{n(n+1)},\quad \sum_i d_i=X/n.
$$
Here and below sums of $d_i$ are over recipients. The upper bound follows by writing the integrand on a large row as $(m-n)/(nm)$.

For each donor $j$ and recipient $i$, their common rows have mass
$$
M_{ji}\ge(n+x_j)+n-k=n-3+x_j\ge x_j>0.
$$
This is the point where six colours enter. On **every** such row transfer from $j$ to $i$ the conditional probability
$$
\Delta_{ji}=\frac{x_j d_i}{X M_{ji}}\le\frac1{n(n+1)}.
$$
Do this simultaneously. The integrated transfer is $x_jd_i/X$, giving exactly the prescribed marginals. On an $n$-row each donor pays at most $(n-1)/(n(n+1))$, and each recipient receives at most $2/(n(n+1))$. All entries stay positive. Larger rows remain uniform. The total transferred mass is $X/n$.

## 2. Entropy of the kernel

For an entry of probability $v/n$ on an $n$-row, its relative weight $v$ satisfies
$$\frac2{n+1}\le v\le 1+\frac2{n+1}.$$
Write $\phi(v)=v\log v-(v-1)$. The entropy loss on this row is $\sum_i\phi(v_i)/n$.

Use [the existing logarithm inequality](VertexRemoval/Scalar.lean) `log_le_moebius` at parameter $1/2$. For $0<v\le4$,
$$
\log v\le \frac{3(v-1)}{2+v},\qquad
\phi(v)\le \frac{2(v-1)^2}{2+v}.
$$
For $v\ge1$ the last bound is at most $4(v-1)/(3n+5)$, and for $v\le1$ at most $(n-1)(1-v)/(n+2)$. The positive and negative changes both total $X/n$ after integration. Thus the integrated loss on small rows is at most
$$
\left(\frac4{3n+5}+\frac{n-1}{n+2}\right)\frac Xn.
$$
On large rows the same logarithm inequality at $v=n/m$ gives
$$
\log(m/n)\ge\frac{3(m-n)}{2m+n}
\ge\frac{3n}{3n+4}\frac{m-n}{n}.
$$
So their integrated gain is at least $\frac{3n}{3n+4}\frac Xn$. This covers the loss since
$$
\frac{3n}{3n+4}-\frac4{3n+5}-\frac{n-1}{n+2}
=\frac{3(n^2-n-4)}{(3n+4)(3n+5)(n+2)}>0.
$$
At $n=3$ the two rates are $9/13$ and $24/35$, with difference $3/455$. Divide by $k$ and mix the subrows back into their original rows. Concavity of entropy preserves the lower bound and the marginals are unchanged. This proves the lemma.

## 3. From a kernel to weighted ECC

For clarity, here is the finite entropy formulation. For a graph $H$ with $P(H,k)>0$, weighted $k$-ECC is equivalent to having, for each list assignment, a probability law on proper list colourings with all vertex marginals uniform and entropy at least $\log P(H,k)$.

Indeed, the log-sum inequality applied to such a law gives the weighted bound directly. Conversely take the vertex-colour incidence vectors $a_f$ of proper colourings and the vector $b$ of desired marginals. The set of pairs
$$
\left(\sum_f p_f a_f,h\right),\quad p\text{ a probability vector},\quad h\le H(p)
$$
is closed and convex by compactness and concavity. If $(b,\log P(H,k))$ were outside, strictly separate it by a linear functional $(\theta,t)$ with $t\ge0$ by downward closure. There is at least one proper list colouring by the unit-weight bound. If $t=0$, take a sufficiently small positive $t$ instead, using the finite upper bound on entropy. Divide through by $t$. The supremum over the set is now $\log\sum_f\exp(\theta'\cdot a_f)$, attained by the normalized exponential weights, where $\theta'=\theta/t$. Strict separation contradicts weighted ECC with weights $\exp\theta'$.

Now suppose $H$ is weighted $k$-ECC. Add $z$ with exactly three neighbours. If $P(H,k)=0$ the result is trivial. Otherwise sample the law just obtained on $H$, and let $F$ be the available set at $z$. Each colour is blocked with probability at most $3/k$ by the union bound. Apply §§1–2 to choose $z$ given $F$. All marginals are uniform and the chain rule gives entropy at least $\log P(H,k)+\log(k-3)$. When the neighbours form a triangle, $P(G,k)=(k-3)P(H,k)$, proving the result. In particular, add an apex to either triangle of the triangular prism to obtain $D$.

The kernel threshold is sharp. For $k=4,5$ take three shared colours and $k-3$ private colours at each triangle vertex, with private palettes mutually disjoint and disjoint from $L_z$. Take the shared colours also at $z$. With probability $3/k$ use a uniform permutation of the three shared colours, otherwise use uniform private colours. The triangle marginals are uniform, but on the first event $z$ must use one of its other $k-3$ colours, which have total target mass only $(k-3)/k$. This obstruction concerns arbitrary input laws. It leaves open the graph assertion at those sizes.

## 4. Reduction to 3-connected graphs

Here is a way to avoid both a subdivision enumeration and a classification of subdividable edge sets. Call a degree-two vertex good if its neighbours are adjacent or at least one has degree at most three.

**Lemma.** A 2-connected $K_{2,4}$-minor-free graph on at least three vertices with no good degree-two vertex is 3-connected.

First consider any 2-connected graph $J$ in which every degree-two vertex has nonadjacent neighbours of degree at least **three**. If a connected set $S$ has exactly two outside neighbours $p,q$, it is a singleton or has a double link between $p,q$. A double link consists of disjoint connected poles containing $p,q$ respectively and two further disjoint connected sets each touching both poles. All vertices used other than $p,q$ lie in $S$.

Here are details of the slight weakening of [VertexRemoval §6, Step 2](VertexRemoval.md). Work inside $S\cup\{p,q\}$ ignoring a possible edge $pq$. Two internally disjoint $p,q$ paths suffice. Otherwise by Menger some $c\in S$ separates the terminals there. Each component of $S-c$ touches $c$ and exactly one terminal, using 2-connectivity of $J$. Two components on the same side already give a double link, extending the pole of $c$ to the other terminal along the opposite side. Likewise a double link in a component works by extending its $c$ pole. By induction on $|S|$ there is at most one component per side and each is a singleton. If one occurs, say on the $p$ side, its degree is two, so $c$ has degree at least three and misses $p$. On each side $c$ sees only the singleton if present, or at most the terminal otherwise. This gives degree at most two, a contradiction. Thus $S=\{c\}$.

In a graph excluding $K_{2,4}$, two different components of a two-vertex deletion cannot both have double links between the deleted vertices. Unite the two poles at each common terminal to get the minor. Consequently under the preceding degree condition any two-vertex cut has at most one nonsingleton component.

Apply this to the graph $G$ in the lemma. Suppose $z$ has degree two, with nonadjacent neighbours $a,b$ of degree at least four. Set $H=G-z$. It is connected. Any cut vertex $c$ of $H$ would have to separate $a,b$, since adding $z$ restores connectivity after deleting $c$. Both components containing $a,b$ have size at least two by their degrees. This contradicts the preceding conclusion for $G-\{z,c\}$.

So $H$ is 2-connected. It still satisfies the weaker degree condition because $a,b$ now have degree at least three and all degree-two vertices were already degree two in $G$. Three internally disjoint $a,b$ paths in $H$ would give the forbidden minor together with $azb$. Since $a,b$ are nonadjacent, Menger gives a two-vertex cut in $H$ separating them. Each has degree at least three, so again both sides are nonsingletons, a contradiction.

Thus $G$ has minimum degree at least three. Any two-vertex cut would have at least two nonsingleton components, which is impossible. This proves the lemma.

**Induction.** Work at $k=6$. Use [block gluing](Hanging.lean) for cut vertices and disjoint components, with the isolated vertex and edge as bases. At a good degree-two vertex apply [the Lean removal theorem](VertexRemoval/Isolated.lean). Its inputs are smaller minors, namely the deletion and, when needed, the identification of the two neighbours obtained by contracting both incident edges. The lemma leaves only 3-connected graphs.

## 5. Six-colour dependency ledger

Use Ellingham, Marshall, Ozeki and Tsuchiya, [Theorem 2.12 and Figure 3](https://arxiv.org/pdf/1409.4632#page=10). Their infinite family consists of wheels and the path with two end fans $G^{(+)}_{N,r,s}$, $r,s\ge2$, $r+s\in\{N-1,N-2\}$. The superscript $+$ adds the edge joining the two ends. The nine exceptions are in the last five rows below.

References beginning with `REFEREE_` are local files in `ai_research_notes/k24free/` and are not tracked by Git. They identify the proofs, corrections and computational checks used as inputs. A fresh checkout alone does not reproduce this whole ledger.

| 3-connected graph | Six-colour input |
|---|---|
| Wheels and $G^+$ with $r+s=N-1$ | `REFEREE_CASE3.md`, Corollary A |
| $G$ without plus, $r+s=N-1$, and $G^+$ with $r+s=N-2$, $\min(r,s)=2$ | `REFEREE_R18C.md`, Corollaries C and C_III |
| Prism $G_{6,2,2}$ | `REFEREE_R21B.md` and `REFEREE_R22A.md`, Theorem P |
| Remaining $G^{(+)}$ with $r+s=N-2$ | `REFEREE_R23A.md`, `REFEREE_R25B.md`, `REFEREE_R26A.md`, `REFEREE_R26A9.md` with the finite $(U_6),(T_6)$ tests replaced by §6 |
| $K_5,K_{3,3}$ | [Clique bound](../CliqueLemma.lean) and [K₃,₃](K33.lean) as in the existing [Lean induction](VertexRemoval/K24/Theorem.lean) |
| $A,A^+$ | [StarStrips](StarStrips.md), no replacements |
| $B,C$ | `REFEREE_R21A.md`, item 5, rigorous six-colour certificates |
| $B^+,C^+$ | [PlusCores](PlusCores.md) |
| $D$ | Prism plus §§1–3 above |

Together these inputs and §4 give the stated research conclusion. For larger $k$ see [VertexRemoval](VertexRemoval.md).

**Verification boundary.** The new triangle step and the structural reduction require no numerical screens. The older $(T_6)$ calculation used a floating-point screen followed by exact verification of selected cases. Section 6 replaces this step for the required constant. StarStrips and PlusCores have tracked checkers and still await independent review. The Lean theorem starts at seven colours.

## 6. Integer certificates for the two-hub input

This section gives the finite inequalities $(U_6)$ and $(T_6)$ of `NOTE_R26A_PHL.md`, §§3–5, at constant $.025$. Both need only the earlier cost bound $c_6^{(2)}<.008$. We use the same splitting lemma, ranges of the root laws and reduction to maximal sharing. The [checker](check_six_runs.cpp) is standalone.

### Statements

Use labels $a,b,c$ from six labels with $a\ne b$, $b\ne c$. The 30 triples with $a=c$ share probability $\pi$ equally, the other 120 share $1-\pi$ equally. Identify a hub colour with its label $b$. The outside restrictions are partial injections $\alpha,\gamma$ from the labels into the first and last lists, respectively. If a value is a hub colour then its label is the input label, by consistency with the hub. Absence denotes no restriction. Each list has size six.

* One vertex with list $N$. Choose $x\in N$ avoiding $\alpha(a), b, \gamma(c)$. The ordinary counts $N^0$ are 4 for $a=c$ and 3 otherwise. Use $\pi\in[4/17,64/217]$.
* Two vertices with lists $N_1,N_2$. Choose distinct $x\in N_1,y\in N_2$ with $x$ avoiding $\alpha(a),b$ and $y$ avoiding $b,\gamma(c)$. The ordinary counts are 12 and 13. Use $\pi\in[19/136,4/17]$.

At each end count the absent values of the corresponding outside map plus the number of hub colours missing from that end's list. Let $h$ be the maximum of the two counts on one vertex and their sum on two vertices.

We certify conditional laws on these choices with uniform unconditional marginal on each list and
$$
H(\text{choice}\mid a,b,c)\ge \mathbb E\log N^0+.025h.
$$
This suffices for the weighted log-count bound by the log-sum inequality. Mixing the joint laws for two endpoints preserves uniform marginals and gives the intermediate cases by concavity of conditional entropy. We check slightly wider endpoints $.2352,.2950$ and $.1397,.2353$, respectively. When $h=0$ the ordinary uniform conditional law works by symmetry. For one vertex the code adds a dummy independent six-way choice to the allowed sets and multiplies both ordinary counts by six. Discarding the extra coordinate costs at most $\log 6$ of conditional entropy.

### Coverage

For two vertices, as long as both lists have a private non-hub colour, identify one such pair, updating the maps. This only removes allowed pairs, leaves the holes unchanged, and laws pull back by separate bijections of the two lists. Swapping sides if necessary, every private colour on the left is now a hub colour. Swapping also interchanges $a,c$ and preserves the row law.

In `generate`, let $p$ be the number of private colours per side. There are $h_0$ common hub colours (variable `h`), $p$ left-only and $r$ right-only hub colours. The remaining hub colours are outside. The loops cover $0\le p\le6$, $0\le h_0\le6-p$, $0\le r\le\min(p,6-p-h_0)$. The common non-hub colours number $6-p-h_0$ and right-only non-hub colours number $p-r$. One vertex uses the identical lists with $p=0$.

Permute labels simultaneously, including their hub colours. Within each of the four hub classes sort the first map by absent, self, non-hub. Name its non-hub images consecutively in order of first use. This enumerates every first map up to symmetry. For the second map choose absent, self when allowed, any unused common non-hub already named, the next unnamed common non-hub, or the next private non-hub. The last two choices use the independent permutations of the still unnamed colours of those classes. Within a group of first-map absences or self images in the same hub class we can also sort the second map. Place absences first, then self, then common images already named on entering the group in index order, then new common images and finally private images. New common images receive increasing indices. This realizes the nondecreasing codes in the checker without excluding any type. Where the first map has a non-hub image there is no second-map sorting. Representatives can repeat. The counts differ from the earlier orbit counts because the symmetries used are different.

### Verification

Run from the repository root with a C++17 compiler. OpenMP is optional.

```sh
g++ -O3 -std=c++17 -fopenmp Outerplanar/Wecc/check_six_runs.cpp -o /tmp/check_six_runs
OMP_NUM_THREADS=4 /tmp/check_six_runs
```

For $\pi=P/10000$, assign each row integer mass $1024\cdot4P$ for $a=c$ and $1024(10000-P)$ otherwise. Total mass is $T=1024\cdot1200000$. Floating-point iterative scaling proposes a table. The program rounds and moves integer mass within rows holding the other coordinate fixed. Success of the heuristic is immaterial to soundness. The verifier uses only allowed cells, checks nonnegativity and every row sum, and checks every marginal total equals $T/6$.

For a cell of mass $v$ in a row of mass $m$, lower bound $-p\log p$ at $p=v/m$ by the chord through its two adjacent grid points on $i/2048$. The ordinates are rounded down in millionths, using the continuous value zero at the endpoints. The chord bound holds by concavity. Multiplication by $m$ clears the interpolation denominator. Subtract the ordinary log counts rounded up in millionths, and require the result to be at least $25000Th$.

For the log enclosures first extract powers of two. On $1\le y\le2$ set $z=(y-1)/(y+1)$ and use $2\sum_{j=1,3,\ldots,23}z^j/j$. The positive remainder is at most $2(1/3)^{25}/(25(1-1/9))<10^{-9}$. The code encloses $z$, each successive power and each term by rounding outward in billionths. Products of scaled powers fit signed 64-bit integers. For the grid numerator $i\log(2048/i)\le2048/e<754$, so the actual product is below $754\cdot10^{15}$. All total masses fit signed 32-bit integers and the sums of scaled entropy terms use signed 64-bit integers.

The 28 December run checked both endpoints in every nonconstant case with zero failures. Counts include the constant case. The last column gives lower bounds rounded down to millionths over the cases with $h>0$.

| Piece | Generated cases | Minimum certified gain per hole |
|---|---:|---:|
| One vertex | 103,396 | .030536 |
| Two vertices | 1,449,047 | .031528 |

## 7. Formalization notes

* [Six.lean](VertexRemoval/Six.lean) proves `receiver`, `donor`, `rates`, and `gain` over real $n,m$. For the finite kernel work with masses scaled by $k$, and with probabilities multiplied by $n$ on the small rows. The transfer denominator $M_{ji}$ is needed only for pairs with positive $x_j$.
* One can avoid compactness of the trimming problem by processing the colours in a fixed order. For each colour thin the eligible rows by the same fraction, using the lesser of the current column excess and eligible mass as the total deletion. Mixing subrows is unnecessary if one applies the log-sum inequality before merging them.
* The [existing strip proof](VertexRemoval/K24/Strip.lean) assumes `Stuck`. Its degree argument can use the weaker condition in §4 by counting at most one neighbour of the separator per side. The [two-link machinery](VertexRemoval/K24/Sets.lean) and Menger are already available.
* For a shorter formal route the highest-value open step is the six-colour degree-three case with one nonedge. This would cover the long two-hub graphs directly by removing the third vertex along the spine, as in §7 of the earlier `87c98ec` version of VertexRemoval. The two-nonedge case would remove the remaining need for the classification.
