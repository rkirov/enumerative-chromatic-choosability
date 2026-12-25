# The threshold for topological minors up to constant factors

24 December 2026. **Proved in Lean** (`wecc_of_not_isTopMinor_log`, `threshold_top` in
[Sharp.lean](Dichotomy/Top/Sharp.lean)). The argument is by Codex. Claude checked it line by
line on 25 December, found no gap, and formalized it the same day; §7 lists where the Lean
proof differs. The previous [quadratic proof](QuadraticTopological.md) is abbreviated QT.

## 1. Statement

Let $t\ge 2$, $q=2t+2$, and suppose a finite simple graph $G$ contains
no subdivision of $K_{2,t}$. Then $G$ is weighted $k$-ECC if
$$
 k\ge 10^{60},\qquad 10^{10} q^2\le k\log k.                      \tag{1}
$$
In particular the uniform eventual thresholds for both ECC and WECC are
$$
                  \Theta(t^2/\log(t+1)).
$$
For the lower bound use [the three-group construction](TopologicalLowerBound.md)
of Claude (proved in Lean), which already gives failures of unweighted ECC. For the upper
bound, for large $t$ take $k\ge 10^{11} t^2/\log t$ in (1).
The constants serve only to make the estimates easy to check. For
ordinary minors the threshold is [linear](LinearThreshold.md), proved in Lean.

**Idea.** Allow the centred log interaction at a site to grow like a
small multiple of $\log k$. The worst-case exponential can then cost a
small power of $k$. This is affordable along walks of length at least
three. The delicate case is an earlier vertex $a$ joined directly both to
the current vertex $u$ and to another surviving pin. Estimate the entire
contribution of $a$ just once, averaging away all intermediate pins.
The excess over the usual $O(1/k)$ cost is charged to longer walks and
a small pair error. A second ingredient is to keep part of the decrease
in the pair weights from QT (15).

## 2. Notation and graph bounds

Use the test edge, order, positive admissible matrices, uniform one-site
marginals and exact recursion from QT §§2–4. Every average below is an
independent uniform average unless a different law is specified.
A superscript $a$ denotes the state **just before** eliminating $a$.
Write $Q_a$ for the vertices still present immediately after that step.
Use $e_{ij}$ for the adjacency indicator. Put
$$
 h=k^{1/100},\quad \alpha=1/(16h^4),\quad r=6/(\alpha k),\quad
 z=264h^2\alpha r=1584h^2/k.
$$
We have $q\le k^{0.51}$ by (1) and $\log k\le 50 k^{0.02}$,
so $16zq\le1$. For $R$ initialized at $e$ and updated by adding
$zR_{ia}R_{aj}$ to surviving entries, the
[walk bounds](Dichotomy/Top/Walks.lean) give
$$
 0\le R_{ij}-e_{ij}\le 8zt,\qquad
 \sum_{j\in Q_u}(R^u_{uj}-e_{uj})\le 16 z q^2,\qquad
 \sum_{j\in Q_u}e_{uj}\le q.                                    \tag{2}
$$
The first bound holds for any two distinct survivors. The last two
apply at a vertex's turn. When only the test pair remains the same
bounds follow directly from the pair bound.

For each current $u$ we also have
$$
 \sum_{a<u}\sum_{j\in Q_u}
 z(R^a_{ua}R^a_{aj}-e_{ua}e_{aj})\le 256 z^2 q^3.                \tag{3}
$$
Here $a<u$ means earlier in the order. Indeed $\sum_{j\in Q_u}
(R^u_{uj}-e_{uj})$ is a polynomial in $z$ with nonnegative coefficients.
Its terms of degree at least two give precisely the left side.
At $y=1/(16q)$ it is at most $16yq^2$ by (2). Multiply by $(z/y)^2$.
See `LongWalks.long_fwd_le` for a proof by induction on the list.

## 3. Induction and estimates in mean

For each site $a$ write the current marginal before normalization as
$\exp F^a$ times the surviving real factors. Use
$$
 b_a=E_{Q_a}(1-E_a)F^a,\quad H_a=(1-E_{Q_a})(1-E_a)F^a,\quad
 s_a=e^{b_a}/E_a e^{b_a},\quad
 K_a=e^{H_a}\prod_{i\sim a,\ i\in Q_a}P_{ai},\quad I_a=E_a[s_a K_a].
$$
Then $F^{\rm next}=E_a F^a+\log E_a e^{b_a}+\log I_a$.
Use $J_B,D_B,K_B,d_B,W_{ij}$ as in QT with the new $\alpha$.
In particular $J_{ij}$ denotes the unscaled pair seminorm, with
the maximum over spectators **inside** the average, and
$J_{ij}\le\alpha W_{ij}$. The notation $K_B$ with a subset subscript
denotes the QT seminorm, distinct from the function $K_a$ above.

The induction claims
$$
 W_{ij}\le r(R_{ij}-e_{ij}),\qquad \|H_a\|_\infty\le\log h.       \tag{4}
$$
The first holds at each stage and the second at the vertex about to
be eliminated. The initial field is additive. Sections 3–4 use both
claims for one step. Section 5 proves the second claim at a new site
using only already completed steps.

At a step satisfying (4), put $J^a_{ai}=J_{\{a,i\}}(F^a)$. Then
$$
 \sum_{i\in Q_a}J^a_{ai}\le B:=96zq^2/k.                         \tag{5}
$$
Three bounds follow by writing $H_a$ as an average of rectangular
differences between a site label and a fresh reference label, and
between the pin configuration and a fresh reference configuration.
Telescope the change of pins one at a time.

* At fixed pins, $E_a |H_a|\le B$. For the change at $i$ hold its
  two labels fixed and average both site labels, anchoring at $i$.
* For a fixed site label, $E_\nu |H_a|\le B$ under **any** law
  $\nu$ on the pins with uniform one-site marginals. Anchor at $a$.
  The label at $i$ and its fresh reference are independent uniform.
  All other pins may be maximized out, even when correlated with $i$.
* For $S\subseteq Q_a$, fixed labels at $a$ and on $S$, and $D=Q_a\setminus S$,
  $$
       E_D |H_a|\le B+2k\sum_{j\in S}J^a_{aj}.                   \tag{6}
  $$
  For changes in $D$ use the preceding argument. On $S$ the pointwise
  bound on a rectangular difference is $2kJ^a_{aj}$ by QT (5).

**Balancing with large pointwise interaction.** The real product is
at most $e^{4q/k}\le2$. Its deviation from one is at most twice the
sum of the individual absolute deviations by telescoping. Since
$|e^{H_a}-1|\le h |H_a|$, the first two estimates above and the
column and row bounds give, respectively,
$$
 E_a|K_a-1|\le\eta,\quad E_\nu|K_a-1|\le\eta,\qquad
 \eta=2hB+6q/k\le 1/64 .
$$
Take $\nu$ to be the actual pin marginal and $M=\max s_a$.
Pointwise $|I_a-1|\le M\eta$. Conditional on the pins, the site label
has density $s_a K_a/I_a$ relative to uniform. Its marginal is uniform,
so at a label maximizing $s_a$,
$$
 1=M E_\nu[K_a/I_a]\ge M(1-\eta)/(1+M\eta).
$$
Thus $M\le 1/(1-2\eta)\le2$ and $|I_a-1|\le 1/32$. The same identity
at each label gives $s_a\ge(1-2\eta)/(1+\eta)\ge1/2$.
This replaces the small-interaction density lemma at intermediate steps.
See `mean_balance` in [MeanBalance.lean](Dichotomy/Top/MeanBalance.lean)
for the implication from the two mean estimates and the balance identity.

## 4. Retaining the decrease in pair weights

Apply QT §§4–5 with $a$ as site. For nonempty $B'\subseteq Q_a$ take
the array $d_{B'\cup\{a\}}(F^a)$ plus $r$ at each real neighbour
singleton, with empty entry zero. Let $a_0,A_i,L_{ij}^a$ be its total,
single and pair masses. In particular
$$
 a_0\le r(16zq^2+q)\le2rq,\quad A_i\le rR^a_{ai},\qquad
 L_{ij}^a=\sum_{B'\supseteq\{a,i,j\}}d_{B'}(F^a).
$$
The factor $e^{\|H_a\|_\infty+4q/k+a_0}$ in the exponential estimate
is at most $2h$. For $\omega=D(I_a-1)$ this gives
$$
 m_i(\omega)\le4h A_i,\qquad
 m_{ij}(\omega)\le4h(L_{ij}^a+A_iA_j).
$$
Indeed the proof of QT (7)–(13) works for every positive $\alpha$,
as the factors $\alpha^{-|B'|}$ multiply under disjoint splits.
For the nonempty mass, sum only the nonconstant powers of the
array with empty entry zero. This costs at most
$2h e^{4q/k}(e^{a_0}-1)\le8h a_0$. Including the empty entry,
$m_0(\omega)\le 1/32+8h a_0\le1/4$. All smallness estimates here
and in §3 follow already from $q\le k^{0.51}$ and $k\ge10^{60}$.

By the log series bound QT (14), the new term satisfies
$$
 \begin{aligned}
 m_{ij}(D(\log I_a))&\le 8h L_{ij}^a +264h^2 A_i A_j,\\
 W_{ij}(\log I_a)&\le cL_{ij}^a +rzR^a_{ia}R^a_{aj},
          \qquad c=8h\alpha=1/(2h^3).                          \tag{7}
 \end{aligned}
$$
Here $W_{ij}(\log I_a)$ uses only pins in $Q_a$. The projection $E_aF^a$
costs at most $W^a_{ij}-L^a_{ij}$. Thus the first half of (4) advances.
More precisely, summing the update back to the initial additive field
gives for any surviving pair
$$
 W_{ij}+(1-c)\sum_{a\ {\rm eliminated}}L^a_{ij}
               \le r(R_{ij}-e_{ij}).                            \tag{8}
$$
The second term is needed even when only the first is being estimated
at the end.

## 5. Estimating the next site

Fix $u$ and put $S=\{u\}\cup Q_u$. Unrolling the recursion for $F$
gives the identity
$$
 H_u=\sum_{a<u}(1-E_u)(1-E_{Q_u})\,E_{Q_a\setminus S}\log I_a.    \tag{9}
$$
The original fields and all scalar terms disappear. These projections
are **uniform** even though the actual law on surviving vertices has
interactions. This is an algebraic identity for the log function.

Let $A$ consist of the earlier sites $a$ adjacent to $u$ and to at
least one vertex of $Q_u$. By (2),
$$
 |A|\le\sum_{a<u}\sum_{j\in Q_u}e_{ua}e_{aj}\le16q^2.            \tag{10}
$$

### Sites outside A

Uniform projection does not increase $J_{uj}$ when both marks survive.
Apply the pointwise rectangular bound $2kJ_{uj}$ and telescope the
pins in (9). By (7) the cost from sites outside $A$ is at most
$$
 2k\alpha\sum_{a<u,\ a\notin A}\sum_{j\in Q_u}
       (cL^a_{uj}+rzR^a_{ua}R^a_{aj})
 \le 12\left(2c\cdot16zq^2+256z^2 q^3\right).                   \tag{11}
$$
For the first term use (8) and $1/(1-c)\le2$. For the second,
$e_{ua}e_{aj}=0$ for each pair being summed, so (3) applies.
We used $2k\alpha r=12$.

### Sites in A

For these sites estimate the change at $u$ only. Put $D=Q_a\setminus S$
and $T_a=\sum_{j\in S}J^a_{aj}$. For fixed site label and fixed pins
in $S$, (6) yields $E_D e^{H_a}\le1+hB+2khT_a$.
Also for any fixed pair of labels at $u$ and all other pins fixed,
$$
 E_a|\Delta_u H_a|\le J^a_{au}.
$$
Indeed $\Delta_u H_a=(1-E_a)\Delta_u F^a$ and the two site labels
in the resulting rectangle are uniform with anchor $u$.

We claim
$$
 |\Delta_u E_D\log I_a|
   \le (48/k)(1+hB)+112hT_a.                                    \tag{12}
$$
To see this, $I_a\ge1/2$ gives a factor two for the logarithm.
In $\Delta_u I_a$ split the difference between the real matrix
$P_{au}$ and the exponential. For the matrix change the other real
factors and $s_a$ are each bounded by two (taking the remaining
real product as one factor). The change in the matrix is independent
of $D$, and $E_a|\Delta_u P_{au}|\le6/k$ by columns. The cost including
the logarithm is at most $(48/k)(1+hB+2khT_a)$. For the exponential
change the full real product is at most two, $s_a\le2$, and the cost
is at most $8hJ^a_{au}$. This proves (12) with slack. In (9) the
projection $1-E_u$ costs at most the oscillation (12), and $1-E_{Q_u}$
costs a further factor two.

It remains to bound the excess in (12). For $j=u$, use the uniform
pair bound (2) at each earlier step. For $j\in Q_u$ use
$$
 R^a_{aj}-e_{aj}\le R^a_{ua}R^a_{aj}-e_{ua}e_{aj}
$$
because $e_{ua}=1$. Thus by (3), (4), (10),
$$
 \sum_{a\in A}T_a
 \le \frac6k(16q^2\cdot8zt+256zq^3)
 \le 2304 z q^3/k.                                               \tag{13}
$$
The extra cost of a large exponential at an earlier site has gained
the missing power of the walk rate.

### Closing the induction

By (9)–(13), using $h B\le 1$,
$$
 \|H_u\|_\infty
 \le 384 c zq^2 + 3072 z^2 q^3
     +3072 q^2/k + 516096 h z q^3/k .
$$
Since $h\ge1$ this is at most
$$
 310000 q^2/k + 10^{10} k^{-0.43}.
$$
Indeed $384 c z=304128/(hk)$ and $q^3\le k^{1.53}$.
By (1) the expression is below $(\log k)/100=\log h$.
This proves (4) without assuming a bound at $u$ during its derivation.

## 6. Cavity and comparison

At the last pair use (4) directly to bound its interaction by
$2k\alpha r\cdot8zt=96zt\le1/128$. The original small-interaction
density lemma now applies at both endpoints. By QT §6 the cavity
error is at most $20\cdot96zt+128q/k\le C/k$ with
$C=4\,000\,000 h^2 q$. At every intermediate site $|\log s_a|\le1$
and $|\log I_a|\le1$ by §3, so QT's compactness argument applies
unchanged to matrices with zeros. Finally
$197 C(1+\log k)\le k$ by $1+\log k\le 101h$ and $q\le k^{0.51}$.
Apply `wecc_of_edgeEstimate_log` in [Conditional.lean](Dichotomy/Conditional.lean).

## 7. The Lean proof

All files are in `Dichotomy/Top/`.

| File | Content |
|---|---|
| `LongWalks.lean` (Codex) | the estimate (3) |
| `MeanBalance.lean` (Codex) | balancing from the two mean estimates |
| `Dom.lean` | the interaction at a site is dominated by functions of two labels |
| `Wide.lean` | §3 (`Law.wide_density`) and (12) (`Wide.abs_condE_log_sub_le`) |
| `WideLog.lean` | §4, the estimate (7) (`Wide.pw_log_le`) |
| `History.lean` | (8) and (9) as the structure `Hist`, and the closing estimate of §5 (`Hist.abs_inter_le`) |
| `LogState.lean` | one more vertex (`Hist.cons`), the induction, the cavity bound of §6 |
| `Sharp.lean` | the numbers and the final theorems |

The differences from the text:

* **One domination lemma for §3.** For the interaction at $a$ there are functions $g_j\ge0$ of two labels with
  $|H_a|\le\sum_{j\in Q_a} g_j(x_a,x_j)$ whose average over either label is at most $J^a_{aj}$. The mean over
  the site label, the mean under any pin law with uniform marginals, the estimate (6), and the maximum
  $k\sum_j J^a_{aj}$ all follow from this. It saves a factor two in (6) and in the maximum.
* **No set $A$.** Every earlier vertex $a$ gets one bound with three terms, a constant times
  $\sum_j e_{ua}e_{aj}$, a constant times the excess in (3), and a small multiple of $\sum_j L^a_{uj}$. The case
  distinction is made only in the proof of that bound. This replaces (10).
* **Parameters.** $h$ is the integer $\lceil k^{1/100}\rceil$ and the scale is $1/\alpha=8h^3$ instead of $16h^4$.
  The rate $z=1584h^2/k$ is the same. The condition (1) becomes $k\ge10^{60}$ and $10^8q^2\le k\log k$.
* The scale $8$ of the quadratic and linear proofs is a parameter now (`arr`, `pw`), and the part of `State`
  without the pair bounds is the separate structure `Law`.

## 8. Reproduction

From the repository root run

```sh
lake build Outerplanar.Wecc.Dichotomy.Top.Sharp
python3 -B Outerplanar/Wecc/check_log_topological.py
```

The NumPy checks use 128 local systems with correlated pin laws,
512 projections with different surviving pins, and 128 full recursions
for the identity (9). For small alphabets the test of (12) uses the
measured bounds on the real product, site density and inverse normalizer.
The same script tests the separate [padding argument](LabellingBarrier.md)
on 72,000 pairs of labellings. These checks exercise the identities and
local inequalities. They do not certify the asymptotic threshold.
