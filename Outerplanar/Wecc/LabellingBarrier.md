# A limit of simultaneous labelling for ordinary minors

24 December 2026. **Paper proof, not in Lean.** Reduction by Codex, checked by Claude on
25 December. It rests on the external theorem quoted in §1, whose proof is only sketched in
its source for this case and was not checked. This concerns the proof strategy
in [ConnectedBoundary.md §5](ConnectedBoundary.md), not a lower bound on ECC.

**Claim.** For all sufficiently large $t$ and every $k\ge t$, there is
a graph with no $K_{2,t}$ minor and a $k$-list assignment such that
every simultaneous labelling has
$$
      \sum_{uv\in E}d_{uv} \ge \Omega(\log\log t)\sum_{uv\in E}\delta_{uv}.
$$
Here $d$ is Hamming distance between label-to-colour arrays and
$\delta_{uv}=|L_u\setminus L_v|=1$ on every edge in the example.
Thus a constant bound in place of the harmonic factor in
[Label.lean](Dichotomy/Label.lean) is impossible, even allowing the
labelling to depend on the entire graph.

## 1. The external result and its application

Use Li, Liang, Yu and Zhou, [*Tight Cell-Probe Lower Bounds for Dynamic
Succinct Dictionaries*, Theorem 1.5 and §9.2](https://www.cs.princeton.edu/~hy2/files/dynamic_succinct_dictionary_lower_bound.pdf#page=32).
For $m$ slots, a universe of $3m$ elements, and sets of size at most
$m-1$, their stateless allocation lower bound ($\varepsilon=1/m$)
says that every random family of injections from each set to the slots
has some single insertion or deletion with $\Omega(\log m)$ expected
moves of surviving elements. The same randomness is used for both sets.

Consider the Johnson graph $J(4m,m)$ on the $m$-subsets of $[4m]$,
joining sets differing by one exchange. Give every vertex its own set
as list. Fix any labelling and write $b$ for its average edge Hamming
distance. To allocate a set $S\subseteq[3m]$ of size at most $m-1$,
pad it to size $m$ using the first $m-|S|$ of $m$ dummy colours.
Apply a single shared uniform permutation of $[4m]$ and use the
labelling at the resulting vertex. Place each real element in the
slot of its permuted colour. Every single update becomes a uniform
oriented edge by transitivity. Every moved survivor gives a distinct
changed slot, so the expected number of moves is at most $b$ for
every update. The cited theorem forces $b=\Omega(\log m)$.

In particular on unrestricted graphs the harmonic upper bound is
sharp in order (take $m=k$). A worst-case lower bound for a single
edge of a deterministic labelling would not suffice for this conclusion.

## 2. Padding the alphabet without weakening the bound

For any $k\ge m$, add $k-m$ new common colours to all lists.
Reserve slots $m+1,\ldots,k$ in bijection with these common colours.
Given a labelling, draw an arrow from each slot to its assigned colour,
identifying each added colour with its reserved slot. Follow the arrows
from each of the first $m$ slots until an original colour is reached.

Every reserved slot has indegree one. The paths from the first $m$
slots therefore terminate, are disjoint, and give a bijection to the
original list. Cycles of reserved slots are immaterial. If an output
changes between two vertices, at least one arrow on its path in the
first vertex must change. Distinct changed outputs witness distinct
changed arrows. Thus the projection is Hamming nonexpansive on each
edge and the lower bound persists at size $k$.

Take $m=\lfloor(\log_2 t)/4\rfloor$. The graph has at most
$2^{4m}\le t$ vertices, too few for the excluded minor, and
$\log m=\Theta(\log\log t)$. This proves the claim.

## 3. What remains viable

*Added 25 December 2026:* a linear threshold is proved in [LinearThreshold.md](LinearThreshold.md), without
a simultaneous labelling.

The example has degree $3m^2=O((\log t)^2)$. A cavity estimate
using the same worst-case $O(t/k)$ error everywhere discards this
information. A comparison charging the actual interaction at each
edge, or estimating cycles directly, could still give a linear
threshold. The example also leaves open a weaker improvement of the
labelling factor for minor-free graphs at $k$ proportional to $t$.
