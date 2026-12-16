# Seven rows and six colours

**Lean status.** [Main.lean](Main.lean) proves `GridGen.Seven.ecc_of_counts`. It concludes
`(pathG 6 □ pathG n).ECCAt 6` at all widths n+1 **given** a chart satisfying
`ColumnCounts`. The instance of that structure is still open in Lean. The numerical proof
for all horizons, the averaging step, and the telescope are kernel checked. The rest of
this file describes how to obtain the hypotheses, including two external finite checks.
None of the external programs supplies an axiom to Lean.

Run from the repository root with Python 3.10+, NumPy and a C++17 compiler.

```sh
lake build GridGen.Seven.Main
python3 -B GridGen/Seven/verify.py
g++ -std=c++17 -O3 GridGen/Seven/path.cpp -o /tmp/grid7paths && /tmp/grid7paths
```

The Python checker regenerates [Data.lean](Data.lean) in memory and checks byte equality.
Use `python3 GridGen/Seven/generate.py` to update the file after changing the generator.
A fresh build of [Checks.lean](Checks.lean) can take several minutes.

## From uniform columns to the reference

Take the lexicographically smaller first-occurrence string of a proper column and its
reversal. Index these strings in sorted order. Of the 203 proper equality patterns,
202 use at most six colours, giving 116 orbits. Map the one seven-colour pattern to
0123450. This preserves all equalities at distances two and three, and keeps adjacent
rows unequal. Improper columns never enter a sum and may map to 0. This is the intended
`Chart`. No injection of seven colours into six is needed.

* `initial` and `transfer` are histograms. Relabelling and reversal preserve compatibility
  when applied to both columns. Thus count all 93,750 proper uniform columns once for
  the initial histogram and once per representative for the transfer matrix T.
  [generate.py](generate.py) does precisely that. Each matrix row packs 116 entries in
  12-bit fields, least significant first. Bounds use 24-bit fields. The data file is
  self-contained. A future Lean proof must justify the histograms from the actual states.
* The chart defines the reference by iterating T from the all-ones vector. Write v for
  the vector after n iterations. [Checks.lean](Checks.lean) and [Cone.lean](Cone.lean)
  prove `lo d i * v 0 ≤ 10^7 * v i ≤ hi d i * v 0` for every i, with d = min(n,3).
  Each of the first three boxes maps to the next, and the fourth maps to itself.
  For each bounding linear form take the smaller of its two endpoint products in
  every coordinate, then sum. These checks use `decide +kernel` with integer arithmetic.
  This replaces the five separate transient rays of the earlier research note.
* [Bounds.lean](Bounds.lean) checks affine bounds on the weights in terms of the two
  distance statistics. `rate_sum` applies to each successor fibre before summation.
  `many_changes` and `start_sum` use only unweighted column counts as inputs.
  The scale 24000 clears 49/192 and 545/1000 exactly.

## The remaining column arguments

Let X have five or six colours per row. Take s uniformly from the proper columns of X.
Write B for the next six-lists and Y(s) for the proper columns from Cᵢ = Bᵢ ∖ {sᵢ}.
Set μᵢ = 6 − |Bᵢ ∩ Bᵢ₊₁| and M = ∑ μᵢ. The conditions below also apply to the first
seam, where nothing was deleted from X.

**Endpoint and pair probabilities.** On any side path an endpoint colour has probability
at most 1/4 by fixing every other row. At an interior site the two sides therefore provide
weights in [3/4,1] each. With five or more choices this bounds each atom by 4/13.
For a pair of sites at distance at least two fix the intervening sites. The two remaining
sides are independent, each with at least four choices at the near endpoint, with weights
in [3/4,1]. Their equality probability is at most 49/192. [Pins.lean](Pins.lean) proves the
algebra after rescaling, including different supports. The path decomposition connecting
these weights to `states` remains to formalize. Summing over five distance-two pairs and
four distance-three pairs gives `pairTwo` and `pairThree`.

**First column.** For constant lists relabel to the uniform palette. Otherwise assign
labels bijectively row by row, preserving every shared colour across each adjacent pair.
All 6·5⁶ proper label columns pull back to proper states. Fix one edge with a change and
a label unused on shared colours there. Equal labels fixed to this value across that edge
and unequal labels on every other edge give 5⁵ additional states. This proves `first`.

**Zero or one change.** For M = 0 the row of T is exact whenever all sᵢ lie in the common
palette. Otherwise use the singleton test in `sparse`. For M = 1 use `sparse_of_hits`.
There are five common labels and two private colours represented by the local label 5.
Let j count the private hits at the two endpoints of the change. Then E j ≤ 8/13.
The [external checker](verify.py) verifies, in all four phases,

    sum of lo over Y(s) − (T hi)(orbit s) ≥ 10⁷ (850 − 1200 j).

This inequality is for M = 1. For M = 0 with an absent colour it checks a positive
difference directly. Each sᵢ outside its local palette is encoded by a wildcard.
A wildcard permits every successor label and incurs the maximum denominator. Ignore
equal adjacent active labels except private/private across a change. Starting with
the lower weights on proper t and zero elsewhere, the transform along each axis gives
the line sum minus the selected entry, or the full line sum for the wildcard. Thus
every local input is covered. The temporary sums fit in signed 64 bits since
6⁷·10⁷ < 2⁶³. Reversal reduces the nonconstant case to cuts after rows 1, 2 and 3.

**Two or more changes.** At edge i subtract from μᵢ the number of endpoints using a
colour private to their side of the edge. Call the result δᵢ. Then |δᵢ| ≤ μᵢ and
13 E δᵢ ≥ 5 μᵢ by the atom bound. Use `dense_of_deficits` with the following lower
bounds on |Y(s)|.

| M | Lower bound |
|---|---|
| 2 | 26915 + ∑ wᵢδᵢ with w = (1242,1188,1207,1207,1188,1242) |
| 3 | 26786 + 1230 ∑ δᵢ |
| ≥ 4 | 26624 + 1100 ∑ δᵢ |

When all Cᵢ have size five their adjacent overlaps are 4−δᵢ by properness of s.
[path.cpp](path.cpp) checks all 1,980,544 relaxed interval profiles. For
Iᵢⱼ = |⋂_{i≤a≤j} Cₐ| the lower bound is max(0,Iᵢ,ⱼ₋₁ + Iᵢ₊₁,ⱼ − Iᵢ₊₁,ⱼ₋₁)
by intersection within the middle interval. The upper bound is the smaller of the
two shorter overlaps. Group inclusion-exclusion on equal edges by the first run.
Then the suffix count is ∑_{j≥i} (−1)^(j−i) Iᵢⱼ Pⱼ₊₁ with empty suffix count 1.
The general bound is checked everywhere and the first two rows where ∑|δᵢ| ≤ 2, 3
respectively. All three minimum slacks are zero.

If H > 0 rows retain six colours, randomly restrict each to a uniform five-subset.
The expected count is (5/6)^H |Y(s)|. The sum of the restricted edge deficits is at
least ∑δᵢ − 2H. The restricted count is at least 5·4⁶ greedily. Use (6/5)^H ≥ 1+H/5
to obtain 26624 + 1100 ∑δᵢ + (4096−2200)H for the original count. The extra term covers
both stronger rows in their stated ranges.

**Additional input for M = 2.** For t uniform on Y(s), the expected number of equalities
at distance two must be at least .545 for every s. Condition on the middle colour of each
triple. Let d be the sum of the two local μ values. The supports of the outside sites
have sizes n,m in [4,6] and union of size at most 5+d after removing the middle colour.
Keep r = n+m−5−d common terms in the numerator of their equality probability. Scale
each weight to [3,4], fixing the end side at 4 if the triple touches a path end. In the
denominators use 4 for every weight outside the retained terms. The resulting ratio
is linear-fractional in each retained weight individually, so its minimum occurs at
endpoints. `check_triples` proves the lower bound .159 − .068d + .011 I, with I = 1
at a path end and 0 otherwise. Sum over the five triples using ∑d ≤ 4 and ∑I = 2.

## Formalization priorities

Implement the chart and its frequency lemmas first. Then prove the side factorization
for `Pins.lean`, followed by the interval recurrence and the two sparse cases. In the
last case the common labels can be quotiented by permutation to reduce the full 7⁷
tensor. Compare any compressed checker to the full one before generating Lean data.
The theorem for every height at seven colours is independent of these modules.
