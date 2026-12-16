# A two-endpoint proof for K₂,ₙ and a one-step extension of counterexamples

## Checked results

[Monotonicity.lean](Monotonicity.lean) proves the following statements in Lean.

* At every list size, ECC for K₂,ₙ₊₁ implies ECC for K₂,ₙ.
* Starting at k ≥ 2, increasing the list size and decreasing the width preserve ECC.
* For k ≥ 6 put m = k − 1 and C = 4 log(2)m². ECC holds for n ≤ C−7 and
  fails for n ≥ C+7. The **first failing integer** is strictly between C−7
  and C+8, with the extra unit due to rounding. It also lies in (2m², 4m²].

Consequently the leading constant in τ(K₂,ₙ) is 1/√(4 log 2). This asymptotic
statement follows by inverting the inequalities. Lean checks the finite
inequalities and monotonicity directly.

The argument uses the class estimates already
proved in [Classes.lean](Classes.lean). The push into the hub union, the one-private
case and the four-type witness come from [Kaul et al., Lemmas 5, 6 and 11](https://arxiv.org/pdf/2207.04831).
Their Conjecture 8 asks for the first implication above. No priority claim is intended.

## Sharper target on paper

The following two-integer window is still a paper argument. Sections 1–2
explain the method, with the implementation differences in §5.

For k ≥ 6, put m = k − 1, ρ = 1 − 1/m, q = 1 − 1/m², δ = −log q and
N = 4 log(2)/δ. Then n ≤ N implies ECC at k, and n ≥ N + 2 implies failure.
At most two integers are left to test. This gives τ(K₂,ₙ) ∼ √(n/(4 log 2))
  since N = 4 log(2)(k−1)² − 2 log 2 + O(k⁻²) increases with k.

The main simplification is to hold the common-colour omission parameter fixed
and interpolate in ρⁿ. This removes the four regimes in [Analytic.lean](Analytic.lean)
from the proposed proof. No monotonicity assumption enters the interpolation.

## 1. Fibres and the two endpoints

Assume k ≥ 6 until the last paragraph. Push the right lists into the union of
the hub lists A and B, which can only decrease the count. Write I = A ∩ B,
P = A ∖ B, Q = B ∖ A, r = |I|, s = k − r. If s = 0 all lists coincide.
If s = 1 use [Main.lemma6](Main.lean). Henceforth s ≥ 2.

Divide each fibre count by mⁿ. Write D for the sum over equal common pairs,
O for distinct common pairs, M for both mixed rectangles I × Q and P × I,
and H for P × Q. The target is k + kmz where z = ρⁿ.
Write J for the total number of missed common colours, summed over right lists.
For r ≥ 1 put ℓ = log(1+1/m), λ = δ/ℓ, a = 1+3λ/4, w = ℓJ/r.
By `lowerG_le_sum` the normalized sum is at least

$$
 F(z,w) = r e^w + s^2 z^{\delta/(4(\ell+\delta))} e^{-arw/s}
 +r(r-1)z e^{(2+\lambda)w}
 +2rs z^{(\ell/2+\delta)/(\ell+\delta)} e^{(1-r/(2s))w}.
$$

For **every** w ≥ 0 this is concave in z > 0, since both fractional powers
have exponents in (0,1). The target is affine. It suffices to prove the comparison
at z = 1 and z = ρ^(2m²) for every w ≥ 0. The endpoint values of w need not
come from lists. This is important at z = 1.

* At z = 1, F(1,0) = k². Using exp(t) ≥ 1+t on all four terms gives slope
  r[m + λ(r−1−3s/4)] ≥ 0, since λ ≤ 1/(m−1) by `ell_ge` and `del_le`.
* At the other endpoint discard O and M. For any n, with u = rw/s,
  D + H ≥ r + su + s² exp(−nδ/4−au) by the first two class estimates.
  Applying `linear_add_exp_ge` gives

$$
 D+H-k \ \ge\ \frac{s}{a}
 \left(\log s-\frac{n\delta}{4}+\log a-(a-1)\right). \tag{1}
$$

  This bound also applies to the first two terms of F for arbitrary w ≥ 0.
  Here a−1 ≤ 3/16 and log a ≥ a−1−(a−1)²/2. At n = 2m² the bracket is at least
  2/3 − 25/48 − 9/512 > 1/8, using δ ≤ 1/(m²−1). Also s/a ≥ 1 and
  kmρ^(2m²) ≤ m(m+1) exp(−2m) < 1/8 for m ≥ 5 (decreasing from m = 5).

Thus ECC holds through 2m² for r ≥ 1. For r = 0, `termPQ` gives H ≥ k² q^(n/4).
The same concavity argument, now through **4m²**, works since at the far endpoint
q^(m²) ≥ exp(−25/24) > 1/4 and k²/4 > k + kmρ^(4m²).

## 2. A failure with overlapping hubs propagates by appending A or B

Suppose a pushed assignment fails, r ≥ 1 and n ≥ 2m². Each occurrence of a
missed common colour multiplies its diagonal fibre by 1+1/m. Each off-diagonal
fibre is at least z. Hence

$$
 D\ge r+J/m,\qquad O+M+H\ge(k^2-r)z,\qquad J<ms(1-z)\le ms.
$$

The right lists miss exactly ns−J private colours in total. On a mixed pair, a
miss of its private colour increases the local factor from at least ρ to at least
1. Relative to ρ this is a factor ≥ 1+1/(m−1). Expand products to first order.
Each such miss contributes for all r choices of common partner. Consequently

$$
 M\ge z\left(2rs+\frac{r(ns-J)}{m-1}\right),\qquad
 O+M/2\ge [r(r-1)+rs+sm]z=kmz. \tag{2}
$$

Indeed r(n−m) ≥ 2m(m−1). This estimate is conditional on failure.

Append the right list A if P × I has the larger mixed sum, otherwise B.
All distinct common pairs and the selected mixed rectangle get a factor ρ.
All other normalized fibres are unchanged. Thus the sum drops by at least
(1−ρ)kmz, exactly the drop in the target. Strict failure persists. The same
construction can be iterated, as the hub intersection is unchanged.

For disjoint hubs a failure requires n > 4m² by §1. Section 4 supplies a
replacement witness at n+1, since N ≤ 4 log(2)m² and N+2 ≤ 4m².
This proves the contrapositive of the first implication.

## 3. Sharpening the positive endpoint to N

Suppose 2m² < n ≤ N and a pushed assignment fails. By §1 we have r ≥ 1.
Equation (2) gives O+M ≥ kmz, so it suffices to show D+H ≥ k.
For s ≥ 3, (1) works since log(3/2) > 9/512.

For s = 2 take the geometric mean over the four private pairs. A right list
missing j common colours has 2+j private colours. Set v = 1/m. The individual
normalized factors are 1−v, 1, 1+v according as both, one, neither occur.
The local geometric mean divided by q^(1/4) is bounded as follows.

| j | Smallest ratio | Lower bound |
|---|---|---|
| 0 | 1 (one private from each side) | 1 |
| 1 | ((1−v)/(1+v))^(1/4) | 1−v/2 |
| 2 | (1−v)/q^(1/4) | 1−v |

For j = 1 the difference (1−v) − (1+v)(1−v/2)⁴ equals
v²(8−16v+7v²−v³)/16 ≥ 0. Multiply the bounds and apply
∏(1−xᵢ) ≥ 1−∑xᵢ for xᵢ ∈ [0,1]. Since 4q^(n/4) ≥ 2 and the product
is nonnegative, AM–GM gives H ≥ 2(1−Jv/2). Together with D ≥ r+Jv
this proves the claim.

## 4. Negative endpoint, with rounding

Use [the periodic witness](../K2n/Witness.lean) with r = k−2. It has D = r,
O = r(r−1)z and M ≤ 4rρ^⌊n/2⌋. For n = 4b+j, the values of H/qᵇ for
j = 0,1,2,3 are 4, 4, 2+2q, 2+2q by multiplying the four pair factors.
The largest ratio H/(4q^(n/4)) is (1+q)/(2q^(3/4)). Thus for n ≥ N+2,

$$
 H \le (1+q)q^{-1/4}\le 2-\frac{1}{3m^2}.
$$

For the last inequality use (1−x/3)⁴ ≤ 1−x at x = 1/m² ≤ 1/25.
Also ⌊n/2⌋ ≥ (11m²−7)/8 by log 2 ≥ 11/16 and δ ≤ 1/(m²−1).
Multiplying by −log ρ ≥ 1/m + 1/(2m²) gives at least (11m+3)/8.
Therefore M < 1/(3m²), since

$$
 12(m-1)m^2\exp(-(11m+3)/8)<1.
$$

The left side decreases for m ≥ 5 and starts at 1200 exp(−29/4) < 1
(use exp(1) > 27/10 and exp(1/4) ≥ 5/4). Hence D+M+H < k and O ≤ kmz.

## 5. How the checked window works

1. In [Endpoints.lean](Endpoints.lean), `interpolate` proves concavity with w
   free. The two endpoints cover n ≤ 2m², extended to 4m² for disjoint hubs.
   The proof uses `lowerG_le_sum` and `termPQ` from [Classes.lean](Classes.lean).
2. In [Step.lean](Step.lean), `mixed_large` shows that when n ≥ 2m² and the
   normalized lower bound is strictly below the target, the mixed term alone
   is at least 2kmz. Indeed the diagonal term forces rw ≤ s+1/8, leaving a
   gain of at least exp(k−3) ≥ k over z in the mixed exponential.
   Thus `rectangle` can discount just the larger mixed rectangle in §2.
   To reach C−7, `near_target` applies (1) with
   log a ≥ a−1−(a−1)². The loss (a−1)² is at most 1/(m²−1)
   and nδ/4 ≤ log 2−1/(m²−1). Hence D+H ≥ k and the mixed
   term covers the entire remaining target.
3. In [Periodic.lean](Periodic.lean), take b = ⌊n/4⌋. If n ≥ C+7 then
   b ≥ m² log 2 + 1. At width 4b the normalized count is at most

   $$m-1+((m-1)^2+4(m-1))e^{-2b/m}+4e^{-b/m^2}.$$

   The second term is strictly less than 2/(1+m²) and the last is at
   most 2m²/(1+m²) by `batch_decay`. The total is below k. Appending
   copies of A cannot increase the normalized count, so the same strict
   comparison holds at n. This extension is independent of the monotonicity theorem.
4. [Monotonicity.lean](Monotonicity.lean) combines the estimates with the
   [exact ranges at three, four and five](../K2n/Main.lean). For k = 2,
   appending A suffices at positive widths since the target is constant.
   For persistence in k the large-k windows are disjoint and ordered.
   A disjoint two-list witness at width four handles the step from two to three.

To reach the sharper paper window, formalize the omission factors in §3 for
s = 2 and compute the four residues in §4 before estimating the mixed contribution.
The current proof deliberately rounds down to a full batch of four.
