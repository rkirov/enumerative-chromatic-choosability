# A two-endpoint proof for K₂,ₙ and a one-step extension of counterexamples

**Lean status, 16 December 2026.** [Monotonicity.lean](Monotonicity.lean) proves
the first implication below and the existence of a first failing width in
(2(k−1)², 4(k−1)²] for k ≥ 6. [Endpoints.lean](Endpoints.lean) proves the
two-endpoint inequality. [Step.lean](Step.lean) uses the existing mixed-class
AM–GM estimate instead of counting misses in §2. [Periodic.lean](Periodic.lean)
evaluates the four types at 4(k−1)² and extends by copies of the first hub.
The sharper window in §§3–4 remains a paper argument.

The argument uses the class estimates already
proved in [Classes.lean](Classes.lean). The push into the hub union, the one-private
case and the four-type witness come from [Kaul et al., Lemmas 5, 6 and 11](https://arxiv.org/pdf/2207.04831).
Their Conjecture 8 asks for the first implication below. No priority claim is intended.

* For each positive integer k, ECC at k for K₂,ₙ₊₁ implies ECC at k for K₂,ₙ.
* For k ≥ 6, put m = k − 1, ρ = 1 − 1/m, q = 1 − 1/m², δ = −log q and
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

## 5. Formalization map

1. `interpolate` proves the concavity lemma in the free variables z,w, then `two_endpoints` and `comparison` specialize it using
   `pow_eq_exp`, `lowerG_le_sum` and `termPQ`. They reuse the case split in
   `colConst_le_sum`. No change to the existing checked analytic proof is needed.
2. `mixed_large` bounds M alone by 2kmz under strict failure. `rectangle`
   proves the required decrease by summing over its discounted rectangle. For monotonicity alone the only witness evaluation needed
   is n = 4m². At this width H ≤ 4/e and M ≤ 4(m−1)exp(−2m), so H+M < 2.
   Then apply §2 repeatedly to this overlapping witness.
3. Open work. Add §3 and the four residues of §4 for the sharp window.
4. For the monotonicity statement at k = 3,4,5 use [the exact Lean ranges](../K2n/Main.lean).
   At k = 2, n ≤ 3 follows from forests, the four-cycle and K₂,₃.
   At n ≥ 4 give the hubs disjoint pairs and forbid each of the four hub
   choices by a right list consisting of that pair, extending arbitrarily.
   At k = 1 the comparison is immediate (zero ordinary colourings for n ≥ 1,
   equality at n = 0).
