import Outerplanar.Wecc.Dichotomy.Top.Linear
import Outerplanar.Wecc.Dichotomy.Top.Sharp
/-!
# Submission for `ChallengeThresholds.lean`

Everything is proved in `Outerplanar/Wecc/Dichotomy/Top/` under the names used in the challenge, so importing
the modules is the whole submission, as for `Submission.lean`:

* topological minors: `TopMinor.lean` (the dichotomy and the quadratic threshold) and `Sharp.lean` (the order
  `t² / log t`; the lower bound is in `Ordered.lean`);
* minors: `Minor.lean` (the threshold of order `t log t`) and `Linear.lean` (the linear one; the lower bound is
  in `Lower.lean`).

Only these modules are imported, not the whole library: the comparator exports and replays what the claims use.
-/
