/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.LongOneS

/-!
# Axiom checks for the full outerplanar 3-ECC theorem

The headline statements of `Outerplanar/Full/` depend on no axioms beyond the three standard ones
(checked by `#guard_msgs`). The automaton proof is agy's (2026-11-28 interactive session);
formalized by Claude.
-/

/-- info: 'Outerplanar.Full.ecc_three_of_blocks_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Outerplanar.Full.ecc_three_of_blocks_full

/-- info: 'Outerplanar.Full.ecc_three_of_isDissection_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Outerplanar.Full.ecc_three_of_isDissection_full

/-- info: 'Outerplanar.Full.longEvenOneS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Outerplanar.Full.longEvenOneS

/-- info: 'Outerplanar.Full.shape_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Outerplanar.Full.shape_cap

/-- info: 'Outerplanar.Full.path_w23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Outerplanar.Full.path_w23
