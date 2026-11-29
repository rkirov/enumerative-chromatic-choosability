/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.Sq0Defs

/-!
# Squares with D1 and DX sides: the finite check, part 0

`sliceB` (`Outerplanar/Full/Sq0Defs.lean`) for the first path code `d0` among the first four codes
of `codes3`, every second code `d1` and (inside each theorem) every third code `d2`: 32 theorems of
eight slices, each slice all `2⁹` root patterns and all admissible side tags. Checked by
`decide +kernel` (about two seconds per theorem). Component C2 of the full outerplanar 3-ECC proof
(agy, 2026-11-28 interactive session); formalized by Claude.
-/

namespace Outerplanar.Full


theorem s00 : (codes3.all fun d2 => sliceB ![false, false, false] ![false, false, false] d2) = true := by
  decide +kernel

theorem s01 : (codes3.all fun d2 => sliceB ![false, false, false] ![false, false, true] d2) = true := by
  decide +kernel

theorem s02 : (codes3.all fun d2 => sliceB ![false, false, false] ![false, true, false] d2) = true := by
  decide +kernel

theorem s03 : (codes3.all fun d2 => sliceB ![false, false, false] ![false, true, true] d2) = true := by
  decide +kernel

theorem s04 : (codes3.all fun d2 => sliceB ![false, false, false] ![true, false, false] d2) = true := by
  decide +kernel

theorem s05 : (codes3.all fun d2 => sliceB ![false, false, false] ![true, false, true] d2) = true := by
  decide +kernel

theorem s06 : (codes3.all fun d2 => sliceB ![false, false, false] ![true, true, false] d2) = true := by
  decide +kernel

theorem s07 : (codes3.all fun d2 => sliceB ![false, false, false] ![true, true, true] d2) = true := by
  decide +kernel

theorem s10 : (codes3.all fun d2 => sliceB ![false, false, true] ![false, false, false] d2) = true := by
  decide +kernel

theorem s11 : (codes3.all fun d2 => sliceB ![false, false, true] ![false, false, true] d2) = true := by
  decide +kernel

theorem s12 : (codes3.all fun d2 => sliceB ![false, false, true] ![false, true, false] d2) = true := by
  decide +kernel

theorem s13 : (codes3.all fun d2 => sliceB ![false, false, true] ![false, true, true] d2) = true := by
  decide +kernel

theorem s14 : (codes3.all fun d2 => sliceB ![false, false, true] ![true, false, false] d2) = true := by
  decide +kernel

theorem s15 : (codes3.all fun d2 => sliceB ![false, false, true] ![true, false, true] d2) = true := by
  decide +kernel

theorem s16 : (codes3.all fun d2 => sliceB ![false, false, true] ![true, true, false] d2) = true := by
  decide +kernel

theorem s17 : (codes3.all fun d2 => sliceB ![false, false, true] ![true, true, true] d2) = true := by
  decide +kernel

theorem s20 : (codes3.all fun d2 => sliceB ![false, true, false] ![false, false, false] d2) = true := by
  decide +kernel

theorem s21 : (codes3.all fun d2 => sliceB ![false, true, false] ![false, false, true] d2) = true := by
  decide +kernel

theorem s22 : (codes3.all fun d2 => sliceB ![false, true, false] ![false, true, false] d2) = true := by
  decide +kernel

theorem s23 : (codes3.all fun d2 => sliceB ![false, true, false] ![false, true, true] d2) = true := by
  decide +kernel

theorem s24 : (codes3.all fun d2 => sliceB ![false, true, false] ![true, false, false] d2) = true := by
  decide +kernel

theorem s25 : (codes3.all fun d2 => sliceB ![false, true, false] ![true, false, true] d2) = true := by
  decide +kernel

theorem s26 : (codes3.all fun d2 => sliceB ![false, true, false] ![true, true, false] d2) = true := by
  decide +kernel

theorem s27 : (codes3.all fun d2 => sliceB ![false, true, false] ![true, true, true] d2) = true := by
  decide +kernel

theorem s30 : (codes3.all fun d2 => sliceB ![false, true, true] ![false, false, false] d2) = true := by
  decide +kernel

theorem s31 : (codes3.all fun d2 => sliceB ![false, true, true] ![false, false, true] d2) = true := by
  decide +kernel

theorem s32 : (codes3.all fun d2 => sliceB ![false, true, true] ![false, true, false] d2) = true := by
  decide +kernel

theorem s33 : (codes3.all fun d2 => sliceB ![false, true, true] ![false, true, true] d2) = true := by
  decide +kernel

theorem s34 : (codes3.all fun d2 => sliceB ![false, true, true] ![true, false, false] d2) = true := by
  decide +kernel

theorem s35 : (codes3.all fun d2 => sliceB ![false, true, true] ![true, false, true] d2) = true := by
  decide +kernel

theorem s36 : (codes3.all fun d2 => sliceB ![false, true, true] ![true, true, false] d2) = true := by
  decide +kernel

theorem s37 : (codes3.all fun d2 => sliceB ![false, true, true] ![true, true, true] d2) = true := by
  decide +kernel

end Outerplanar.Full
