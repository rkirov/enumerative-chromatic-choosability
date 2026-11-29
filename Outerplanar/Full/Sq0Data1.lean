/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.Sq0Data0

/-!
# Squares with D1 and DX sides: the finite check, part 1

`sliceB` (`Outerplanar/Full/Sq0Defs.lean`) for the first path code `d0` among the last four codes
of `codes3`, every second code `d1` and (inside each theorem) every third code `d2`: 32 theorems of
eight slices, each slice all `2⁹` root patterns and all admissible side tags. Checked by
`decide +kernel` (about two seconds per theorem). Component C2 of the full outerplanar 3-ECC proof
(agy, 2026-11-28 interactive session); formalized by Claude.
-/

namespace Outerplanar.Full


theorem s40 : (codes3.all fun d2 => sliceB ![true, false, false] ![false, false, false] d2) = true := by
  decide +kernel

theorem s41 : (codes3.all fun d2 => sliceB ![true, false, false] ![false, false, true] d2) = true := by
  decide +kernel

theorem s42 : (codes3.all fun d2 => sliceB ![true, false, false] ![false, true, false] d2) = true := by
  decide +kernel

theorem s43 : (codes3.all fun d2 => sliceB ![true, false, false] ![false, true, true] d2) = true := by
  decide +kernel

theorem s44 : (codes3.all fun d2 => sliceB ![true, false, false] ![true, false, false] d2) = true := by
  decide +kernel

theorem s45 : (codes3.all fun d2 => sliceB ![true, false, false] ![true, false, true] d2) = true := by
  decide +kernel

theorem s46 : (codes3.all fun d2 => sliceB ![true, false, false] ![true, true, false] d2) = true := by
  decide +kernel

theorem s47 : (codes3.all fun d2 => sliceB ![true, false, false] ![true, true, true] d2) = true := by
  decide +kernel

theorem s50 : (codes3.all fun d2 => sliceB ![true, false, true] ![false, false, false] d2) = true := by
  decide +kernel

theorem s51 : (codes3.all fun d2 => sliceB ![true, false, true] ![false, false, true] d2) = true := by
  decide +kernel

theorem s52 : (codes3.all fun d2 => sliceB ![true, false, true] ![false, true, false] d2) = true := by
  decide +kernel

theorem s53 : (codes3.all fun d2 => sliceB ![true, false, true] ![false, true, true] d2) = true := by
  decide +kernel

theorem s54 : (codes3.all fun d2 => sliceB ![true, false, true] ![true, false, false] d2) = true := by
  decide +kernel

theorem s55 : (codes3.all fun d2 => sliceB ![true, false, true] ![true, false, true] d2) = true := by
  decide +kernel

theorem s56 : (codes3.all fun d2 => sliceB ![true, false, true] ![true, true, false] d2) = true := by
  decide +kernel

theorem s57 : (codes3.all fun d2 => sliceB ![true, false, true] ![true, true, true] d2) = true := by
  decide +kernel

theorem s60 : (codes3.all fun d2 => sliceB ![true, true, false] ![false, false, false] d2) = true := by
  decide +kernel

theorem s61 : (codes3.all fun d2 => sliceB ![true, true, false] ![false, false, true] d2) = true := by
  decide +kernel

theorem s62 : (codes3.all fun d2 => sliceB ![true, true, false] ![false, true, false] d2) = true := by
  decide +kernel

theorem s63 : (codes3.all fun d2 => sliceB ![true, true, false] ![false, true, true] d2) = true := by
  decide +kernel

theorem s64 : (codes3.all fun d2 => sliceB ![true, true, false] ![true, false, false] d2) = true := by
  decide +kernel

theorem s65 : (codes3.all fun d2 => sliceB ![true, true, false] ![true, false, true] d2) = true := by
  decide +kernel

theorem s66 : (codes3.all fun d2 => sliceB ![true, true, false] ![true, true, false] d2) = true := by
  decide +kernel

theorem s67 : (codes3.all fun d2 => sliceB ![true, true, false] ![true, true, true] d2) = true := by
  decide +kernel

theorem s70 : (codes3.all fun d2 => sliceB ![true, true, true] ![false, false, false] d2) = true := by
  decide +kernel

theorem s71 : (codes3.all fun d2 => sliceB ![true, true, true] ![false, false, true] d2) = true := by
  decide +kernel

theorem s72 : (codes3.all fun d2 => sliceB ![true, true, true] ![false, true, false] d2) = true := by
  decide +kernel

theorem s73 : (codes3.all fun d2 => sliceB ![true, true, true] ![false, true, true] d2) = true := by
  decide +kernel

theorem s74 : (codes3.all fun d2 => sliceB ![true, true, true] ![true, false, false] d2) = true := by
  decide +kernel

theorem s75 : (codes3.all fun d2 => sliceB ![true, true, true] ![true, false, true] d2) = true := by
  decide +kernel

theorem s76 : (codes3.all fun d2 => sliceB ![true, true, true] ![true, true, false] d2) = true := by
  decide +kernel

theorem s77 : (codes3.all fun d2 => sliceB ![true, true, true] ![true, true, true] d2) = true := by
  decide +kernel

end Outerplanar.Full
