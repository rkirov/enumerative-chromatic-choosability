/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.SqXData.H1
import Outerplanar.Full.SqXData.T2A_00
import Outerplanar.Full.SqXData.T2A_01
import Outerplanar.Full.SqXData.T2A_02
import Outerplanar.Full.SqXData.T2A_03
import Outerplanar.Full.SqXData.T2A_04
import Outerplanar.Full.SqXData.T2A_05
import Outerplanar.Full.SqXData.T2A_06
import Outerplanar.Full.SqXData.T2A_07
import Outerplanar.Full.SqXData.T2A_08
import Outerplanar.Full.SqXData.T2A_09
import Outerplanar.Full.SqXData.T2A_10
import Outerplanar.Full.SqXData.T2A_11
import Outerplanar.Full.SqXData.T2A_12
import Outerplanar.Full.SqXData.T2A_13
import Outerplanar.Full.SqXData.T2A_14
import Outerplanar.Full.SqXData.T2A_15
import Outerplanar.Full.SqXData.T2A_16
import Outerplanar.Full.SqXData.T2A_17
import Outerplanar.Full.SqXData.T2A_18
import Outerplanar.Full.SqXData.T2A_19
import Outerplanar.Full.SqXData.T2A_20
import Outerplanar.Full.SqXData.T2A_21
import Outerplanar.Full.SqXData.T2A_22
import Outerplanar.Full.SqXData.T2A_23
import Outerplanar.Full.SqXData.T2A_24
import Outerplanar.Full.SqXData.T2A_25
import Outerplanar.Full.SqXData.T2A_26
import Outerplanar.Full.SqXData.T2A_27
import Outerplanar.Full.SqXData.T2A_28
import Outerplanar.Full.SqXData.T2A_29
import Outerplanar.Full.SqXData.T2A_30
import Outerplanar.Full.SqXData.T2A_31
import Outerplanar.Full.SqXData.T2A_32
import Outerplanar.Full.SqXData.T2A_33
import Outerplanar.Full.SqXData.T2A_34
import Outerplanar.Full.SqXData.T2A_35
import Outerplanar.Full.SqXData.T2A_36
import Outerplanar.Full.SqXData.T2A_37
import Outerplanar.Full.SqXData.T2A_38
import Outerplanar.Full.SqXData.T2A_39
import Outerplanar.Full.SqXData.T2A_40
import Outerplanar.Full.SqXData.T2A_41
import Outerplanar.Full.SqXData.T2A_42
import Outerplanar.Full.SqXData.T2A_43
import Outerplanar.Full.SqXData.T2A_44
import Outerplanar.Full.SqXData.T2A_45
import Outerplanar.Full.SqXData.T2A_46
import Outerplanar.Full.SqXData.T2A_47
import Outerplanar.Full.SqXData.T2D_00
import Outerplanar.Full.SqXData.T2D_01
import Outerplanar.Full.SqXData.T2D_02
import Outerplanar.Full.SqXData.T2D_03
import Outerplanar.Full.SqXData.T2D_04
import Outerplanar.Full.SqXData.T2D_05
import Outerplanar.Full.SqXData.T2D_06
import Outerplanar.Full.SqXData.T2D_07
import Outerplanar.Full.SqXData.T2D_08
import Outerplanar.Full.SqXData.T2D_09
import Outerplanar.Full.SqXData.T2D_10
import Outerplanar.Full.SqXData.T2D_11
import Outerplanar.Full.SqXData.T2D_12
import Outerplanar.Full.SqXData.T2D_13
import Outerplanar.Full.SqXData.T2D_14
import Outerplanar.Full.SqXData.T2D_15
import Outerplanar.Full.SqXData.T2D_16
import Outerplanar.Full.SqXData.T2D_17
import Outerplanar.Full.SqXData.T2D_18
import Outerplanar.Full.SqXData.T2D_19
import Outerplanar.Full.SqXData.T2D_20
import Outerplanar.Full.SqXData.T2D_21
import Outerplanar.Full.SqXData.T2D_22
import Outerplanar.Full.SqXData.T2D_23
import Outerplanar.Full.SqXData.T2D_24
import Outerplanar.Full.SqXData.T3A_00
import Outerplanar.Full.SqXData.T3A_01
import Outerplanar.Full.SqXData.T3A_02
import Outerplanar.Full.SqXData.T3A_03
import Outerplanar.Full.SqXData.T3A_04
import Outerplanar.Full.SqXData.T3A_05
import Outerplanar.Full.SqXData.T3D_00
import Outerplanar.Full.SqXData.T3D_01
import Outerplanar.Full.SqXData.T3D_02
import Outerplanar.Full.SqXData.T3D_03
import Outerplanar.Full.SqXData.T3D_04
import Outerplanar.Full.SqXData.T3D_05
import Outerplanar.Full.SqXData.T3D_06
import Outerplanar.Full.SqXData.T3D_07
import Outerplanar.Full.SqXData.T3D_08
import Outerplanar.Full.SqXData.T3D_09
import Outerplanar.Full.SqXData.T3D_10
import Outerplanar.Full.SqXData.T3D_11
import Outerplanar.Full.SqXData.T3D_12
import Outerplanar.Full.SqXData.T3D_13
import Outerplanar.Full.SqXData.T3D_14
import Outerplanar.Full.SqXData.T3D_15
import Outerplanar.Full.SqXData.T3D_16
import Outerplanar.Full.SqXData.T3D_17
import Outerplanar.Full.SqXData.T3D_18

/-!
# The steps out of W on squares: the finite checks hold (milestone M7)

The finite checks of components C6-T2 and C6-T3 (`Outerplanar/Full/SqXT23Defs.lean`) and the
records of the bound of W_1L, assembled from the slices of `Outerplanar/Full/SqXData/` (generated
by `ai_research_notes/full3ecc_lean_gen/m7/gen_t23.py`, `emit_t23.py`). Part of the formalization
of the full outerplanar 3-ECC proof (agy, 2026-11-28 interactive session); formalized by Claude.
-/

namespace Outerplanar.Full

theorem t2al_cov_0 (da db : Fin 3 → Bool) : ∃ recs : List XRec,
    (recs.all checkX && t2Aln recs t2exc 0 da db) = true := by
  have hda := mem_codes3 da
  have hdb := mem_codes3 db
  simp only [codes3, List.mem_cons, List.not_mem_nil, or_false] at hda hdb
  rcases hda with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hdb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨_, x2a_0_0_0_ok⟩,
    ⟨_, x2a_0_0_1_ok⟩,
    ⟨_, x2a_0_0_2_ok⟩,
    ⟨_, x2a_0_0_3_ok⟩,
    ⟨_, x2a_0_0_4_ok⟩,
    ⟨_, x2a_0_0_5_ok⟩,
    ⟨_, x2a_0_0_6_ok⟩,
    ⟨_, x2a_0_0_7_ok⟩,
    ⟨_, x2a_0_1_0_ok⟩,
    ⟨_, x2a_0_1_1_ok⟩,
    ⟨_, x2a_0_1_2_ok⟩,
    ⟨_, x2a_0_1_3_ok⟩,
    ⟨_, x2a_0_1_4_ok⟩,
    ⟨_, x2a_0_1_5_ok⟩,
    ⟨_, x2a_0_1_6_ok⟩,
    ⟨_, x2a_0_1_7_ok⟩,
    ⟨_, x2a_0_2_0_ok⟩,
    ⟨_, x2a_0_2_1_ok⟩,
    ⟨_, x2a_0_2_2_ok⟩,
    ⟨_, x2a_0_2_3_ok⟩,
    ⟨_, x2a_0_2_4_ok⟩,
    ⟨_, x2a_0_2_5_ok⟩,
    ⟨_, x2a_0_2_6_ok⟩,
    ⟨_, x2a_0_2_7_ok⟩,
    ⟨_, x2a_0_3_0_ok⟩,
    ⟨_, x2a_0_3_1_ok⟩,
    ⟨_, x2a_0_3_2_ok⟩,
    ⟨_, x2a_0_3_3_ok⟩,
    ⟨_, x2a_0_3_4_ok⟩,
    ⟨_, x2a_0_3_5_ok⟩,
    ⟨_, x2a_0_3_6_ok⟩,
    ⟨_, x2a_0_3_7_ok⟩,
    ⟨_, x2a_0_4_0_ok⟩,
    ⟨_, x2a_0_4_1_ok⟩,
    ⟨_, x2a_0_4_2_ok⟩,
    ⟨_, x2a_0_4_3_ok⟩,
    ⟨_, x2a_0_4_4_ok⟩,
    ⟨_, x2a_0_4_5_ok⟩,
    ⟨_, x2a_0_4_6_ok⟩,
    ⟨_, x2a_0_4_7_ok⟩,
    ⟨_, x2a_0_5_0_ok⟩,
    ⟨_, x2a_0_5_1_ok⟩,
    ⟨_, x2a_0_5_2_ok⟩,
    ⟨_, x2a_0_5_3_ok⟩,
    ⟨_, x2a_0_5_4_ok⟩,
    ⟨_, x2a_0_5_5_ok⟩,
    ⟨_, x2a_0_5_6_ok⟩,
    ⟨_, x2a_0_5_7_ok⟩,
    ⟨_, x2a_0_6_0_ok⟩,
    ⟨_, x2a_0_6_1_ok⟩,
    ⟨_, x2a_0_6_2_ok⟩,
    ⟨_, x2a_0_6_3_ok⟩,
    ⟨_, x2a_0_6_4_ok⟩,
    ⟨_, x2a_0_6_5_ok⟩,
    ⟨_, x2a_0_6_6_ok⟩,
    ⟨_, x2a_0_6_7_ok⟩,
    ⟨_, x2a_0_7_0_ok⟩,
    ⟨_, x2a_0_7_1_ok⟩,
    ⟨_, x2a_0_7_2_ok⟩,
    ⟨_, x2a_0_7_3_ok⟩,
    ⟨_, x2a_0_7_4_ok⟩,
    ⟨_, x2a_0_7_5_ok⟩,
    ⟨_, x2a_0_7_6_ok⟩,
    ⟨_, x2a_0_7_7_ok⟩]

theorem t2ad_cov_0 (da db : Fin 3 → Bool) : ∃ recs : List XRec,
    (recs.all checkX && t2Adp recs t2exc 0 da db) = true := by
  have hda := mem_codes3 da
  have hdb := mem_codes3 db
  simp only [codes3, List.mem_cons, List.not_mem_nil, or_false] at hda hdb
  rcases hda with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hdb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨_, x2d_0_0_0_ok⟩,
    ⟨_, x2d_0_0_1_ok⟩,
    ⟨_, x2d_0_0_2_ok⟩,
    ⟨_, x2d_0_0_3_ok⟩,
    ⟨_, x2d_0_0_4_ok⟩,
    ⟨_, x2d_0_0_5_ok⟩,
    ⟨_, x2d_0_0_6_ok⟩,
    ⟨_, x2d_0_0_7_ok⟩,
    ⟨_, x2d_0_1_0_ok⟩,
    ⟨_, x2d_0_1_1_ok⟩,
    ⟨_, x2d_0_1_2_ok⟩,
    ⟨_, x2d_0_1_3_ok⟩,
    ⟨_, x2d_0_1_4_ok⟩,
    ⟨_, x2d_0_1_5_ok⟩,
    ⟨_, x2d_0_1_6_ok⟩,
    ⟨_, x2d_0_1_7_ok⟩,
    ⟨_, x2d_0_2_0_ok⟩,
    ⟨_, x2d_0_2_1_ok⟩,
    ⟨_, x2d_0_2_2_ok⟩,
    ⟨_, x2d_0_2_3_ok⟩,
    ⟨_, x2d_0_2_4_ok⟩,
    ⟨_, x2d_0_2_5_ok⟩,
    ⟨_, x2d_0_2_6_ok⟩,
    ⟨_, x2d_0_2_7_ok⟩,
    ⟨_, x2d_0_3_0_ok⟩,
    ⟨_, x2d_0_3_1_ok⟩,
    ⟨_, x2d_0_3_2_ok⟩,
    ⟨_, x2d_0_3_3_ok⟩,
    ⟨_, x2d_0_3_4_ok⟩,
    ⟨_, x2d_0_3_5_ok⟩,
    ⟨_, x2d_0_3_6_ok⟩,
    ⟨_, x2d_0_3_7_ok⟩,
    ⟨_, x2d_0_4_0_ok⟩,
    ⟨_, x2d_0_4_1_ok⟩,
    ⟨_, x2d_0_4_2_ok⟩,
    ⟨_, x2d_0_4_3_ok⟩,
    ⟨_, x2d_0_4_4_ok⟩,
    ⟨_, x2d_0_4_5_ok⟩,
    ⟨_, x2d_0_4_6_ok⟩,
    ⟨_, x2d_0_4_7_ok⟩,
    ⟨_, x2d_0_5_0_ok⟩,
    ⟨_, x2d_0_5_1_ok⟩,
    ⟨_, x2d_0_5_2_ok⟩,
    ⟨_, x2d_0_5_3_ok⟩,
    ⟨_, x2d_0_5_4_ok⟩,
    ⟨_, x2d_0_5_5_ok⟩,
    ⟨_, x2d_0_5_6_ok⟩,
    ⟨_, x2d_0_5_7_ok⟩,
    ⟨_, x2d_0_6_0_ok⟩,
    ⟨_, x2d_0_6_1_ok⟩,
    ⟨_, x2d_0_6_2_ok⟩,
    ⟨_, x2d_0_6_3_ok⟩,
    ⟨_, x2d_0_6_4_ok⟩,
    ⟨_, x2d_0_6_5_ok⟩,
    ⟨_, x2d_0_6_6_ok⟩,
    ⟨_, x2d_0_6_7_ok⟩,
    ⟨_, x2d_0_7_0_ok⟩,
    ⟨_, x2d_0_7_1_ok⟩,
    ⟨_, x2d_0_7_2_ok⟩,
    ⟨_, x2d_0_7_3_ok⟩,
    ⟨_, x2d_0_7_4_ok⟩,
    ⟨_, x2d_0_7_5_ok⟩,
    ⟨_, x2d_0_7_6_ok⟩,
    ⟨_, x2d_0_7_7_ok⟩]

theorem t2al_cov_1 (da db : Fin 3 → Bool) : ∃ recs : List XRec,
    (recs.all checkX && t2Aln recs t2exc 1 da db) = true := by
  have hda := mem_codes3 da
  have hdb := mem_codes3 db
  simp only [codes3, List.mem_cons, List.not_mem_nil, or_false] at hda hdb
  rcases hda with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hdb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨_, x2a_1_0_0_ok⟩,
    ⟨_, x2a_1_0_1_ok⟩,
    ⟨_, x2a_1_0_2_ok⟩,
    ⟨_, x2a_1_0_3_ok⟩,
    ⟨_, x2a_1_0_4_ok⟩,
    ⟨_, x2a_1_0_5_ok⟩,
    ⟨_, x2a_1_0_6_ok⟩,
    ⟨_, x2a_1_0_7_ok⟩,
    ⟨_, x2a_1_1_0_ok⟩,
    ⟨_, x2a_1_1_1_ok⟩,
    ⟨_, x2a_1_1_2_ok⟩,
    ⟨_, x2a_1_1_3_ok⟩,
    ⟨_, x2a_1_1_4_ok⟩,
    ⟨_, x2a_1_1_5_ok⟩,
    ⟨_, x2a_1_1_6_ok⟩,
    ⟨_, x2a_1_1_7_ok⟩,
    ⟨_, x2a_1_2_0_ok⟩,
    ⟨_, x2a_1_2_1_ok⟩,
    ⟨_, x2a_1_2_2_ok⟩,
    ⟨_, x2a_1_2_3_ok⟩,
    ⟨_, x2a_1_2_4_ok⟩,
    ⟨_, x2a_1_2_5_ok⟩,
    ⟨_, x2a_1_2_6_ok⟩,
    ⟨_, x2a_1_2_7_ok⟩,
    ⟨_, x2a_1_3_0_ok⟩,
    ⟨_, x2a_1_3_1_ok⟩,
    ⟨_, x2a_1_3_2_ok⟩,
    ⟨_, x2a_1_3_3_ok⟩,
    ⟨_, x2a_1_3_4_ok⟩,
    ⟨_, x2a_1_3_5_ok⟩,
    ⟨_, x2a_1_3_6_ok⟩,
    ⟨_, x2a_1_3_7_ok⟩,
    ⟨_, x2a_1_4_0_ok⟩,
    ⟨_, x2a_1_4_1_ok⟩,
    ⟨_, x2a_1_4_2_ok⟩,
    ⟨_, x2a_1_4_3_ok⟩,
    ⟨_, x2a_1_4_4_ok⟩,
    ⟨_, x2a_1_4_5_ok⟩,
    ⟨_, x2a_1_4_6_ok⟩,
    ⟨_, x2a_1_4_7_ok⟩,
    ⟨_, x2a_1_5_0_ok⟩,
    ⟨_, x2a_1_5_1_ok⟩,
    ⟨_, x2a_1_5_2_ok⟩,
    ⟨_, x2a_1_5_3_ok⟩,
    ⟨_, x2a_1_5_4_ok⟩,
    ⟨_, x2a_1_5_5_ok⟩,
    ⟨_, x2a_1_5_6_ok⟩,
    ⟨_, x2a_1_5_7_ok⟩,
    ⟨_, x2a_1_6_0_ok⟩,
    ⟨_, x2a_1_6_1_ok⟩,
    ⟨_, x2a_1_6_2_ok⟩,
    ⟨_, x2a_1_6_3_ok⟩,
    ⟨_, x2a_1_6_4_ok⟩,
    ⟨_, x2a_1_6_5_ok⟩,
    ⟨_, x2a_1_6_6_ok⟩,
    ⟨_, x2a_1_6_7_ok⟩,
    ⟨_, x2a_1_7_0_ok⟩,
    ⟨_, x2a_1_7_1_ok⟩,
    ⟨_, x2a_1_7_2_ok⟩,
    ⟨_, x2a_1_7_3_ok⟩,
    ⟨_, x2a_1_7_4_ok⟩,
    ⟨_, x2a_1_7_5_ok⟩,
    ⟨_, x2a_1_7_6_ok⟩,
    ⟨_, x2a_1_7_7_ok⟩]

theorem t2ad_cov_1 (da db : Fin 3 → Bool) : ∃ recs : List XRec,
    (recs.all checkX && t2Adp recs t2exc 1 da db) = true := by
  have hda := mem_codes3 da
  have hdb := mem_codes3 db
  simp only [codes3, List.mem_cons, List.not_mem_nil, or_false] at hda hdb
  rcases hda with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hdb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨_, x2d_1_0_0_ok⟩,
    ⟨_, x2d_1_0_1_ok⟩,
    ⟨_, x2d_1_0_2_ok⟩,
    ⟨_, x2d_1_0_3_ok⟩,
    ⟨_, x2d_1_0_4_ok⟩,
    ⟨_, x2d_1_0_5_ok⟩,
    ⟨_, x2d_1_0_6_ok⟩,
    ⟨_, x2d_1_0_7_ok⟩,
    ⟨_, x2d_1_1_0_ok⟩,
    ⟨_, x2d_1_1_1_ok⟩,
    ⟨_, x2d_1_1_2_ok⟩,
    ⟨_, x2d_1_1_3_ok⟩,
    ⟨_, x2d_1_1_4_ok⟩,
    ⟨_, x2d_1_1_5_ok⟩,
    ⟨_, x2d_1_1_6_ok⟩,
    ⟨_, x2d_1_1_7_ok⟩,
    ⟨_, x2d_1_2_0_ok⟩,
    ⟨_, x2d_1_2_1_ok⟩,
    ⟨_, x2d_1_2_2_ok⟩,
    ⟨_, x2d_1_2_3_ok⟩,
    ⟨_, x2d_1_2_4_ok⟩,
    ⟨_, x2d_1_2_5_ok⟩,
    ⟨_, x2d_1_2_6_ok⟩,
    ⟨_, x2d_1_2_7_ok⟩,
    ⟨_, x2d_1_3_0_ok⟩,
    ⟨_, x2d_1_3_1_ok⟩,
    ⟨_, x2d_1_3_2_ok⟩,
    ⟨_, x2d_1_3_3_ok⟩,
    ⟨_, x2d_1_3_4_ok⟩,
    ⟨_, x2d_1_3_5_ok⟩,
    ⟨_, x2d_1_3_6_ok⟩,
    ⟨_, x2d_1_3_7_ok⟩,
    ⟨_, x2d_1_4_0_ok⟩,
    ⟨_, x2d_1_4_1_ok⟩,
    ⟨_, x2d_1_4_2_ok⟩,
    ⟨_, x2d_1_4_3_ok⟩,
    ⟨_, x2d_1_4_4_ok⟩,
    ⟨_, x2d_1_4_5_ok⟩,
    ⟨_, x2d_1_4_6_ok⟩,
    ⟨_, x2d_1_4_7_ok⟩,
    ⟨_, x2d_1_5_0_ok⟩,
    ⟨_, x2d_1_5_1_ok⟩,
    ⟨_, x2d_1_5_2_ok⟩,
    ⟨_, x2d_1_5_3_ok⟩,
    ⟨_, x2d_1_5_4_ok⟩,
    ⟨_, x2d_1_5_5_ok⟩,
    ⟨_, x2d_1_5_6_ok⟩,
    ⟨_, x2d_1_5_7_ok⟩,
    ⟨_, x2d_1_6_0_ok⟩,
    ⟨_, x2d_1_6_1_ok⟩,
    ⟨_, x2d_1_6_2_ok⟩,
    ⟨_, x2d_1_6_3_ok⟩,
    ⟨_, x2d_1_6_4_ok⟩,
    ⟨_, x2d_1_6_5_ok⟩,
    ⟨_, x2d_1_6_6_ok⟩,
    ⟨_, x2d_1_6_7_ok⟩,
    ⟨_, x2d_1_7_0_ok⟩,
    ⟨_, x2d_1_7_1_ok⟩,
    ⟨_, x2d_1_7_2_ok⟩,
    ⟨_, x2d_1_7_3_ok⟩,
    ⟨_, x2d_1_7_4_ok⟩,
    ⟨_, x2d_1_7_5_ok⟩,
    ⟨_, x2d_1_7_6_ok⟩,
    ⟨_, x2d_1_7_7_ok⟩]

theorem t2al_cov_2 (da db : Fin 3 → Bool) : ∃ recs : List XRec,
    (recs.all checkX && t2Aln recs t2exc 2 da db) = true := by
  have hda := mem_codes3 da
  have hdb := mem_codes3 db
  simp only [codes3, List.mem_cons, List.not_mem_nil, or_false] at hda hdb
  rcases hda with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hdb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨_, x2a_2_0_0_ok⟩,
    ⟨_, x2a_2_0_1_ok⟩,
    ⟨_, x2a_2_0_2_ok⟩,
    ⟨_, x2a_2_0_3_ok⟩,
    ⟨_, x2a_2_0_4_ok⟩,
    ⟨_, x2a_2_0_5_ok⟩,
    ⟨_, x2a_2_0_6_ok⟩,
    ⟨_, x2a_2_0_7_ok⟩,
    ⟨_, x2a_2_1_0_ok⟩,
    ⟨_, x2a_2_1_1_ok⟩,
    ⟨_, x2a_2_1_2_ok⟩,
    ⟨_, x2a_2_1_3_ok⟩,
    ⟨_, x2a_2_1_4_ok⟩,
    ⟨_, x2a_2_1_5_ok⟩,
    ⟨_, x2a_2_1_6_ok⟩,
    ⟨_, x2a_2_1_7_ok⟩,
    ⟨_, x2a_2_2_0_ok⟩,
    ⟨_, x2a_2_2_1_ok⟩,
    ⟨_, x2a_2_2_2_ok⟩,
    ⟨_, x2a_2_2_3_ok⟩,
    ⟨_, x2a_2_2_4_ok⟩,
    ⟨_, x2a_2_2_5_ok⟩,
    ⟨_, x2a_2_2_6_ok⟩,
    ⟨_, x2a_2_2_7_ok⟩,
    ⟨_, x2a_2_3_0_ok⟩,
    ⟨_, x2a_2_3_1_ok⟩,
    ⟨_, x2a_2_3_2_ok⟩,
    ⟨_, x2a_2_3_3_ok⟩,
    ⟨_, x2a_2_3_4_ok⟩,
    ⟨_, x2a_2_3_5_ok⟩,
    ⟨_, x2a_2_3_6_ok⟩,
    ⟨_, x2a_2_3_7_ok⟩,
    ⟨_, x2a_2_4_0_ok⟩,
    ⟨_, x2a_2_4_1_ok⟩,
    ⟨_, x2a_2_4_2_ok⟩,
    ⟨_, x2a_2_4_3_ok⟩,
    ⟨_, x2a_2_4_4_ok⟩,
    ⟨_, x2a_2_4_5_ok⟩,
    ⟨_, x2a_2_4_6_ok⟩,
    ⟨_, x2a_2_4_7_ok⟩,
    ⟨_, x2a_2_5_0_ok⟩,
    ⟨_, x2a_2_5_1_ok⟩,
    ⟨_, x2a_2_5_2_ok⟩,
    ⟨_, x2a_2_5_3_ok⟩,
    ⟨_, x2a_2_5_4_ok⟩,
    ⟨_, x2a_2_5_5_ok⟩,
    ⟨_, x2a_2_5_6_ok⟩,
    ⟨_, x2a_2_5_7_ok⟩,
    ⟨_, x2a_2_6_0_ok⟩,
    ⟨_, x2a_2_6_1_ok⟩,
    ⟨_, x2a_2_6_2_ok⟩,
    ⟨_, x2a_2_6_3_ok⟩,
    ⟨_, x2a_2_6_4_ok⟩,
    ⟨_, x2a_2_6_5_ok⟩,
    ⟨_, x2a_2_6_6_ok⟩,
    ⟨_, x2a_2_6_7_ok⟩,
    ⟨_, x2a_2_7_0_ok⟩,
    ⟨_, x2a_2_7_1_ok⟩,
    ⟨_, x2a_2_7_2_ok⟩,
    ⟨_, x2a_2_7_3_ok⟩,
    ⟨_, x2a_2_7_4_ok⟩,
    ⟨_, x2a_2_7_5_ok⟩,
    ⟨_, x2a_2_7_6_ok⟩,
    ⟨_, x2a_2_7_7_ok⟩]

theorem t2ad_cov_2 (da db : Fin 3 → Bool) : ∃ recs : List XRec,
    (recs.all checkX && t2Adp recs t2exc 2 da db) = true := by
  have hda := mem_codes3 da
  have hdb := mem_codes3 db
  simp only [codes3, List.mem_cons, List.not_mem_nil, or_false] at hda hdb
  rcases hda with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hdb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨_, x2d_2_0_0_ok⟩,
    ⟨_, x2d_2_0_1_ok⟩,
    ⟨_, x2d_2_0_2_ok⟩,
    ⟨_, x2d_2_0_3_ok⟩,
    ⟨_, x2d_2_0_4_ok⟩,
    ⟨_, x2d_2_0_5_ok⟩,
    ⟨_, x2d_2_0_6_ok⟩,
    ⟨_, x2d_2_0_7_ok⟩,
    ⟨_, x2d_2_1_0_ok⟩,
    ⟨_, x2d_2_1_1_ok⟩,
    ⟨_, x2d_2_1_2_ok⟩,
    ⟨_, x2d_2_1_3_ok⟩,
    ⟨_, x2d_2_1_4_ok⟩,
    ⟨_, x2d_2_1_5_ok⟩,
    ⟨_, x2d_2_1_6_ok⟩,
    ⟨_, x2d_2_1_7_ok⟩,
    ⟨_, x2d_2_2_0_ok⟩,
    ⟨_, x2d_2_2_1_ok⟩,
    ⟨_, x2d_2_2_2_ok⟩,
    ⟨_, x2d_2_2_3_ok⟩,
    ⟨_, x2d_2_2_4_ok⟩,
    ⟨_, x2d_2_2_5_ok⟩,
    ⟨_, x2d_2_2_6_ok⟩,
    ⟨_, x2d_2_2_7_ok⟩,
    ⟨_, x2d_2_3_0_ok⟩,
    ⟨_, x2d_2_3_1_ok⟩,
    ⟨_, x2d_2_3_2_ok⟩,
    ⟨_, x2d_2_3_3_ok⟩,
    ⟨_, x2d_2_3_4_ok⟩,
    ⟨_, x2d_2_3_5_ok⟩,
    ⟨_, x2d_2_3_6_ok⟩,
    ⟨_, x2d_2_3_7_ok⟩,
    ⟨_, x2d_2_4_0_ok⟩,
    ⟨_, x2d_2_4_1_ok⟩,
    ⟨_, x2d_2_4_2_ok⟩,
    ⟨_, x2d_2_4_3_ok⟩,
    ⟨_, x2d_2_4_4_ok⟩,
    ⟨_, x2d_2_4_5_ok⟩,
    ⟨_, x2d_2_4_6_ok⟩,
    ⟨_, x2d_2_4_7_ok⟩,
    ⟨_, x2d_2_5_0_ok⟩,
    ⟨_, x2d_2_5_1_ok⟩,
    ⟨_, x2d_2_5_2_ok⟩,
    ⟨_, x2d_2_5_3_ok⟩,
    ⟨_, x2d_2_5_4_ok⟩,
    ⟨_, x2d_2_5_5_ok⟩,
    ⟨_, x2d_2_5_6_ok⟩,
    ⟨_, x2d_2_5_7_ok⟩,
    ⟨_, x2d_2_6_0_ok⟩,
    ⟨_, x2d_2_6_1_ok⟩,
    ⟨_, x2d_2_6_2_ok⟩,
    ⟨_, x2d_2_6_3_ok⟩,
    ⟨_, x2d_2_6_4_ok⟩,
    ⟨_, x2d_2_6_5_ok⟩,
    ⟨_, x2d_2_6_6_ok⟩,
    ⟨_, x2d_2_6_7_ok⟩,
    ⟨_, x2d_2_7_0_ok⟩,
    ⟨_, x2d_2_7_1_ok⟩,
    ⟨_, x2d_2_7_2_ok⟩,
    ⟨_, x2d_2_7_3_ok⟩,
    ⟨_, x2d_2_7_4_ok⟩,
    ⟨_, x2d_2_7_5_ok⟩,
    ⟨_, x2d_2_7_6_ok⟩,
    ⟨_, x2d_2_7_7_ok⟩]

theorem t3al_cov_0 (dq : Fin 3 → Bool) : ∃ recs : List XRec,
    (recs.all checkX && t3Aln recs t3exc 0 dq) = true := by
  have hdq := mem_codes3 dq
  simp only [codes3, List.mem_cons, List.not_mem_nil, or_false] at hdq
  rcases hdq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨_, x3a_0_0_ok⟩, ⟨_, x3a_0_1_ok⟩, ⟨_, x3a_0_2_ok⟩, ⟨_, x3a_0_3_ok⟩, ⟨_, x3a_0_4_ok⟩, ⟨_, x3a_0_5_ok⟩, ⟨_, x3a_0_6_ok⟩, ⟨_, x3a_0_7_ok⟩]

theorem t3ad_cov_0_1 (dq d2 : Fin 3 → Bool) : ∃ recs : List XRec,
    (recs.all checkX && t3Adp recs t3exc 0 1 dq d2) = true := by
  have hdq := mem_codes3 dq
  have hd2 := mem_codes3 d2
  simp only [codes3, List.mem_cons, List.not_mem_nil, or_false] at hdq hd2
  rcases hdq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hd2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨_, x3d_0_1_0_0_ok⟩,
    ⟨_, x3d_0_1_0_1_ok⟩,
    ⟨_, x3d_0_1_0_2_ok⟩,
    ⟨_, x3d_0_1_0_3_ok⟩,
    ⟨_, x3d_0_1_0_4_ok⟩,
    ⟨_, x3d_0_1_0_5_ok⟩,
    ⟨_, x3d_0_1_0_6_ok⟩,
    ⟨_, x3d_0_1_0_7_ok⟩,
    ⟨_, x3d_0_1_1_0_ok⟩,
    ⟨_, x3d_0_1_1_1_ok⟩,
    ⟨_, x3d_0_1_1_2_ok⟩,
    ⟨_, x3d_0_1_1_3_ok⟩,
    ⟨_, x3d_0_1_1_4_ok⟩,
    ⟨_, x3d_0_1_1_5_ok⟩,
    ⟨_, x3d_0_1_1_6_ok⟩,
    ⟨_, x3d_0_1_1_7_ok⟩,
    ⟨_, x3d_0_1_2_0_ok⟩,
    ⟨_, x3d_0_1_2_1_ok⟩,
    ⟨_, x3d_0_1_2_2_ok⟩,
    ⟨_, x3d_0_1_2_3_ok⟩,
    ⟨_, x3d_0_1_2_4_ok⟩,
    ⟨_, x3d_0_1_2_5_ok⟩,
    ⟨_, x3d_0_1_2_6_ok⟩,
    ⟨_, x3d_0_1_2_7_ok⟩,
    ⟨_, x3d_0_1_3_0_ok⟩,
    ⟨_, x3d_0_1_3_1_ok⟩,
    ⟨_, x3d_0_1_3_2_ok⟩,
    ⟨_, x3d_0_1_3_3_ok⟩,
    ⟨_, x3d_0_1_3_4_ok⟩,
    ⟨_, x3d_0_1_3_5_ok⟩,
    ⟨_, x3d_0_1_3_6_ok⟩,
    ⟨_, x3d_0_1_3_7_ok⟩,
    ⟨_, x3d_0_1_4_0_ok⟩,
    ⟨_, x3d_0_1_4_1_ok⟩,
    ⟨_, x3d_0_1_4_2_ok⟩,
    ⟨_, x3d_0_1_4_3_ok⟩,
    ⟨_, x3d_0_1_4_4_ok⟩,
    ⟨_, x3d_0_1_4_5_ok⟩,
    ⟨_, x3d_0_1_4_6_ok⟩,
    ⟨_, x3d_0_1_4_7_ok⟩,
    ⟨_, x3d_0_1_5_0_ok⟩,
    ⟨_, x3d_0_1_5_1_ok⟩,
    ⟨_, x3d_0_1_5_2_ok⟩,
    ⟨_, x3d_0_1_5_3_ok⟩,
    ⟨_, x3d_0_1_5_4_ok⟩,
    ⟨_, x3d_0_1_5_5_ok⟩,
    ⟨_, x3d_0_1_5_6_ok⟩,
    ⟨_, x3d_0_1_5_7_ok⟩,
    ⟨_, x3d_0_1_6_0_ok⟩,
    ⟨_, x3d_0_1_6_1_ok⟩,
    ⟨_, x3d_0_1_6_2_ok⟩,
    ⟨_, x3d_0_1_6_3_ok⟩,
    ⟨_, x3d_0_1_6_4_ok⟩,
    ⟨_, x3d_0_1_6_5_ok⟩,
    ⟨_, x3d_0_1_6_6_ok⟩,
    ⟨_, x3d_0_1_6_7_ok⟩,
    ⟨_, x3d_0_1_7_0_ok⟩,
    ⟨_, x3d_0_1_7_1_ok⟩,
    ⟨_, x3d_0_1_7_2_ok⟩,
    ⟨_, x3d_0_1_7_3_ok⟩,
    ⟨_, x3d_0_1_7_4_ok⟩,
    ⟨_, x3d_0_1_7_5_ok⟩,
    ⟨_, x3d_0_1_7_6_ok⟩,
    ⟨_, x3d_0_1_7_7_ok⟩]

theorem t3ad_cov_0_2 (dq d2 : Fin 3 → Bool) : ∃ recs : List XRec,
    (recs.all checkX && t3Adp recs t3exc 0 2 dq d2) = true := by
  have hdq := mem_codes3 dq
  have hd2 := mem_codes3 d2
  simp only [codes3, List.mem_cons, List.not_mem_nil, or_false] at hdq hd2
  rcases hdq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hd2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨_, x3d_0_2_0_0_ok⟩,
    ⟨_, x3d_0_2_0_1_ok⟩,
    ⟨_, x3d_0_2_0_2_ok⟩,
    ⟨_, x3d_0_2_0_3_ok⟩,
    ⟨_, x3d_0_2_0_4_ok⟩,
    ⟨_, x3d_0_2_0_5_ok⟩,
    ⟨_, x3d_0_2_0_6_ok⟩,
    ⟨_, x3d_0_2_0_7_ok⟩,
    ⟨_, x3d_0_2_1_0_ok⟩,
    ⟨_, x3d_0_2_1_1_ok⟩,
    ⟨_, x3d_0_2_1_2_ok⟩,
    ⟨_, x3d_0_2_1_3_ok⟩,
    ⟨_, x3d_0_2_1_4_ok⟩,
    ⟨_, x3d_0_2_1_5_ok⟩,
    ⟨_, x3d_0_2_1_6_ok⟩,
    ⟨_, x3d_0_2_1_7_ok⟩,
    ⟨_, x3d_0_2_2_0_ok⟩,
    ⟨_, x3d_0_2_2_1_ok⟩,
    ⟨_, x3d_0_2_2_2_ok⟩,
    ⟨_, x3d_0_2_2_3_ok⟩,
    ⟨_, x3d_0_2_2_4_ok⟩,
    ⟨_, x3d_0_2_2_5_ok⟩,
    ⟨_, x3d_0_2_2_6_ok⟩,
    ⟨_, x3d_0_2_2_7_ok⟩,
    ⟨_, x3d_0_2_3_0_ok⟩,
    ⟨_, x3d_0_2_3_1_ok⟩,
    ⟨_, x3d_0_2_3_2_ok⟩,
    ⟨_, x3d_0_2_3_3_ok⟩,
    ⟨_, x3d_0_2_3_4_ok⟩,
    ⟨_, x3d_0_2_3_5_ok⟩,
    ⟨_, x3d_0_2_3_6_ok⟩,
    ⟨_, x3d_0_2_3_7_ok⟩,
    ⟨_, x3d_0_2_4_0_ok⟩,
    ⟨_, x3d_0_2_4_1_ok⟩,
    ⟨_, x3d_0_2_4_2_ok⟩,
    ⟨_, x3d_0_2_4_3_ok⟩,
    ⟨_, x3d_0_2_4_4_ok⟩,
    ⟨_, x3d_0_2_4_5_ok⟩,
    ⟨_, x3d_0_2_4_6_ok⟩,
    ⟨_, x3d_0_2_4_7_ok⟩,
    ⟨_, x3d_0_2_5_0_ok⟩,
    ⟨_, x3d_0_2_5_1_ok⟩,
    ⟨_, x3d_0_2_5_2_ok⟩,
    ⟨_, x3d_0_2_5_3_ok⟩,
    ⟨_, x3d_0_2_5_4_ok⟩,
    ⟨_, x3d_0_2_5_5_ok⟩,
    ⟨_, x3d_0_2_5_6_ok⟩,
    ⟨_, x3d_0_2_5_7_ok⟩,
    ⟨_, x3d_0_2_6_0_ok⟩,
    ⟨_, x3d_0_2_6_1_ok⟩,
    ⟨_, x3d_0_2_6_2_ok⟩,
    ⟨_, x3d_0_2_6_3_ok⟩,
    ⟨_, x3d_0_2_6_4_ok⟩,
    ⟨_, x3d_0_2_6_5_ok⟩,
    ⟨_, x3d_0_2_6_6_ok⟩,
    ⟨_, x3d_0_2_6_7_ok⟩,
    ⟨_, x3d_0_2_7_0_ok⟩,
    ⟨_, x3d_0_2_7_1_ok⟩,
    ⟨_, x3d_0_2_7_2_ok⟩,
    ⟨_, x3d_0_2_7_3_ok⟩,
    ⟨_, x3d_0_2_7_4_ok⟩,
    ⟨_, x3d_0_2_7_5_ok⟩,
    ⟨_, x3d_0_2_7_6_ok⟩,
    ⟨_, x3d_0_2_7_7_ok⟩]

theorem t3al_cov_1 (dq : Fin 3 → Bool) : ∃ recs : List XRec,
    (recs.all checkX && t3Aln recs t3exc 1 dq) = true := by
  have hdq := mem_codes3 dq
  simp only [codes3, List.mem_cons, List.not_mem_nil, or_false] at hdq
  rcases hdq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨_, x3a_1_0_ok⟩, ⟨_, x3a_1_1_ok⟩, ⟨_, x3a_1_2_ok⟩, ⟨_, x3a_1_3_ok⟩, ⟨_, x3a_1_4_ok⟩, ⟨_, x3a_1_5_ok⟩, ⟨_, x3a_1_6_ok⟩, ⟨_, x3a_1_7_ok⟩]

theorem t3ad_cov_1_0 (dq d2 : Fin 3 → Bool) : ∃ recs : List XRec,
    (recs.all checkX && t3Adp recs t3exc 1 0 dq d2) = true := by
  have hdq := mem_codes3 dq
  have hd2 := mem_codes3 d2
  simp only [codes3, List.mem_cons, List.not_mem_nil, or_false] at hdq hd2
  rcases hdq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hd2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨_, x3d_1_0_0_0_ok⟩,
    ⟨_, x3d_1_0_0_1_ok⟩,
    ⟨_, x3d_1_0_0_2_ok⟩,
    ⟨_, x3d_1_0_0_3_ok⟩,
    ⟨_, x3d_1_0_0_4_ok⟩,
    ⟨_, x3d_1_0_0_5_ok⟩,
    ⟨_, x3d_1_0_0_6_ok⟩,
    ⟨_, x3d_1_0_0_7_ok⟩,
    ⟨_, x3d_1_0_1_0_ok⟩,
    ⟨_, x3d_1_0_1_1_ok⟩,
    ⟨_, x3d_1_0_1_2_ok⟩,
    ⟨_, x3d_1_0_1_3_ok⟩,
    ⟨_, x3d_1_0_1_4_ok⟩,
    ⟨_, x3d_1_0_1_5_ok⟩,
    ⟨_, x3d_1_0_1_6_ok⟩,
    ⟨_, x3d_1_0_1_7_ok⟩,
    ⟨_, x3d_1_0_2_0_ok⟩,
    ⟨_, x3d_1_0_2_1_ok⟩,
    ⟨_, x3d_1_0_2_2_ok⟩,
    ⟨_, x3d_1_0_2_3_ok⟩,
    ⟨_, x3d_1_0_2_4_ok⟩,
    ⟨_, x3d_1_0_2_5_ok⟩,
    ⟨_, x3d_1_0_2_6_ok⟩,
    ⟨_, x3d_1_0_2_7_ok⟩,
    ⟨_, x3d_1_0_3_0_ok⟩,
    ⟨_, x3d_1_0_3_1_ok⟩,
    ⟨_, x3d_1_0_3_2_ok⟩,
    ⟨_, x3d_1_0_3_3_ok⟩,
    ⟨_, x3d_1_0_3_4_ok⟩,
    ⟨_, x3d_1_0_3_5_ok⟩,
    ⟨_, x3d_1_0_3_6_ok⟩,
    ⟨_, x3d_1_0_3_7_ok⟩,
    ⟨_, x3d_1_0_4_0_ok⟩,
    ⟨_, x3d_1_0_4_1_ok⟩,
    ⟨_, x3d_1_0_4_2_ok⟩,
    ⟨_, x3d_1_0_4_3_ok⟩,
    ⟨_, x3d_1_0_4_4_ok⟩,
    ⟨_, x3d_1_0_4_5_ok⟩,
    ⟨_, x3d_1_0_4_6_ok⟩,
    ⟨_, x3d_1_0_4_7_ok⟩,
    ⟨_, x3d_1_0_5_0_ok⟩,
    ⟨_, x3d_1_0_5_1_ok⟩,
    ⟨_, x3d_1_0_5_2_ok⟩,
    ⟨_, x3d_1_0_5_3_ok⟩,
    ⟨_, x3d_1_0_5_4_ok⟩,
    ⟨_, x3d_1_0_5_5_ok⟩,
    ⟨_, x3d_1_0_5_6_ok⟩,
    ⟨_, x3d_1_0_5_7_ok⟩,
    ⟨_, x3d_1_0_6_0_ok⟩,
    ⟨_, x3d_1_0_6_1_ok⟩,
    ⟨_, x3d_1_0_6_2_ok⟩,
    ⟨_, x3d_1_0_6_3_ok⟩,
    ⟨_, x3d_1_0_6_4_ok⟩,
    ⟨_, x3d_1_0_6_5_ok⟩,
    ⟨_, x3d_1_0_6_6_ok⟩,
    ⟨_, x3d_1_0_6_7_ok⟩,
    ⟨_, x3d_1_0_7_0_ok⟩,
    ⟨_, x3d_1_0_7_1_ok⟩,
    ⟨_, x3d_1_0_7_2_ok⟩,
    ⟨_, x3d_1_0_7_3_ok⟩,
    ⟨_, x3d_1_0_7_4_ok⟩,
    ⟨_, x3d_1_0_7_5_ok⟩,
    ⟨_, x3d_1_0_7_6_ok⟩,
    ⟨_, x3d_1_0_7_7_ok⟩]

theorem t3ad_cov_1_2 (dq d2 : Fin 3 → Bool) : ∃ recs : List XRec,
    (recs.all checkX && t3Adp recs t3exc 1 2 dq d2) = true := by
  have hdq := mem_codes3 dq
  have hd2 := mem_codes3 d2
  simp only [codes3, List.mem_cons, List.not_mem_nil, or_false] at hdq hd2
  rcases hdq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hd2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨_, x3d_1_2_0_0_ok⟩,
    ⟨_, x3d_1_2_0_1_ok⟩,
    ⟨_, x3d_1_2_0_2_ok⟩,
    ⟨_, x3d_1_2_0_3_ok⟩,
    ⟨_, x3d_1_2_0_4_ok⟩,
    ⟨_, x3d_1_2_0_5_ok⟩,
    ⟨_, x3d_1_2_0_6_ok⟩,
    ⟨_, x3d_1_2_0_7_ok⟩,
    ⟨_, x3d_1_2_1_0_ok⟩,
    ⟨_, x3d_1_2_1_1_ok⟩,
    ⟨_, x3d_1_2_1_2_ok⟩,
    ⟨_, x3d_1_2_1_3_ok⟩,
    ⟨_, x3d_1_2_1_4_ok⟩,
    ⟨_, x3d_1_2_1_5_ok⟩,
    ⟨_, x3d_1_2_1_6_ok⟩,
    ⟨_, x3d_1_2_1_7_ok⟩,
    ⟨_, x3d_1_2_2_0_ok⟩,
    ⟨_, x3d_1_2_2_1_ok⟩,
    ⟨_, x3d_1_2_2_2_ok⟩,
    ⟨_, x3d_1_2_2_3_ok⟩,
    ⟨_, x3d_1_2_2_4_ok⟩,
    ⟨_, x3d_1_2_2_5_ok⟩,
    ⟨_, x3d_1_2_2_6_ok⟩,
    ⟨_, x3d_1_2_2_7_ok⟩,
    ⟨_, x3d_1_2_3_0_ok⟩,
    ⟨_, x3d_1_2_3_1_ok⟩,
    ⟨_, x3d_1_2_3_2_ok⟩,
    ⟨_, x3d_1_2_3_3_ok⟩,
    ⟨_, x3d_1_2_3_4_ok⟩,
    ⟨_, x3d_1_2_3_5_ok⟩,
    ⟨_, x3d_1_2_3_6_ok⟩,
    ⟨_, x3d_1_2_3_7_ok⟩,
    ⟨_, x3d_1_2_4_0_ok⟩,
    ⟨_, x3d_1_2_4_1_ok⟩,
    ⟨_, x3d_1_2_4_2_ok⟩,
    ⟨_, x3d_1_2_4_3_ok⟩,
    ⟨_, x3d_1_2_4_4_ok⟩,
    ⟨_, x3d_1_2_4_5_ok⟩,
    ⟨_, x3d_1_2_4_6_ok⟩,
    ⟨_, x3d_1_2_4_7_ok⟩,
    ⟨_, x3d_1_2_5_0_ok⟩,
    ⟨_, x3d_1_2_5_1_ok⟩,
    ⟨_, x3d_1_2_5_2_ok⟩,
    ⟨_, x3d_1_2_5_3_ok⟩,
    ⟨_, x3d_1_2_5_4_ok⟩,
    ⟨_, x3d_1_2_5_5_ok⟩,
    ⟨_, x3d_1_2_5_6_ok⟩,
    ⟨_, x3d_1_2_5_7_ok⟩,
    ⟨_, x3d_1_2_6_0_ok⟩,
    ⟨_, x3d_1_2_6_1_ok⟩,
    ⟨_, x3d_1_2_6_2_ok⟩,
    ⟨_, x3d_1_2_6_3_ok⟩,
    ⟨_, x3d_1_2_6_4_ok⟩,
    ⟨_, x3d_1_2_6_5_ok⟩,
    ⟨_, x3d_1_2_6_6_ok⟩,
    ⟨_, x3d_1_2_6_7_ok⟩,
    ⟨_, x3d_1_2_7_0_ok⟩,
    ⟨_, x3d_1_2_7_1_ok⟩,
    ⟨_, x3d_1_2_7_2_ok⟩,
    ⟨_, x3d_1_2_7_3_ok⟩,
    ⟨_, x3d_1_2_7_4_ok⟩,
    ⟨_, x3d_1_2_7_5_ok⟩,
    ⟨_, x3d_1_2_7_6_ok⟩,
    ⟨_, x3d_1_2_7_7_ok⟩]

theorem t3al_cov_2 (dq : Fin 3 → Bool) : ∃ recs : List XRec,
    (recs.all checkX && t3Aln recs t3exc 2 dq) = true := by
  have hdq := mem_codes3 dq
  simp only [codes3, List.mem_cons, List.not_mem_nil, or_false] at hdq
  rcases hdq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨_, x3a_2_0_ok⟩, ⟨_, x3a_2_1_ok⟩, ⟨_, x3a_2_2_ok⟩, ⟨_, x3a_2_3_ok⟩, ⟨_, x3a_2_4_ok⟩, ⟨_, x3a_2_5_ok⟩, ⟨_, x3a_2_6_ok⟩, ⟨_, x3a_2_7_ok⟩]

theorem t3ad_cov_2_0 (dq d2 : Fin 3 → Bool) : ∃ recs : List XRec,
    (recs.all checkX && t3Adp recs t3exc 2 0 dq d2) = true := by
  have hdq := mem_codes3 dq
  have hd2 := mem_codes3 d2
  simp only [codes3, List.mem_cons, List.not_mem_nil, or_false] at hdq hd2
  rcases hdq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hd2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨_, x3d_2_0_0_0_ok⟩,
    ⟨_, x3d_2_0_0_1_ok⟩,
    ⟨_, x3d_2_0_0_2_ok⟩,
    ⟨_, x3d_2_0_0_3_ok⟩,
    ⟨_, x3d_2_0_0_4_ok⟩,
    ⟨_, x3d_2_0_0_5_ok⟩,
    ⟨_, x3d_2_0_0_6_ok⟩,
    ⟨_, x3d_2_0_0_7_ok⟩,
    ⟨_, x3d_2_0_1_0_ok⟩,
    ⟨_, x3d_2_0_1_1_ok⟩,
    ⟨_, x3d_2_0_1_2_ok⟩,
    ⟨_, x3d_2_0_1_3_ok⟩,
    ⟨_, x3d_2_0_1_4_ok⟩,
    ⟨_, x3d_2_0_1_5_ok⟩,
    ⟨_, x3d_2_0_1_6_ok⟩,
    ⟨_, x3d_2_0_1_7_ok⟩,
    ⟨_, x3d_2_0_2_0_ok⟩,
    ⟨_, x3d_2_0_2_1_ok⟩,
    ⟨_, x3d_2_0_2_2_ok⟩,
    ⟨_, x3d_2_0_2_3_ok⟩,
    ⟨_, x3d_2_0_2_4_ok⟩,
    ⟨_, x3d_2_0_2_5_ok⟩,
    ⟨_, x3d_2_0_2_6_ok⟩,
    ⟨_, x3d_2_0_2_7_ok⟩,
    ⟨_, x3d_2_0_3_0_ok⟩,
    ⟨_, x3d_2_0_3_1_ok⟩,
    ⟨_, x3d_2_0_3_2_ok⟩,
    ⟨_, x3d_2_0_3_3_ok⟩,
    ⟨_, x3d_2_0_3_4_ok⟩,
    ⟨_, x3d_2_0_3_5_ok⟩,
    ⟨_, x3d_2_0_3_6_ok⟩,
    ⟨_, x3d_2_0_3_7_ok⟩,
    ⟨_, x3d_2_0_4_0_ok⟩,
    ⟨_, x3d_2_0_4_1_ok⟩,
    ⟨_, x3d_2_0_4_2_ok⟩,
    ⟨_, x3d_2_0_4_3_ok⟩,
    ⟨_, x3d_2_0_4_4_ok⟩,
    ⟨_, x3d_2_0_4_5_ok⟩,
    ⟨_, x3d_2_0_4_6_ok⟩,
    ⟨_, x3d_2_0_4_7_ok⟩,
    ⟨_, x3d_2_0_5_0_ok⟩,
    ⟨_, x3d_2_0_5_1_ok⟩,
    ⟨_, x3d_2_0_5_2_ok⟩,
    ⟨_, x3d_2_0_5_3_ok⟩,
    ⟨_, x3d_2_0_5_4_ok⟩,
    ⟨_, x3d_2_0_5_5_ok⟩,
    ⟨_, x3d_2_0_5_6_ok⟩,
    ⟨_, x3d_2_0_5_7_ok⟩,
    ⟨_, x3d_2_0_6_0_ok⟩,
    ⟨_, x3d_2_0_6_1_ok⟩,
    ⟨_, x3d_2_0_6_2_ok⟩,
    ⟨_, x3d_2_0_6_3_ok⟩,
    ⟨_, x3d_2_0_6_4_ok⟩,
    ⟨_, x3d_2_0_6_5_ok⟩,
    ⟨_, x3d_2_0_6_6_ok⟩,
    ⟨_, x3d_2_0_6_7_ok⟩,
    ⟨_, x3d_2_0_7_0_ok⟩,
    ⟨_, x3d_2_0_7_1_ok⟩,
    ⟨_, x3d_2_0_7_2_ok⟩,
    ⟨_, x3d_2_0_7_3_ok⟩,
    ⟨_, x3d_2_0_7_4_ok⟩,
    ⟨_, x3d_2_0_7_5_ok⟩,
    ⟨_, x3d_2_0_7_6_ok⟩,
    ⟨_, x3d_2_0_7_7_ok⟩]

theorem t3ad_cov_2_1 (dq d2 : Fin 3 → Bool) : ∃ recs : List XRec,
    (recs.all checkX && t3Adp recs t3exc 2 1 dq d2) = true := by
  have hdq := mem_codes3 dq
  have hd2 := mem_codes3 d2
  simp only [codes3, List.mem_cons, List.not_mem_nil, or_false] at hdq hd2
  rcases hdq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hd2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨_, x3d_2_1_0_0_ok⟩,
    ⟨_, x3d_2_1_0_1_ok⟩,
    ⟨_, x3d_2_1_0_2_ok⟩,
    ⟨_, x3d_2_1_0_3_ok⟩,
    ⟨_, x3d_2_1_0_4_ok⟩,
    ⟨_, x3d_2_1_0_5_ok⟩,
    ⟨_, x3d_2_1_0_6_ok⟩,
    ⟨_, x3d_2_1_0_7_ok⟩,
    ⟨_, x3d_2_1_1_0_ok⟩,
    ⟨_, x3d_2_1_1_1_ok⟩,
    ⟨_, x3d_2_1_1_2_ok⟩,
    ⟨_, x3d_2_1_1_3_ok⟩,
    ⟨_, x3d_2_1_1_4_ok⟩,
    ⟨_, x3d_2_1_1_5_ok⟩,
    ⟨_, x3d_2_1_1_6_ok⟩,
    ⟨_, x3d_2_1_1_7_ok⟩,
    ⟨_, x3d_2_1_2_0_ok⟩,
    ⟨_, x3d_2_1_2_1_ok⟩,
    ⟨_, x3d_2_1_2_2_ok⟩,
    ⟨_, x3d_2_1_2_3_ok⟩,
    ⟨_, x3d_2_1_2_4_ok⟩,
    ⟨_, x3d_2_1_2_5_ok⟩,
    ⟨_, x3d_2_1_2_6_ok⟩,
    ⟨_, x3d_2_1_2_7_ok⟩,
    ⟨_, x3d_2_1_3_0_ok⟩,
    ⟨_, x3d_2_1_3_1_ok⟩,
    ⟨_, x3d_2_1_3_2_ok⟩,
    ⟨_, x3d_2_1_3_3_ok⟩,
    ⟨_, x3d_2_1_3_4_ok⟩,
    ⟨_, x3d_2_1_3_5_ok⟩,
    ⟨_, x3d_2_1_3_6_ok⟩,
    ⟨_, x3d_2_1_3_7_ok⟩,
    ⟨_, x3d_2_1_4_0_ok⟩,
    ⟨_, x3d_2_1_4_1_ok⟩,
    ⟨_, x3d_2_1_4_2_ok⟩,
    ⟨_, x3d_2_1_4_3_ok⟩,
    ⟨_, x3d_2_1_4_4_ok⟩,
    ⟨_, x3d_2_1_4_5_ok⟩,
    ⟨_, x3d_2_1_4_6_ok⟩,
    ⟨_, x3d_2_1_4_7_ok⟩,
    ⟨_, x3d_2_1_5_0_ok⟩,
    ⟨_, x3d_2_1_5_1_ok⟩,
    ⟨_, x3d_2_1_5_2_ok⟩,
    ⟨_, x3d_2_1_5_3_ok⟩,
    ⟨_, x3d_2_1_5_4_ok⟩,
    ⟨_, x3d_2_1_5_5_ok⟩,
    ⟨_, x3d_2_1_5_6_ok⟩,
    ⟨_, x3d_2_1_5_7_ok⟩,
    ⟨_, x3d_2_1_6_0_ok⟩,
    ⟨_, x3d_2_1_6_1_ok⟩,
    ⟨_, x3d_2_1_6_2_ok⟩,
    ⟨_, x3d_2_1_6_3_ok⟩,
    ⟨_, x3d_2_1_6_4_ok⟩,
    ⟨_, x3d_2_1_6_5_ok⟩,
    ⟨_, x3d_2_1_6_6_ok⟩,
    ⟨_, x3d_2_1_6_7_ok⟩,
    ⟨_, x3d_2_1_7_0_ok⟩,
    ⟨_, x3d_2_1_7_1_ok⟩,
    ⟨_, x3d_2_1_7_2_ok⟩,
    ⟨_, x3d_2_1_7_3_ok⟩,
    ⟨_, x3d_2_1_7_4_ok⟩,
    ⟨_, x3d_2_1_7_5_ok⟩,
    ⟨_, x3d_2_1_7_6_ok⟩,
    ⟨_, x3d_2_1_7_7_ok⟩]

/-- **The records of W_1L.** -/
theorem h1_cov : ∃ recs : List XRec, (recs.all checkX && h1Slice recs) = true := ⟨_, h1_ok⟩

/-- **The aligned checks of T2.** -/
theorem t2al_cov (p : Fin 3) (da db : Fin 3 → Bool) : ∃ recs : List XRec,
    (recs.all checkX && t2Aln recs t2exc p da db) = true := by
  fin_cases p
  exacts [t2al_cov_0 da db, t2al_cov_1 da db, t2al_cov_2 da db]

/-- **The W-frame checks of T2.** -/
theorem t2ad_cov (p : Fin 3) (da db : Fin 3 → Bool) : ∃ recs : List XRec,
    (recs.all checkX && t2Adp recs t2exc p da db) = true := by
  fin_cases p
  exacts [t2ad_cov_0 da db, t2ad_cov_1 da db, t2ad_cov_2 da db]

/-- **The aligned checks of T3.** -/
theorem t3al_cov (q : Fin 3) (dq : Fin 3 → Bool) : ∃ recs : List XRec,
    (recs.all checkX && t3Aln recs t3exc q dq) = true := by
  fin_cases q
  exacts [t3al_cov_0 dq, t3al_cov_1 dq, t3al_cov_2 dq]

/-- **The W-frame checks of T3.** -/
theorem t3ad_cov (q j1 : Fin 3) (dq d2 : Fin 3 → Bool) (h : j1 ≠ q) : ∃ recs : List XRec,
    (recs.all checkX && t3Adp recs t3exc q j1 dq d2) = true := by
  fin_cases q <;> fin_cases j1
  exacts [absurd rfl h, t3ad_cov_0_1 dq d2, t3ad_cov_0_2 dq d2, t3ad_cov_1_0 dq d2, absurd rfl h,
    t3ad_cov_1_2 dq d2, t3ad_cov_2_0 dq d2, t3ad_cov_2_1 dq d2, absurd rfl h]

end Outerplanar.Full
