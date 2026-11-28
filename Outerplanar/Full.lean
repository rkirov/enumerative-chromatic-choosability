/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.Defs
import Outerplanar.Full.Vertex
import Outerplanar.Full.Graph
import Outerplanar.Full.Triangle
import Outerplanar.Full.Index
import Outerplanar.Full.Gibbs
import Outerplanar.Full.Weak
import Outerplanar.Full.KPath
import Outerplanar.Full.Sq0
import Outerplanar.Full.SqLoaded
import Outerplanar.Full.SqXClosed
import Outerplanar.Full.LongClosed
import Outerplanar.Full.LongM10a
import Outerplanar.Full.LongEven
import Outerplanar.Full.LongOneS
import Outerplanar.Full.Axioms

/-!
# Full outerplanar 3-ECC via the four-state edge automaton

The formalization of the proof of agy (2026-11-28 interactive session) in
`ai_research_notes/OUTERPLANAR_FULL_3ECC_2026-11-28.md`; plan in
`ai_research_notes/OUTERPLANAR_FULL_3ECC_LEAN_PLAN_2026-11-28.md`. Imported by
`Outerplanar.lean`. The headline is unconditional: **`ecc_three_of_blocks_full`** (every graph with a
block decomposition is 3-ECC) and **`ecc_three_of_isDissection_full`** (every polygon dissection is
3-ECC), in `Outerplanar/Full/LongOneS.lean`; axioms checked in `Outerplanar/Full/Axioms.lean`.

* `Outerplanar/Full/Defs.lean` — the states D1, DX, S(B), the abstract W (`WeakSpec`), `M_step`,
  the class system `autoSys`;
* `Outerplanar/Full/Vertex.lean` — component C7 (cut vertices) and the root check;
* `Outerplanar/Full/Graph.lean` — `ecc_three_of_blocks_auto`: the face closure gives 3-ECC;
* `Outerplanar/Full/Triangle.lean` — component C1 (triangles), given the step out of W;
* `Outerplanar/Full/Index.lean` — the states in index form and the lift lemmas (M2);
* `Outerplanar/Full/Gibbs.lean` — soundness of integer Gibbs certificates;
* `Outerplanar/Full/WeakDefs.lean`, `WeakData.lean`, `Weak.lean` — the concrete W and
  `wSq_spec : WeakSpec WSq` (M3);
* `Outerplanar/Full/KPath.lean` — paths dominate powers of `K`, Lemma A1(2), component C8.1 (M4);
* `Outerplanar/Full/Sq0Defs.lean`, `Sq0Data0.lean`, `Sq0Data1.lean`, `Sq0.lean` — component C2,
  `sq0_closed` (M5);
* `Outerplanar/Full/SqGDefs.lean`, `SqGSound.lean`, `SqGFace.lean`, `SqData/*.lean`,
  `SqGCover.lean`, `SqLoaded.lean` — Gibbs records for squares with loaded sides and components
  C3–C5: `sq1_closed`, `sq2_bound`/`sq2_closed`, `sq3_bound`/`sq3_closed` (M6);
* `Outerplanar/Full/SqXDefs.lean`, `SqXSound.lean`, `SqXFrame.lean`, `SqXFace.lean`, `SqXIdx.lean`,
  `SqXW.lean` — composite (2-face) records for the steps out of W: side kinds, checker, soundness
  (`checkX_sound`), frames (`tri_frame`, `sq_frame`, `sqW_frames`), the W_1L bound (`WSq.frame2`);
* `Outerplanar/Full/SqXT1Defs.lean`, `SqXData/T1_*.lean`, `SqXT1.lean` — component C6-T1:
  `triWeakStep : TriWeakStep WSq`, `tri_closed_wsq` (M7);
* `Outerplanar/Full/SqXT23Defs.lean`, `SqXT23.lean`, `SqXData/{H1,Exc,T2A_*,T2D_*,T3A_*,T3D_*}.lean`,
  `SqXT23Cov.lean` — components C6-T2/T3: `sqT2_close`, `sqT3_close` (M7);
* `Outerplanar/Full/SqXClosed.lean` — **`sq_closed`** and `autoClosed_le_two`: the closure on all
  triangles and squares (M7);
* `Outerplanar/Full/LongPath.lean` — the path `K^p · W · K^q` (`path_w`), capacity (`cap_ds`), the
  tail bounds (`tail_col`, `tail_row`, `tail_arith`) (M8);
* `Outerplanar/Full/WVertDefs.lean`, `WVertData.lean`, `WVert.lean` — the vertex marginal `20/9`
  of W at both ends (`WSq.vert20`, `WSq.colVert20`) (M8);
* `Outerplanar/Full/LongTail.lean` — component C9, the analytic tail (`c9_tail`) (M8);
* `Outerplanar/Full/LongWDefs.lean`, `LongWSound.lean`, `LongWFace.lean`, `LongWData/*.lean`,
  `LongWCov.lean`, `LongW.lean` — component C9, the small pairs (`c9_small`, `c9_cover`) and
  **`c9_closed`** (M8);
* `Outerplanar/Full/LongClosed.lean` — the long-face split: C8.1 and C9 proved, C8.2/C8.3 as the
  hypotheses `LongEven0Hyp`, `LongM10aHyp` (`LongLoaded2Hyp ∧ LongOddOneSHyp`), `LongEvenOneSHyp`;
  **`autoClosed_wsq`** and **`ecc_three_of_blocks_long`** (M8);
* `Outerplanar/Full/LongM10a.lean` — C8.3 with two loaded sides, or one S(3) side on an odd face, by
  rescaling to the hexagon closures: **`longM10a : LongM10aHyp`** (M10a);
* `Outerplanar/Full/LongEvenDefs.lean`, `LongEvenData0.lean`, `LongEvenData1.lean`,
  `LongEvenCov.lean`, `LongEvenAlg.lean`, `LongEven.lean` — C8.2, even faces with D1/DX sides: the
  DX branch (`evenDX_dom`), the structure lemma and the data-free check F9 (`slice82_ok`,
  `verdict82_sound`), **`longEven0 : LongEven0Hyp`**, and **`ecc_three_of_blocks_m10b`** (M9);
* `Outerplanar/Full/LongOneSPath.lean`, `LongOneSDefs.lean`, `LongOneSData0.lean`–`LongOneSData3.lean`,
  `LongOneSCap.lean`, `LongOneSShape.lean`, `LongOneS.lean` — C8.3 with one S(3) side on an even
  face: the `⅔`-boost path (`path_w23`), capacities (`Cap6`, `cap6_ds`, `Cap6.add`), the 240 base
  certificates and the shape induction (`shape_cap`), the (A)/(B) case split (R14/R15 blueprint):
  **`longEvenOneS : LongEvenOneSHyp`**, **`ecc_three_of_blocks_full`**,
  **`ecc_three_of_isDissection_full`** (M10b);
* `Outerplanar/Full/Axioms.lean` — `#print axioms` of the headline theorems.

`Outerplanar/Full/GibbsProbe.lean` (a kernel-cost measurement on sixty of agy's integer Gibbs
certificates) is deliberately not imported.
-/
