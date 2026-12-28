import Outerplanar.Statements
import Outerplanar.LongFace
import Outerplanar.HexWalks
import Outerplanar.TransportFace
import Outerplanar.TagBuilt
import Outerplanar.NumTags
import Outerplanar.SixEvenBuild
import Outerplanar.Full
import Outerplanar.FourBlocks
import Outerplanar.Blocks
import Outerplanar.CliqueAll
import Outerplanar.Minor.Induction
import Outerplanar.Minor.BlockBuild
import Outerplanar.Wecc.Main
import Outerplanar.Wecc.StripBoundary
import Outerplanar.Wecc.ThetaMain
import Outerplanar.Wecc.CaseTwo
import Outerplanar.Wecc.K33
import Outerplanar.Wecc.TriConeMain
import Outerplanar.Wecc.WheelSpokeMain
import Outerplanar.Wecc.WheelUncond
import Outerplanar.Wecc.WheelFive
import Outerplanar.Minor.ECCObstruction
import Outerplanar.Wecc.Calibration
import Outerplanar.Wecc.Dichotomy.Conditional
import Outerplanar.Wecc.Dichotomy.Cavity
import Outerplanar.Wecc.Dichotomy.Decomp.Main
import Outerplanar.Wecc.Dichotomy.Main
import Outerplanar.Wecc.Dichotomy.Topological
import Outerplanar.Wecc.Dichotomy.Top.TopMinor
import Outerplanar.Wecc.Dichotomy.Top.Lower
import Outerplanar.Wecc.Dichotomy.Top.Ordered
import Outerplanar.Wecc.Dichotomy.Top.Quadratic
import Outerplanar.Wecc.Dichotomy.Top.LongWalks
import Outerplanar.Wecc.Dichotomy.Top.MeanBalance
import Outerplanar.Wecc.Dichotomy.Top.Minor
import Outerplanar.Wecc.Dichotomy.Top.Linear
import Outerplanar.Wecc.Dichotomy.Top.Sharp
import Outerplanar.Wecc.Dichotomy.PairBudget
import Outerplanar.Wecc.SeriesParallel.Budget
import Outerplanar.Wecc.VertexRemoval.Isolated
import Outerplanar.Wecc.VertexRemoval.Seven
import Outerplanar.Wecc.VertexRemoval.Six
import Outerplanar.Wecc.VertexRemoval.K24.Theorem

/-! `Outerplanar.Wecc.WheelSmall` (wheels with strips at every `k ≥ 5`) is not imported here: it rests
on the kernel-checked certificates of `Wecc/P1Cert/`, 147 modules that take about 1.5 hours to build.
Build it with `lake build Outerplanar.Wecc.WheelSmall`. -/
