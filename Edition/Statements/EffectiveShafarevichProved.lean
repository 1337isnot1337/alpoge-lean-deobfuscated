/- Reading edition
The proof transfers an imported small-model theorem through the equivalence with the
public effective Shafarevich statement. For a curve of genus g at least two with good
reduction outside S, it gives a plane model of degree at most 8g − 8 with coefficient
height bounded by the prescribed Ackermann factor times the conductor size.
-/

import Statements.EffectiveShafarevichDefinitions
import P.Curves.S.ShafarevichFinalCorollaries

theorem EffectiveShafarevichProof.published_result : EffectiveShafarevich.Statement := ShafarevichBridge.iff.2 _root_.ArithmeticCore.SmoothCurveData.importedSmallModelProof
