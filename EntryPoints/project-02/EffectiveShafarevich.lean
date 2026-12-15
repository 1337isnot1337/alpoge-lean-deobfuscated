import Statements.EffectiveShafarevichDefinitions
import P.Curves.S.ShafarevichFinalCorollaries

/-!
The proof transfers an imported small-model theorem through the equivalence with the
public effective Shafarevich statement. For a curve of genus g at least two with good
reduction outside S, it gives a plane model of degree at most 8g − 8 with coefficient
height bounded by the prescribed Ackermann factor times the conductor size.

Source · project-02 · Statements.EffectiveShafarevichProved · lines 1–4
-/

namespace ReadingEdition.EffectiveShafarevichAdapter

open ShafarevichBridge renaming
  iff → effectiveShafarevichIffImported
open ArithmeticCore.SmoothCurveData (importedSmallModelProof)

-- Use the reverse implication of the established equivalence to obtain the public plane
-- model bound.
theorem EffectiveShafarevichProof.proveEffectiveShafarevich : EffectiveShafarevich.Statement := effectiveShafarevichIffImported.2 importedSmallModelProof

end ReadingEdition.EffectiveShafarevichAdapter
