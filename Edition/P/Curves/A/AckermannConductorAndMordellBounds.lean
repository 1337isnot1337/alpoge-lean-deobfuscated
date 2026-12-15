/- Reading edition
Instantiates the conductor height bound and the combined Mordell bound with the explicit
function ack 19 (s + 5), using the previously proved joint input.
-/

import P.Curves.C.ConductorHeightBoundStatement
import P.Curves.A.AckermannJointInputInstance

namespace ArithmeticCore.SmoothCurveData

theorem importedSharpMordellExplicitAckermann : SharpMordellExplicit2 fun s => ack 19 (s + 5) := conductor_height_bound_of_joint_input importedDiscMordellWithAckermann

theorem importedSharpMordellAllWithAckermann : EffectiveHeightConductorBound fun s => ack 19 (s + 5) :=
  combined_bound_of_complete_family importedComplete importedWeilOfDiscs importedDiscMordellWithAckermann

end ArithmeticCore.SmoothCurveData
