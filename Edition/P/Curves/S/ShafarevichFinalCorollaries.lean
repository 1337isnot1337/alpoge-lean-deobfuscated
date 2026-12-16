/- Reading edition
Obtains the small-model bound ack 28 (b + 5), Shafarevich finiteness
and the equivalence of the plane genus and smooth model conditions.
-/

import P.Curves.P.PlaneGenusViaSmoothModels
import P.Curves.S.ShafarevichBaseInputProjections

namespace ArithmeticCore.SmoothCurveData
open Effective.EffectivePlaneModels

theorem importedSmallModelProof : SmallModel2 fun b => ack 28 (b + 5) := shafarevich_bound_of_uniform effective_height_results fun _ d two => plane_model_bound_ackermann two d

theorem shafarevich_finiteness_holds : ShafarevichFiniteness := shafarevich_finiteness_of_finite_plane_models effective_height_results finite_plane_model_list

theorem plane_genus_comparison : PlaneGenusModelEquivalence := plane_genus_of_curve_comparison effective_height_results

end ArithmeticCore.SmoothCurveData
