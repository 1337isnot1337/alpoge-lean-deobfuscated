/- Reading edition
Combines the base input, its derived bound and the companion estimate to establish the
scheme inequality component.
-/

import P.SurfaceInequalities.S.SchemeSettingAndBmyInputs
import P.SurfaceInequalities.B.BmySchemeInequalityAssembly

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2

theorem importedFibreIdentitiesProof : FibreIdentities2 := bmy_inequality_of_estimates scheme_base_of_smooth_curve_inputs (node_identities scheme_base_of_smooth_curve_inputs) node_chart_criterion_proof

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
