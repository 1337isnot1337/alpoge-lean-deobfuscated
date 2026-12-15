/- Reading edition
Combines prime selection and projective embedding hypotheses to derive height bounds, a
relative height conductor bound and a root discriminant bound, together with a theta ratio
representation.
-/

import P.AbelianHeights.T.ThetaHeightDiscriminantFromSelectionPart2
import P.AbelianHeights.T.ThetaIdealRationalityAndBaseChange
import P.AbelianHeights.T.ThetaHeightBoundAssembly
import P.AbelianHeights.T.ThetaRealizationAnalyticCompatibility
import P.AbelianHeights.R.RelativeHeightConductorBound
import P.AbelianHeights.D.DiscriminantToHeightBounds
import P.AbelianHeights.R.RootDiscriminantBoundAssemblyPart2
import P.Periods.L.LocalThetaLinearCombinations
import P.Periods.T.ThetaRatioFunctionFieldRepresentation
import P.Periods.T.TorsionFieldDegreeBoundsPart2
import P.Periods.T.TorsionFieldThetaExistence

namespace ArithmeticCore.AbelianHeights2

theorem theta_ratio_representation2 : FunctionsAreThetaRatios :=
  PeriodLatticeRealization.theta_ratio_representation

theorem height_bound_of_embedding (hP : NormalizedRefAfterQuarticExtExists) : formHeightThetaHeightBound :=
  height_bound_of_embedding_and_alg hP level_structure_transfer

theorem combined_bounds_of_selection (hC : ArithmeticCore.UniformSelection.Core.ExistsSelectionBound) (hP : NormalizedRefAfterQuarticExtExists) :
    formHeightDiscriminantBound :=
  formHeight_discriminant_bound_of_theta (theta_height_discr_bound_of_selection hC) (height_bound_of_embedding hP)

theorem derived_bound_of_selection (hC : ArithmeticCore.UniformSelection.Core.ExistsSelectionBound)
    (hP : NormalizedRefAfterQuarticExtExists) : ThetaRealizationHeightBound :=
  theta_realization_height_of_form_bound (combined_bounds_of_selection hC hP)

theorem rel_height_conductor_bound (hC : ArithmeticCore.UniformSelection.Core.ExistsSelectionBound) (hP : NormalizedRefAfterQuarticExtExists) :
    relHeightConductorBound :=
  rel_height_conductor_bound2 (combined_bounds_of_selection hC hP) PeriodLatticeRealization.level_structure_field_bound
    PeriodLatticeRealization.exists_local_theta_linear_combination theta_ratio_representation2
    PeriodLatticeRealization.exists_point_in_open_near

theorem discriminant_bound_of_selection (hC : ArithmeticCore.UniformSelection.Core.ExistsSelectionBound) : thetaModelHeightBound2 :=
  height_bound_of_discriminant_bounds (theta_height_discr_bound_of_selection hC) PeriodLatticeRealization.torsion_field_theta_construction_exists
    root_discriminant_bound

end ArithmeticCore.AbelianHeights2
