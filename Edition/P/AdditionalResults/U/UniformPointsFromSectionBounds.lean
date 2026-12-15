/- Reading edition
Combines a section hypothesis with a second uniform bounds input to establish the
corresponding statement in the uniform points framework.
-/

import P.UniformPoints.L.LieDomainReductionStatements
import P.UniformPoints.F.FrameEstimatesForTermModels
set_option autoImplicit false
theorem UniformPoints2.ValuationDerivation.V.uniform_points_of_section_bounds (hFrameInput9 : UniformBounds2.jacobianBoundAtAllValuations) (hundred_le_lam : UniformBounds2.boundedCommonFieldExtension) : UniformPoints2.V.boundedTermModelOfMultiplier := fun _ _ _ _ _ _ _ _ _ _ _ _ hCoordForm _ _ z _ hRelMass _ hRest gt h => UniformPoints2.ValuationDerivation.V.exists_term_model_of_multiplier hFrameInput9 hundred_le_lam hCoordForm z hRelMass hRest gt h
