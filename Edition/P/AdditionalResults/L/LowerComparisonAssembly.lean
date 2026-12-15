/- Reading edition
Combines frame coordinates, adapted bases, Jacobian alternatives, étale preservation and
torsion bounds to establish the lower comparison of derivation-controlled submodules under
base change.
-/

import P.AdditionalResults.L.LowerComparisonBaseChange
import P.AdditionalResults.P.PureTranscendentalGeneralTypeDescent
set_option autoImplicit false
namespace UniformBounds2.LowerComparisonBaseChange

theorem lower_comparison_of_hypotheses (left_supplement_of_base : UniformBounds2.AnalyticFrameCoordinates) (dvr_of_transcendence_center : UniformBounds2.adaptedBasisProperties) (coordinate_bound_of_frame : UniformBounds2.jacobianBoundOrAdaptedBasis) (eta : UniformBounds2.derivationPreservationEtaleAdjoin) (derivInput : UniformBounds2.LocalSeparationAndMonogenicity) (toTensor2 : UniformBounds2.BaseChangeProperties2) (fin : UniformBounds2.TaggedSpanBound) : UniformBounds2.CubicResidualBaseChange := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j ge fr σ _ _ z D D' m f f'
  refine reduction_main ?_ fin toTensor2 ge fr f f' left_supplement_of_base dvr_of_transcendence_center coordinate_bound_of_frame eta derivInput
  intro k F L _ _ _ _ _ _ _ _ K _ _ j σ _ _ z t
  exact ⟨fun r => ValuationDescent2.vertexProduct r.1 r.2 t, fun _ _ d d' => ValuationDescent2.composeLeft j t d.dual d'.dual⟩
end UniformBounds2.LowerComparisonBaseChange
