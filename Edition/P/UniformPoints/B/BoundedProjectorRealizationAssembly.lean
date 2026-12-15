/- Reading edition
Combines a base supplement, valuation coordinate properties and a weight zero quotient
hypothesis to obtain bounded projector realization.
-/

import P.UniformPoints.U.UniformFieldBoundStatements
import P.UniformPoints.V.ValuationsOfJacobiansAndDerivations
set_option autoImplicit false

namespace UniformPoints2.JacobianValuationBounds.W

theorem boundedProjectorRealization_holds (left_supplement_of_base : UniformBounds2.AnalyticFrameCoordinates) (dvr_of_transcendence_center : UniformBounds2.adaptedBasisProperties) (shiftDerivation : UniformBounds2.DerivationIntegralityExtends) : UniformPoints2.W.ValuationCancellation := fun _ _ _ _ _ _ fg _ _ _ _ _ δ ⟨_, _, _, d, m⟩ =>
  ⟨fun R a t h x _ => (derivation_mem_and_valuation_le left_supplement_of_base dvr_of_transcendence_center shiftDerivation fg d δ fun j n => (h _ (h _ (a _ (m j n))).2).1).1 R t h x,
    fun β hBetaMem hBetaVal a => (derivation_mem_and_valuation_le left_supplement_of_base dvr_of_transcendence_center shiftDerivation fg d δ fun j n => a _ (m j n)).2 β hBetaMem hBetaVal⟩

end UniformPoints2.JacobianValuationBounds.W
