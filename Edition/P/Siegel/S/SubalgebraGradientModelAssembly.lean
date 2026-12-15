/- Reading edition
Assembles previously established facts on the tangent embedding of symmetric matrices into
anticommuting symplectic matrices into a single statement describing gradient models and
slice dimensions.
-/

import Mathlib
import P.Siegel.S.SiegelDomainLieStructureInputs
import P.Siegel.C.ComplexStructureOfSiegelPoints
import P.Siegel.R.RealSpanOfRationalSubspaces
import P.Siegel.C.CayleyChartsOnSiegelSpace
import P.Siegel.C.ComplexStructureMatrixIdentities
import P.Siegel.R.RealSliceParametrization
import P.Siegel.S.SiegelSliceTransport
import P.Siegel.S.SiegelHodgeMetricPositivity
import P.Siegel.S.SiegelSliceDimensionCount
set_option autoImplicit false

namespace Siegel2

theorem subalgebra_gradient_models : TangentSymplecticCorrespondence := by
  intro g τ₀ h
  refine ⟨fun s hs => ⟨RealSliceParametrization.realSlice_isInfSymplectic h hs, RealSliceParametrization.realSliceMatrix_mem_anticommuting h s⟩,
    fun Y hY hS => RealSliceParametrization.existsUnique_realSlice_preimage h hY hS, fun s hs => ⟨SliceTransport.witness_slice_conjugation h hs,
      HodgeMetricPositivity.hodge_metric_correction_posDef h hs⟩, fun 𝔩 hLMem => SliceDimension.slice_characterization_and_dimension 𝔩 hLMem ?_⟩
  intro Y hY hS
  exact (RealSliceParametrization.existsUnique_realSlice_preimage h hY hS).exists

end Siegel2
