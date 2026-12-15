/- Reading edition
Provides every ingredient of the integral orbit structure from its individual proofs and
combines them with arithmetic and height inputs to obtain the effective-to-smooth
transfer.
-/

import P.Varieties.B.BaseImportedModelLaws
import P.Varieties.A.AlgebraicDegreeBoundProof
import P.Varieties.S.SimpleRootLogDerivativeProof
import P.Varieties.L.LinearPositionChoice
import P.Varieties.I.IntegralityOverLocalRingProof
import P.Varieties.R.ResidualJacobianConstruction
import P.Varieties.C.CutOutFromResidualJacobian
import P.Varieties.L.LocalizedPrimeAtPointProof
import P.Varieties.R.ReductionInWeightAssembly
import P.AdditionalResults.O.OrderFromSaturatedDirections
import P.AdditionalResults.B.BoundedMonicGeneratorFromOrder
import P.Varieties.D.DegreeUpgradeAssembly
import P.Varieties.E.EffectiveToSmoothTransfer
import P.Varieties.A.AssemblyOfToolkitStructures
import P.Varieties.R.ResidueLocalFrameConstruction

namespace ProjectiveVarieties2.W

theorem integral_orbit_ingredients_hold : ReductionSteps3 where
  additionLawsExistIff := base_model_laws_hold
  degBound := degree_bound_holds
  directions_computable := jacobianPrimitive_of_imports
  position := linear_position_holds
  blockOfSubmodules := integrality_holds
  baseData5 := residual_jacobian_of_inputs
  orderInput := cut_out_of_residual_jacobian
  cutInput := localized_prime_holds
  cut := cutOutInWeight_of_imports
  order := order_of_directions_included
  generator := consequence_of_directions_and_order
  etaInput := degree_upgrade_of_inputs
  effective_height_results := effective_cases_of_size_bounds

theorem effective_height_results : TransferToSmoothCase :=
  cases_of_input_bound to_combined_input E.arithmetic_toolkit_holds.addClosure integral_orbit_ingredients_hold (E.height_constants_input.conductorInput to_combined_input E.arithmetic_toolkit_holds) (local_frame_of_residue to_combined_input) (E.height_constants_input.valuationInput to_combined_input E.arithmetic_toolkit_holds)

end ProjectiveVarieties2.W
