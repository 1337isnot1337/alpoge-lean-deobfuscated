/- Reading edition
Combines previously established inputs on good reduction, torsion generation, Jacobian
transformation, uniform degree bounds, p-bases and Galois lifts to prove a conjunction of
ten downstream statements used in the main argument.
-/

import P.PureShimura.P.ProductControlAndDerivationLifting
import P.PureShimura.G.GoodPrimeEventualityAndCongruenceDegrees

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.ModPFrobenius.P


theorem expTower (inducedMap : GoodReductionBound2) (binaryEncode : totalVGram) (ge : PrimeToPTorsionGeneration) (ja : existsUnitJacobianMinor) (le : uniformGeneralTypeBound) (pb : p_basis_of_dual_derivations) (hProd5 : GaloisEquivThetaRatios) :
    GoodPointStatement ∧ HolomorphicCoordinateHeightComparison ∧ correspondence_integrality_and_places ∧ GramDeterminantAndGenerationBounds ∧ ValuationLowerBound2 ∧ exists_dual_derivation_frame ∧ ExistsIntegralTransfer ∧ TranscendenceStatement ∧ frobenius_product_commutes_and_bounds ∧ RetractionForLocalCharts :=
  have a := inj ge
  have b := generatorInAdjoin inducedMap binaryEncode ge ja le
  have c := derivations_of_jacobian_and_pbasis ja pb
  have d := exists_root_of_pow_eq c pb (columnIntegralityAndRationality_of_inputs c hProd5)
  ⟨a, composeLeft a, b, reg2 binaryEncode le, orbitPoint binaryEncode le b (reg2 binaryEncode le), c, columnIntegralityAndRationality_of_inputs c hProd5, d, derivation_lift_of_inputs a (composeLeft a) c, energy a (composeLeft a) (derivation_lift_of_inputs a (composeLeft a) c) d⟩

end PureShimura2.ModPFrobenius.P
