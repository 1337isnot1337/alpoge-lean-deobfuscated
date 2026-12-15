/- Reading edition
Combines rational place facts, derivation results, regular system elimination, and growth
estimates to construct the prerequisites for counting.
-/

import P.Vojta.Q.QuantitativeAtlasInputAssembly
import P.Arithmetic.S.SharpInequalityAllDegreesAssemblyPart2
import P.Vojta.R.RationalPlacesProductFormulaFacts
import P.Vojta.A.AdelicShortVectorDichotomyProof
import P.Vojta.S.SymplecticDecompositionOfDerivations
import P.Vojta.I.IntegerBasisFromDualLowerBound
import P.Vojta.L.LocallyIntegralBasisForPrimeMatrices
import P.Vojta.A.AssembledLogJacobianBounds
import P.Vojta.D.DerivationLiftToAlgebraicClosure
import P.Vojta.R.RegularSystemFreeVariableElimination

namespace ArithmeticCore.V.AtlasAssembly
open ArithmeticCore.V.AbcCriteria ArithmeticCore.V.FourPointHypotheses ArithmeticCore.ExtendedVars.PrimeDefects

theorem readCoordinate : CountingPrerequisites :=
  have s := RelativeHeightBounds.point_model_ingredients_of_growth_properties growth_properties_hold3
  { slot_optional_label_card_le := RationalPlaces.place_properties
    short := RationalPlaces.short_vector_dichotomy_holds RationalPlaces.dual_lower_bound_basis_holds RationalPlaces.local_integral_basis_holds
    bracket := RationalPlaces.bracket_pairing_identity
    jacobianMatrix := RationalPlaces.symplectic_decomposition_holds RationalPlaces.bracket_pairing_identity
    hDualDerivations := LogJacobianBounds.finite_dual_derivations_exist
    ext := LogJacobianBounds.derivation_eq_zero_of_basis
    closure := TensorValuationExtension.derivation_lift_to_algebraic_closure
    lift := HeightBounds3.RationalExtensions.regular_system_lift_holds
    cut := HeightBounds3.RationalExtensions.regular_system_variable_elimination
    baseGrowth := growth_properties_hold3
    parameters := fun a => regular_system_elimination_at_level_add_two s a 0
    factor := fun a => s.factor a _ _ (forward_step_projective_level_of_lt (i := 1) (j := 2) s.additionLawsExistIff) (of_forward_step_at_succ_level s a s.root 0)
      (of_forward_step_at_succ_level s a s.height 0)
    torusElement := One.tower_exponent_bound }

end ArithmeticCore.V.AtlasAssembly
