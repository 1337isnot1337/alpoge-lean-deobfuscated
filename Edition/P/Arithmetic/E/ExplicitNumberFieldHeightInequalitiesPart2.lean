/- Reading edition
Combines the established projective, model, local arithmetic, and tangent reductions to
prove the relative height bounds and extract the explicit number field inequality.
-/

import P.Arithmetic.R.RelativeHeightInequalityAssemblyPart3
import P.Arithmetic.P.PrimeSelectionGrowthEstimatesPart2
import P.Arithmetic.F.ForwardGrowthForArithmeticEstimatesPart2
import P.Arithmetic.G.GrowthStepInequalitiesPart2
import P.Arithmetic.N.NestedPowerBoundArithmeticPart2
import P.Arithmetic.D.DenominatorProductPeriodReductionPart2
import P.Arithmetic.S.ScaledLevelAndRowEstimateAssemblyPart2
import P.Arithmetic.N.NineIterateGrowthEstimatePart3
import P.Arithmetic.L.LaurentFrameHeightHelpersPart2
import P.Arithmetic.L.LocalArithmeticModelChoicePart2
import P.Arithmetic.A.ArithmeticModelEncodingAssemblyPart2
import P.Arithmetic.A.ArithmeticModelGateProofPart2
import P.Arithmetic.F.FinalHeightEstimateReductionPart2
import P.Arithmetic.R.RootLogDerivativeReductionAssemblyPart2
import P.Arithmetic.C.ConjugateCharacteristicPolynomialFactorsPart2
import P.Arithmetic.L.LocalLogFactorBoundProofPart2
import P.Arithmetic.F.FirstOrderTruncationMinorsPart2
import P.Arithmetic.P.PlaceRestrictionLocalDegreesPart2
import P.Arithmetic.R.RamificationDiscriminantEstimatePart2
import P.Arithmetic.C.ComplementaryMinHeightBoundPart2
import P.Arithmetic.B.BoundedIntegralSymbolConstructionPart2
import P.Arithmetic.T.TangentBasisFromRegularSystemPart2
import P.Arithmetic.P.PowerSeriesHenselLiftingPart2
import P.Arithmetic.U.UniversalPolynomialCutStepPart2
import P.Arithmetic.Z.ZeroDimensionalHeightBoundProofPart2
import P.Arithmetic.L.LaurentSpecializationAndTangentRelationsPart3
import P.Arithmetic.B.BoundedTangentSystemExistencePart2
import P.Arithmetic.C.CharacteristicPolynomialHeightComparisonPart2
import P.Arithmetic.R.RestrictionBoundMonotonicityPart2
import P.Arithmetic.H.HeightIterationStepProofPart3
import P.Arithmetic.T.TowerHeightBoundProofPart3
import P.Arithmetic.T.TowerExponentEstimatesPart2

namespace ArithmeticCore.UniformExplicitBoundsForm

theorem general_statement : (∀ r n, sourceRelativeAt r n (descentHeightConstant r n) (descentLevelConstant r n)) ∧ ExplicitRelativeHeightInequality :=
  assemble_relative_height_inequalities
    ⟨factor_exponent_growth_estimate, assemble_polynomial_growth_bound, growth_step_norm_estimate, auxiliary_bound_of_polynomial_growth, denominator_product_bound, ScaledLevelEstimates.scaled_level_estimate, addition_law_bound_of_growth_lift,
      imported_model_estimates⟩
    ⟨arithmetic_model_choice, assemble_arithmetic_model, tangent_height_auxiliary_reduction, tower_exponent_reduction⟩
    ⟨congruence2, root_series_factorization_reduction, residue_ratio_place_reduction, exists_log_factor_minor, place_restriction_formulas, ramification_discriminant_bound, complementary_height_bound,
      ScaledLevelEstimates.assemble_row_estimate, ScaledLevelEstimates.tangentBoundReduction_holds, bounded_integral_symbols⟩
    ⟨tangent_vectors_of_regular_system, power_series_lifting, cut_step_of_universal_polynomial, zero_dimensional_height_bound, tangent_relation, tangent_dimension_estimate, charpoly_height_estimate, height_witness_bound_mono,
      height_estimate_of_lifting_data, tower_height_bound3, explicit_projective_level_bound⟩

theorem sharpAllDegreesInput : ExplicitRelativeHeightInequality := general_statement.2

end ArithmeticCore.UniformExplicitBoundsForm
