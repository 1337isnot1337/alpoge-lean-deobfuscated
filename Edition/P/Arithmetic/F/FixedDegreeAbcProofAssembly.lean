/- Reading edition
Packages the component proofs and applies the resulting relative abc estimate to establish
the sharp inequality for fixed degree.
-/

import P.Arithmetic.R.RelativeAbcProofInterfaces
import P.Arithmetic.W.WittLocalizationUniversalFamily
import P.Arithmetic.A.AckermannGrowthExponentTransfer
import P.Arithmetic.I.ImportedLevelBoundGrowth
import P.Arithmetic.B.BoundedIntegerPolynomialCalculus
import P.Arithmetic.D.DegreeFiltrationAndShiftedVanishing
import P.Arithmetic.W.WittLinearChangeOfVariables
import P.Arithmetic.F.FormalInverseByFixedPointIteration
import P.Arithmetic.L.LaurentScalingForWittDirections
import P.Arithmetic.F.FilteredWittSubstitutionAndLocalBounds
import P.Arithmetic.W.WeightedWittShiftAndSplitting
import P.Arithmetic.W.WittTeichmullerAndTriangularWeights
import P.Arithmetic.F.FiltrationPowersAndTrivialSystem
import P.Arithmetic.W.WittStageSequenceAndUniformBounds
import P.Arithmetic.C.CoordinateEvaluationAndExponentCounting
import P.Arithmetic.L.LocalExponentChoicesAtPlaces
import P.Arithmetic.F.FixedDegreeMainAssembly
import P.Arithmetic.G.GaussianEliminationAndJacobianBounds
import P.Arithmetic.L.LocalHeightBoundsAndIteration
import P.Arithmetic.P.PolynomialSizeAndWittSpanEstimates
import P.Arithmetic.I.IteratedTowerHeightAssembly

namespace ArithmeticCore.FixedDegree2

theorem fixed_degree_abc_ingredients : FixedDegreeAbcSteps where
  generic2 := localized_universal_holds
  algebra := cleared_denominator_bound
  wide := general_bound_polynomial_exponent
  scaledLevelSum := level_one_assembly_bound
  input := filtered_quotient_bound_holds
  chain := effective_assembly_bound
  modelData4 := nondegenerate_system_bound
  witt_filtration_criterion := witt_filtration_criterion
  linear := linear_component
  inverse := formal_inverse_bound
  exists_bounded_coeffs_det_ne_zero := shifted_vanishing_theorem
  Truncation4 := cone_auxiliary_bound
  normal := normal_component
  chart2 := split_component
  triangular := combined_bound
  false_of_approximation_and_cells := one_var_elimination_bound
  stageBound3 := uniform_component
  plain := assembled_main_bound
  kinds := local_exponent_selection
  localSystem := fixed_degree_main_theorem
  decomposition := gaussian_elimination_bound
  exists_routing := combine_component
  small := small_component
  step := height_estimate_of_lifting_data
  chainBound := tower_height_bound4

theorem side_bound : SmallTangentRelationExists := side_bound_of_proofs fixed_degree_abc_ingredients

theorem fixedDegreeProof : sourceAbcRelativeFixedDegree := relative_fixed_degree_abc_of_proofs fixed_degree_abc_ingredients

theorem importedSharpFixedDegreeProof : SharpInequalityFixedDegree2 := absolute_degree_abc_of_relative_degree_abc fixedDegreeProof

end ArithmeticCore.FixedDegree2
