/- Reading edition
Assembles a bundled structure of norm, mean and volume properties by packaging many
previously established component results into a single structure proposition.
-/

import P.Arithmetic.N.NormMeanAxiomsFromFoundations
import P.Arithmetic.O.OrthonormalAdaptedBasis
import P.Arithmetic.L.LatticeVolumeDeterminant
import P.Arithmetic.S.SimultaneousOrthonormalRefinement
import P.Arithmetic.S.SupNormFromCommonBasis
import P.Arithmetic.O.OrthogonalSplittingNorms
import P.Arithmetic.O.OrthonormalBasisChangeDeterminant
import P.Arithmetic.D.DeterminantBoundForNormDrops
import P.Arithmetic.G.GaloisClosureOfFiniteSubextensions
import P.Arithmetic.G.GaloisActionStepProof
import P.Arithmetic.E.ExtendingPlacesToAlgebraicClosure
import P.Arithmetic.P.PlacesFromScaledValuations
import P.Arithmetic.V.ValueGroupStepProof
import P.Arithmetic.R.ReductionToResidueField
import P.Arithmetic.V.ValuationComparisonAndConjugacy
import P.Arithmetic.S.ScaledPointComparability
import P.Arithmetic.L.LocallyConstantCompStepProof
import P.Arithmetic.O.OffLocusPolynomialNonvanishing
import P.Arithmetic.F.FiniteCoverStepProof
import P.Arithmetic.L.LevelIndependentWeightedPlaceSums
import P.Arithmetic.F.FiniteDegreeStepFunctions
import P.Arithmetic.C.CanonicalOrderFromNormalizedDerivative
import P.Arithmetic.S.ScaledPointColumnPolynomial
import P.Arithmetic.G.GaloisTransportOfScaledPoints
import P.Arithmetic.G.GaloisSymmetriesAndScalingGradient
import P.Arithmetic.R.RestrictionToSubspacesAndQuotients
import P.Arithmetic.C.CoefficientMatricesAndVolumeInvariance
import P.Arithmetic.L.LineDegreeVolume
import P.Arithmetic.D.DegreeDifferenceStepProof
import P.Arithmetic.P.ProductSpaceBases
import P.Arithmetic.Q.QuotientVolumeAdditivity
import P.Arithmetic.V.VolumeDropUnderLinearMaps
import P.Arithmetic.S.SubmodularityOfAdelicDegree
import P.Arithmetic.M.MinorDeterminantsAndSlopeExistence
import P.Arithmetic.L.LocalBasisChangeStepProof
import P.Arithmetic.S.SmallSectionsDimensionBound
import P.Arithmetic.G.GaloisSymmetricFrameAdaptation
import P.Arithmetic.C.CovolumeChangeOfBasisBounds
import P.Arithmetic.M.MahlerMeasureAndOrthonormalPolynomialBases
import P.Arithmetic.V.VectorNearAverageCovolume
import P.Arithmetic.B.BilinearSlopeBounds

namespace ArithmeticCore.ValuedFunctionFields

theorem assemble_main_structure (c : FunctionFieldInputs) : NormMeanDegreeAxioms :=
  norm_mean_axioms_of_foundations ⟨orthogonal_basis_extension, volume_eq_det_valuation, common_refinement, sup_norm_of_common_basis, orthogonal_complement_split, drop_restriction_step_holds, drop_det_bound_step_holds, exists_finite_level, galois_action_step,
    finite_level_place_criterion, restriction_classifies_scaled_points, value_group_step, place_value_criterion, scale_parameter_statement, scaled_points_comparable, locally_constant_comp_step, exists_element_of_minimal_positive_order, finite_cover_step, weighted_sum_level_invariance, place_sum_criterion,
    finite_level_order_criterion, product_formula_criterion, galois_transport_invariance, place_extension_criterion, subspace_restrict_step_holds, basis_degree_step_holds, line_degree_step_holds, degree_difference_step, product_degree, degree_additivity_quotient,
    volume_drop_of_linear_bound, adelic_degree_submodular, slope_existence_step_holds, local_basis_change_step, small_sections_step_holds, uniform_adaptation_step_holds, main_volume_assembly, exists_orthonormal_basis,
    vector_near_average_step, bilinear_slope_step_holds⟩ c

end ArithmeticCore.ValuedFunctionFields
