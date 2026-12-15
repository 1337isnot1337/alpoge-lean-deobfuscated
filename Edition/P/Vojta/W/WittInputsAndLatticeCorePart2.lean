/- Reading edition
Combines degree bounds for Witt coordinates and lifts with algebraic dependence inputs to
establish the quantitative Witt polynomial inputs, and derives the lattice core statement
from imported components.
-/

import P.Arithmetic.P.PolynomialMapModuloStabilizerAssemblyPart2
import P.Arithmetic.A.AuxiliaryPolynomialAssemblyPart2
import P.Arithmetic.R.RelationFiltrationsOnJetPolynomialsPart2
import P.Arithmetic.P.PowerDerivativeBoundsViaFrobeniusPart2
import P.Arithmetic.I.InjectiveWittCoordinateReindexingPart2
import P.Arithmetic.W.WittGeometricInverseAndHomogenizationPart2
import P.Arithmetic.L.LatticeApproximationByCharacterSums
import P.Arithmetic.L.LatticeIndependenceFromDualEstimate
import P.Arithmetic.T.TaylorOperatorWeightEstimatesPart2
import P.Arithmetic.S.SlopedWittFiltrationAndCarryBoundsPart2
import P.Arithmetic.F.FilteredPolynomialTaylorRemaindersPart2
import P.Arithmetic.W.WittVanishingAndSuccessorCoefficientsPart2
import P.Arithmetic.C.ChartCoefficientFiltrationPart2
import P.Arithmetic.F.FilteredImplicitWittExpansionPart2
import P.Arithmetic.C.ChartExchangeCoefficientBoundsPart2
import P.Arithmetic.C.ChartVariableNormalizationPart2
import P.Arithmetic.W.WeightedWittPowerSubstitutionPart2
import P.Arithmetic.C.ChartWeightSeriesNormalizationPart2
import P.Arithmetic.C.ChartRowWeightUpperTailPart2
import P.Arithmetic.C.ChartRowWeightLowerTailPart2
import P.Arithmetic.C.ChartWindowCountingFromTailBoundsPart2
import P.Arithmetic.S.StagedCommonKernelDimensionPart2
import P.Arithmetic.C.ChartTreeEvaluationIdentityPart2
import P.Arithmetic.A.AuxiliaryPolynomialConstraintAssemblyPart2
import P.Arithmetic.T.TruncatedInverseIdentityProofPart2
import P.Arithmetic.I.InverseNumeratorWeightBoundsPart2
import P.Arithmetic.W.WittPolynomialEvaluationWeightBoundsPart2
import P.Arithmetic.W.WittProductCoefficientFiltrationsPart2
import P.Arithmetic.Q.QuotientCoefficientBoundProofPart2
import P.Arithmetic.T.TaylorVanishingFromInverseIdentityPart2

namespace ArithmeticCore.V

open ArithmeticCore.UniformSelection.IsSplitGadget in
theorem witt_polynomial_inputs_hold : ArithmeticCore.UniformSelection.SplitGadget.QuantitativeInputs :=
  assemble_quantitative_inputs (polynomial_map_of_taylor_properties truncated_inverse_identity inverse_numerator_weight_bounds algebraic_dependence_degree witt_product_coeff_bound quotient_coeff_bound_of_weight_bounds
    taylor_vanishing_of_inverse_identity taylor_pullback_linearity taylor_value_at_one flat_approximation_weight_bound taylor_thickening_of_coeff_bounds) witt_coordinate_degree_bound wittLift_degree
    split_gadget_property_all_levels clear

open ArithmeticCore.UniformSelection.Assembly4 in
theorem lattice_core_holds : ArithmeticCore.UniformSelection.Core.latticeIndependence := box_lattice_existence lattice_point_exists

open ArithmeticCore.UniformSelection.AuxVar in
theorem auxiliaryPolynomials_holds : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], AuxiliaryPolynomials p K :=
  fun p _ K _ _ => auxiliary_polynomials_of_components p K (sloped_witt_filtration_properties p) filtered_taylor_estimate (witt_coeff_formula_of_taylor_estimate p) (chartFiltration p K)
    (implicit_expansion_of_filtration p K) (chart_bounds_of_polynomial_filtration p K) (chart_normalization_properties p K) (chartPolynomial p K) (chart_weight_normalization p)
    (chart_weight_upper_tail_bound p) (chart_weight_lower_tail_bound2 p) (window_counting_of_tail_bounds p) (staged_common_kernel_exists K) (chart_tree_evaluation_identity p K)
    (auxiliary_polynomials_of_inputs p K)

end ArithmeticCore.V
