/- Reading edition
Packages the proven implications for elimination, integrability, reduced bases,
determinant asymptotics, saturation, division, quotient bounds and dimension formulas into
a single bundle of ingredients.
-/

import P.GeometricBounds.L.LogGrowthAndIntegralOrderBounds
import P.GeometricBounds.S.SaturationSectionConvexity
import P.GeometricBounds.G.GenericLineFiberIntegrability
import P.GeometricBounds.C.CuspGrowthFiltrationAndPolynomialBases
import P.GeometricBounds.H.HolomorphicSliceDivision
import P.GeometricBounds.C.CurveSectionDimensionAssembly
import P.GeometricBounds.G.GenericInjectivityOfCommutingPencils
import P.GeometricBounds.F.ForwardDifferencesAndDimensionInduction
import P.GeometricBounds.A.AdaptedBasisWeightSum
import P.GeometricBounds.G.GenericLineIntegrabilityInduction
import P.GeometricBounds.R.RootSumDeterminantAsymptotics
import P.GeometricBounds.C.CuspWeightedL2Characterization
import P.GeometricBounds.Z.ZeroDimensionalPointCount
import P.GeometricBounds.Q.QuotientSizeBoundsProof
import P.GeometricBounds.S.ShiftFiltrationReducedBasis
import P.GeometricBounds.Z.ZeroDegreeAndCuspChartReduction
import P.GeometricBounds.D.DerivationLiftBySequenceShifts
import P.GeometricBounds.F.FiberSeparationByPointwiseEstimates
import P.GeometricBounds.S.SliceDimensionRecursion
import P.GeometricBounds.A.AffineSliceFiberSums

namespace ArithmeticCore.MilnorWood2.Count2

theorem slope_one_ingredients : AuxiliaryParameterEstimates where
  generation2 := generic_injectivity_of_commuting_family
  stability := generic_fiber_integrability_holds
  boundedness2 := reduced_basis_holds
  finiteness5 := root_sum_determinant_asymptotic
  saturation := derivation_lift_of_sequence_shifts
  saturationResult := section_convexity_holds
  step8 := slice_division_holds
  sliceMass := slice_estimate_of_fiber_sums
  saturated2 := quotient_bounds_holds
  pointEstimate := dimension_recursion_holds
  pointCount := zero_dim_point_count_holds
  pointConsequence := count_estimate_by_dimension_induction
  levelEstimate := generic_line_integrability_holds
  separation := fiber_separation_of_pointwise_bounds
  levelGeometry := cusp_l2_characterization_holds
  separationBound2 := cusp_filtration_polynomial_basis
  combinedEstimate2 := weight_sum_formula_holds
  riemann_roch_dimension_formula := curve_section_dimension_formula
  riemannRochStep := line_estimate_of_cusp_chart_estimate
  adjunction := log_growth_comparison_of_cusp_bounds

end ArithmeticCore.MilnorWood2.Count2
