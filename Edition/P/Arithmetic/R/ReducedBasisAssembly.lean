/- Reading edition
Assembles the Minkowski, approximation, denominator, quotient and lifting results into the
approximation constants theorem and the final reduced basis existence theorem.
-/

module
public import P.Arithmetic.R.ReducedBasesWithDiscriminantBounds
public import P.Arithmetic.D.DirichletApproximationFromPrimitive
public import P.Arithmetic.F.FinalConstantPolynomialBound
public import P.Arithmetic.L.LatticeBoundedDenominators
public import P.Arithmetic.L.LiftedBasisCoordinateBounds
public import P.Arithmetic.M.MinimalVectorIdealBounds
public import P.Arithmetic.C.CoefficientFractionalIdeal
public import P.Arithmetic.L.LiftedBasisDenominatorBound
public import P.Arithmetic.L.LiftingQuotientBasis
public import P.Arithmetic.P.PlaceNormOffsetLowerBound
public import P.Arithmetic.Q.QuotientPlaceSeminorm
public import P.Arithmetic.M.MinkowskiIdealSmallElement
public import P.Arithmetic.P.PowerBasisInterpolationAtPlaces
public import P.Arithmetic.G.GeometricSumPolynomialBound
public import P.Arithmetic.I.IntegralApproximationFromPrimitive
public import P.Arithmetic.E.ExistenceOfShortLatticeVector
public import P.Arithmetic.S.SmallPrimitiveIntegralElement
public import P.Arithmetic.S.SmallResiduesFromApproximation

@[expose] public section

namespace ArithmeticCore.FrobeniusProjectiveFiltration.ReducedBasisEstimates

theorem reduced_basis_theorem : minkowskiIdealPoint := minkowski_ideal_point

theorem approximation_constants_exist : approximationConstantsExist :=
  approximation_constants_of_primitive small_primitive_element_exists power_basis_interpolation
    integral_approx_from_primitive dirichlet_approx_from_primitive
    residue_reps_from_approx geometric_sum_poly_bound

theorem reduced_basis_exists : DiscriminantBoundedLatticeBasis :=
  reduced_basis_of_auxiliary_bounds minkowski_ideal_point approximation_constants_exist bounded_denominators exists_minimal_vector
    coefficient_ideal_exists minimal_vector_ideal_bounds quotient_norm_exists exists_place_offset_lower_bound
    lifted_basis_exists lifted_coordinate_bounds lifted_denominator_bound final_constant_bound_exists

end ArithmeticCore.FrobeniusProjectiveFiltration.ReducedBasisEstimates
