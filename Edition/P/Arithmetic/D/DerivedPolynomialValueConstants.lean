/- Reading edition
Apply the two discriminant bounds to orbit primes and rigidity of power values. Combining
these constants with the radical estimate gives distance bounds for point sets in the plane.
-/

import P.Arithmetic.E.ExplicitPolynomialValueApplications
import P.Consequences.C.ComputableDerivedBoundCorollaries

namespace ArithmeticCore.Effective.DerivedPolynomialBounds

open ArithmeticResults ArithmeticResults.HomogeneousMap NumberField Module PolynomialValueApplications

def derivedConstant : ℕ → ℕ → ℕ → ℕ → ℕ := composedConstUniform polynomialTransferDenominator polynomialTransferConstant ImportedConstants.abcVariantConstant

def sharpLevelConstant : ℕ → ℕ → ℕ → ℕ → ℕ := composedConstSharp polynomialTransferDenominator polynomialTransferConstant ImportedConstants.importedSharpConstant

def combinedLevelConstant (e H d n : ℕ) : ℕ := derivedConstant e H d n + polynomialValueBound e H n

theorem uniform_orbit_prime_bounds : UniformOrbitPrimeBounds (orbitPrimeThreshold derivedConstant) :=
  uniform_field_bounds_of_linear_discr linear_discriminant_polynomial_bound

theorem integer_orbit_primitive_prime_bound :
    IntegerOrbitPrimitivePrimeBound (orbitPrimeThreshold fun e H _ n => fieldPolynomialValueConstant 1 1 e H n) :=
  primitive_divisors_of_rat_height (by simpa only [finrank_self, Rat.numberField_discr, Int.natAbs_one] using field_polynomial_value_bound ℚ)

theorem eventual_consecutive_squares : EventualConsecutiveSquares (polynomialRigidityBound sharpLevelConstant 2) :=
  square_rigidity_of_normalized_bound normalized_discriminant_polynomial_bound

theorem monic_powerful_value_obstruction : MonicPowerfulValueObstruction (polynomialRigidityBound sharpLevelConstant) :=
  powerful_values_of_normalized_bound normalized_discriminant_polynomial_bound

theorem monic_power_value_rigidity : MonicPowerValueRigidity (polynomialRigidityBound sharpLevelConstant) :=
  power_rigidity_of_normalized_bound normalized_discriminant_polynomial_bound

theorem separable_square_value_obstruction : SeparableSquareValueObstruction (polynomialRigidityBound sharpLevelConstant) :=
  separable_squares_of_normalized_bound normalized_discriminant_polynomial_bound

theorem cubic_square_progression_obstruction : CubicSquareProgressionObstruction (polynomialRigidityBound sharpLevelConstant 3) :=
  cubic_progression_of_normalized_bound normalized_discriminant_polynomial_bound

theorem line_and_circle_distance_bounds :
    LineDistancePropagation (twelveTermAbsSum fun e H _ n => polynomialValueBound e H n) ∧
      CircleDistancePropagation (twelveTermAbsSum fun e H _ n => polynomialValueBound e H n) :=
  line_circle_bounds_of_radical explicit_polynomial_value_bound

theorem distance_bound_off_line_or_circle : DistancesBoundedOffLineOrCircle (twelveTermAbsSum derivedConstant) :=
  off_curve_distances_of_linear_discr linear_discriminant_polynomial_bound

theorem plane_distance_and_porosity_bounds :
    FewOutliersOrBoundedDistances (twelveTermAbsSum combinedLevelConstant) ∧ FewOutliersOrBoundedCardinality (twelveTermAbsSum combinedLevelConstant) ∧
      BoundedDegreeVanishingPolynomial (twelveTermAbsSum combinedLevelConstant) ∧ UniformPorosityBound (twelveTermAbsSum combinedLevelConstant) :=
  plane_bounds_of_discr_and_radical linear_discriminant_polynomial_bound explicit_polynomial_value_bound

theorem nonsquare_value_obstruction : NonsquareValueObstruction fun r => (r + 1) * (polynomialRigidityBound sharpLevelConstant r + 1) :=
  nonsquare_values_of_normalized_bound normalized_discriminant_polynomial_bound

theorem bounded_outliers_or_bounded_distances : BoundedOutliersOrBoundedDistances (twelveTermAbsSum combinedLevelConstant) :=
  strong_plane_bound_of_discr_radical linear_discriminant_polynomial_bound explicit_polynomial_value_bound

end ArithmeticCore.Effective.DerivedPolynomialBounds
