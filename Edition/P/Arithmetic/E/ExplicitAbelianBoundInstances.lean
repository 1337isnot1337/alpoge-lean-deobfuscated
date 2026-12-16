/- Reading edition
Uses the cubic radical bound at parameters 3 and 15 to obtain a primitive divisor
threshold. A separate radical estimate bounds indices of integral and S-integral
multiples. Further applications concern Fermat exponents and powerful numbers.
-/

import P.Arithmetic.E.ExplicitRadicalHeightAndTorsionBounds
import P.Arithmetic.D.DerivedPolynomialValueConstants
import P.Consequences.E.ExplicitArithmeticCorollaryAssembly
import P.Arithmetic.E.ExplicitArithmeticBoundExports
import P.Consequences.P.PowerfulTriplesInShortIntervals
import P.Consequences.E.ExplicitBinaryFormValueBounds
import P.Consequences.E.EffectiveBinaryFormLowerBound

namespace ArithmeticCore.Effective.ExplicitInstances

open StatementData ArithmeticResults PolynomialValueApplications

theorem uniform_binary_form_radical_bound : UniformBinaryFormRadicalBound polynomialValueExponent := fun f hf H n h2 hH =>
  PolynomialValues2.ExplicitInequalities2.tower_binary_form_radical_bound _ n f hf rfl H h2 hH

theorem cubic_radical_bound_at_three_fifteen {M : ℕ → ℕ → ℕ} (hM : UniformBinaryFormRadicalBound M) : CubicFormRadicalBound (M 3 15) := by
  intro f hf h3 H h2 hH a b hab hBound
  have hHNonneg : 0 ≤ H := zero_le_two.trans h2
  have h := hM f hf ⌊H⌋₊ 15 (Nat.le_floor (by exact_mod_cast h2)) (fun i => by
    rw [Int.natCast_floor_eq_floor hHNonneg, Int.le_floor, Int.cast_abs]
    exact hH i) a b hab hBound
  rw [h3, show (((3 : ℕ) : ℝ) - 1 - 1 / (((15 : ℕ) : ℝ) + 1)) = 3 - 1 - 1 / 16 by norm_num] at h
  rw [Real.rpow_natCast]
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hHNonneg) _)
    (Nat.cast_nonneg _))

theorem integral_multiple_index_bound :
    IntegralMultipleIndexBound (integralMultipleConstant (ImportedConstants.importedIntegerConstant 49)
      (ReciprocalBoundConsequences.specializedUnitBound ImportedConstants.abcVariantConstant)) :=
  index_bound_of_sixth_bound _ _ RadicalHeightAndTorsion.primitive_radical_bound_one_fiftieth (ReciprocalBoundConsequences.specialized_unit_bound_valid ImportedConstants.abc_variant_holds)

theorem s_integral_multiple_bound :
    SIntegralMultipleBound (sIntegralMultipleConstant (ImportedConstants.importedIntegerConstant 49)
      (ReciprocalBoundConsequences.iteratedUnitBound ImportedConstants.abcVariantConstant 1 3)) :=
  s_index_bound_of_superelliptic_height _ _ RadicalHeightAndTorsion.primitive_radical_bound_one_fiftieth
    (ReciprocalBoundConsequences.iterated_unit_bound_valid ImportedConstants.abc_variant_holds 1 3 le_rfl)

theorem primitive_divisor_threshold :
    PrimitiveDivisorThreshold (primitiveDivisorConstant (ImportedConstants.importedIntegerConstant 49) (polynomialValueExponent 3 15)) :=
  primitive_prime_of_cubic_radical _ _ RadicalHeightAndTorsion.primitive_radical_bound_one_fiftieth (cubic_radical_bound_at_three_fifteen uniform_binary_form_radical_bound)

theorem squares_definable_of_rigidity :
    SquareDefinable (max (HomogeneousMap.polynomialRigidityBound DerivedPolynomialBounds.sharpLevelConstant 2) 2) :=
  square_characterization_of_rigidity _ DerivedPolynomialBounds.eventual_consecutive_squares

theorem products_definable_of_rigidity :
    ProductDefinable (max (HomogeneousMap.polynomialRigidityBound DerivedPolynomialBounds.sharpLevelConstant 2) 2) :=
  product_definable_of_square_sequence_rigidity _ DerivedPolynomialBounds.eventual_consecutive_squares

theorem generalized_fermat_bound :
    GeneralizedFermatBound (fermatExponentConst ImportedConstants.abcVariantConstant UniformDegreeBound2.ExplicitInequalities2.sexticDegreeBound
      (lehmerConst boundedHeightCount)) :=
  fermat_bound_of_height_estimates _ _ ImportedConstants.abc_variant_holds UniformDegreeBound2.ExplicitInequalities2.log_discr_le_exportedConst_mul

theorem fermat_exponent_bound :
    FermatExponentBound (fermatExponentConst ImportedConstants.abcVariantConstant UniformDegreeBound2.ExplicitInequalities2.sexticDegreeBound
      (lehmerConst boundedHeightCount)) :=
  fermat_corollary_of_height_estimates _ _ ImportedConstants.abc_variant_holds UniformDegreeBound2.ExplicitInequalities2.log_discr_le_exportedConst_mul

theorem distinct_square_class_count_bound :
    DistinctSquareClassCountBound (squarefreeValueThreshold polynomialValueBound) fun d H => d * squarefreeDensityDenominator d H :=
  square_class_bound_of_density_inputs _ power_free_interval_count_bound PolynomialSieveBounds.power_free_density_lower_bound

theorem no_powerful_triple_in_short_interval :
    NoPowerfulTripleInShortInterval (powerfulGapExponentParam polynomialValueExponent) (powerfulGapThreshold polynomialValueExponent) :=
  no_powerful_triple_of_poly_bound uniform_binary_form_radical_bound

theorem explicit_binary_form_value_bound : ExplicitBinaryFormValueBound (binaryFormExponent polynomialValueExponent) :=
  binary_form_bound_of_radical_bound uniform_binary_form_radical_bound

theorem effective_binary_form_bound_explicit : EffectiveBinaryFormBound (binaryFormExponent2 polynomialValueExponent) :=
  effective_binary_form_bound uniform_binary_form_radical_bound

end ArithmeticCore.Effective.ExplicitInstances
