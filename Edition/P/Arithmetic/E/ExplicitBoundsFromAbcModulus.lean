/- Reading edition
Collects the explicit consequences of an abc modulus K and Thue modulus T, including gap
moments, radical bounds, factorial results, and prime counts, and shows all bound
functions are computable.
-/

module
public import P.Arithmetic.C.ConsecutivePairAndShiftTwoBounds
public import P.Arithmetic.C.ComputableParameterTenBound
public import P.Arithmetic.P.PolynomialRadicalInstances
public import P.Arithmetic.C.ComputableShiftAndProductBounds
public import P.Arithmetic.E.EffectiveSquarefreeGapMoments
public import P.Arithmetic.E.EffectiveUniquenessOfTwoPowerSums
public import P.Arithmetic.P.PowerfulCubeFullNeighborBound
public import P.Arithmetic.A.AdjacentPowerfulAndCubefullBound

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

theorem powerful_neighbor_bound_of_abc {K : ℕ → ℕ} (hK : naturalInequalityFamily K) :
    PowerfulCubeFullNeighborBound (powerfulNeighborBound K) := by
  have h' := hK 9
  have he : (1 : ℝ) / (((9 : ℕ) : ℝ) + 1) = 1 / 10 := by norm_num
  rw [he] at h'
  exact adjacent_powerful_cubefull_bound (K 9) (ArithmeticResults.effective_weighted_fermat_at (by norm_num) h')

theorem explicit_bounds_of_abc {K : ℕ → ℕ} {T : ℕ → ℕ → ℕ} (hK : naturalInequalityFamily K) (hT : squarefreeFormHeightFamily T) :
    GapMomentLimitExists (intervalRadicalConstant T) ∧ intervalProductBound (intervalProductConstantFromHeight T) ∧
      powerfulPairCountBound (powerfulPairCountConstant K) ∧ cubefullGapTwoBound (cubefullGapTwoConstant K) ∧
      PowerfulCubeFullNeighborBound (powerfulNeighborBound K) ∧
      shiftedFactorialPrimeBound (shiftedFactorialPrimeThreshold (K 0)) ∧
      shiftedPowerPrimeBound (shiftedPowerPrimeThreshold (K 0)) ∧ polynomialSPartBound (polySPartConstantFromHeight T) ∧
      factorialFactorSpacing (factorialSpacingThreshold K) ∧ fibPrimeLogCountBound 10 (fibPrimeCountThreshold (K 63)) :=
  ⟨gap_moment_limit_of_radical_bound (consecutive_radical_bound_instance hT), consecutive_powerful_part_instance hT,
    consecutive_pair_count_bound hK, shift_two_pair_bound hK, powerful_neighbor_bound_of_abc hK,
    shift_threshold_bound hK, shifted_power_threshold_bound hK, polynomial_smooth_part_instance hT, product_sum_threshold_bound hK,
    (ten_bound_and_computable_constant hK).1⟩

theorem explicit_bounds_computable2 {K : ℕ → ℕ} {T : ℕ → ℕ → ℕ} (hK : Computable K) (hT : Computable₂ T) :
    Computable₂ (gapMomentConstant (intervalRadicalConstant T)) ∧ Computable₂ (intervalProductConstantFromHeight T) ∧
      Computable (powerfulPairCountConstant K) ∧ Computable (shiftedFactorialPrimeThreshold (K 0)) ∧
      Computable₂ (shiftedPowerPrimeThreshold (K 0)) ∧
      Computable (fun x : ℕ × ℕ × ℕ => polySPartConstantFromHeight T x.1 x.2.1 x.2.2) ∧
      Computable (factorialSpacingThreshold K) ∧ Computable fibPrimeCountThreshold :=
  have hR := instance_bounds_computable hT
  have hP := threshold_functions_computable hK
  ⟨gap_moment_modulus_computable hR.2.1, hR.2.2.1, consecutive_pair_coeff_computable hK, hP.1, hP.2.1, hR.2.2.2, hP.2.2,
    computable_prime_count_threshold⟩

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
