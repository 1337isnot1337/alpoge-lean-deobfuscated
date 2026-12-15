/- Reading edition
Specializes a parameterized bound to derive two conditional consequences and transfers a
square sequence characterization to a multiplication characterization at the same
threshold.
-/

module
public import P.Consequences.S.SparseDigitRadicalAndPowerBounds
public import P.Consequences.D.DiophantineSquareSequenceDefinability
public import P.Consequences.S.SparseBaseExpansionByNonzeroDigits

@[expose] public section

namespace ArithmeticResults

theorem specialize_parameter_bound (h : SparseDigitRadicalOfSumAndAuxiliary) : SumBoundsImplySparseDigitRadical :=
  fun κ C hN ↦ h κ C hN exists_sparse_base_expansion

theorem parameter_bound_of_first_implication (h : SparseDigitRadicalOfSumAndAuxiliary)
    (hP : SparseDigitPowerOfRadical) : SumBoundsImplySparseDigitPower :=
  fun κ C hN ↦ hP _ _ (specialize_parameter_bound h κ C hN)

theorem parameter_bound_of_second_implication (h : SparseDigitRadicalOfSumAndAuxiliary)
    (hP : SparseDigitPrimeOfRadical) : SumBoundsImplySparseDigitPrime :=
  fun κ C hN ↦ hP _ _ (specialize_parameter_bound h κ C hN)

theorem multiplication_of_square_threshold (h : RigidImpliesSquareDefinable)
    (hM : SquareImpliesProductDefinable) : RigidImpliesProductDefinable :=
  fun M₁ hB ↦ hM _ (h M₁ hB)

end ArithmeticResults
