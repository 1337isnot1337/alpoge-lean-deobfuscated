/- Reading edition
Combines the abc conjecture with assumed radical properties and reduction lemmas to derive
many consequences, including perfect power gaps, powerful number finiteness, Fibonacci
radical bounds, and Fermat–Catalan statements.
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

@[expose] public section

namespace ArithmeticResults

open StatementData

theorem abc_exists_natural_const_ge_one (hAbcNat : NaturalInequalityMonotone) (habc : ExplicitEstimateStatements) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ AbcInequalityAt ε K := by
  obtain ⟨K, hK⟩ := habc ε hε
  exact ⟨max K 1, le_max_right K 1, hAbcNat ε K (max K 1) (le_max_left K 1) hK⟩

theorem abc_exists_refined_const (hRadical19 : NaturalRadicalProperties) (hRadicalAux : IntegerAbcOfNaturalAbc)
    (habc : ExplicitEstimateStatements) (ε : ℝ) (hε : 0 < ε) : ∃ K : ℝ, IntegerAbcInequalityAt ε K :=
  (habc ε hε).imp fun K hK => hRadicalAux hRadical19 ε K hε hK

theorem abc_exists_twice_refined_const (hRadical19 : NaturalRadicalProperties) (hRadicalAux : IntegerAbcOfNaturalAbc)
    (hPowerGapBound : WeightedPowerGapOfIntegerAbc) (habc : ExplicitEstimateStatements) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, WeightedPowerGapInequalityAt ε K :=
  (abc_exists_refined_const hRadical19 hRadicalAux habc ε hε).imp fun K hK => hPowerGapBound hRadical19 ε K hε hK

theorem abc_exists_powerful_refined_const (hRadical19 : NaturalRadicalProperties) (radicalPowerBound : KFullRadicalPowerBound)
    (hRadicalAux : IntegerAbcOfNaturalAbc) (hWeighted11 : WeightedFullTripleOfIntegerAbc) (habc : ExplicitEstimateStatements) (ε : ℝ)
    (hε : 0 < ε) : ∃ K : ℝ, WeightedFullTripleInequalityAt ε K :=
  (abc_exists_refined_const hRadical19 hRadicalAux habc ε hε).imp fun K hK => hWeighted11 hRadical19 radicalPowerBound ε K hε hK

theorem abc_implies_cube_square_gap2 (hRadical19 : NaturalRadicalProperties) (hRadicalAux : IntegerAbcOfNaturalAbc)
    (hPowerGapBound : WeightedPowerGapOfIntegerAbc) (hFinal53 : CubeSquareGapOfWeightedPowerGap) : AbcImpliesCubeSquareGap := fun habc =>
  hFinal53 (abc_exists_twice_refined_const hRadical19 hRadicalAux hPowerGapBound habc)

theorem abc_implies_finite_power_differences2 (hRadical19 : NaturalRadicalProperties) (hRadicalAux : IntegerAbcOfNaturalAbc)
    (hPowerGapBound : WeightedPowerGapOfIntegerAbc) (hFiniteDifferences : PowerDifferenceFiniteOfWeightedGap) : AbcImpliesFinitePowerDifferences := fun habc =>
  hFiniteDifferences (abc_exists_twice_refined_const hRadical19 hRadicalAux hPowerGapBound habc (1 / 11) (by norm_num))

theorem abc_implies_perfect_power_gap2 (hRadical19 : NaturalRadicalProperties)
    (hRadicalAux : IntegerAbcOfNaturalAbc) (hPowerGapBound : WeightedPowerGapOfIntegerAbc)
    (hPerfectPowerGap : PerfectPowerGapOfWeightedPowerGap) : AbcImpliesPerfectPowerGap := fun habc =>
  hPerfectPowerGap (abc_exists_twice_refined_const hRadical19 hRadicalAux hPowerGapBound habc)

theorem abc_implies_weighted_fermat_catalan2 (hRadical19 : NaturalRadicalProperties) (radicalPowerBound : KFullRadicalPowerBound)
    (hReciprocal : ReciprocalTripleGap) (hRadicalAux : IntegerAbcOfNaturalAbc) (hWeighted11 : WeightedFullTripleOfIntegerAbc)
    (hWeightedFermatCatalan : FermatCatalanOfFullTripleBound) : AbcImpliesWeightedFermatCatalan := fun habc =>
  hWeightedFermatCatalan hReciprocal
    (abc_exists_powerful_refined_const hRadical19 radicalPowerBound hRadicalAux hWeighted11 habc (1 / 83) (by norm_num))

theorem abc_implies_finite_high_power_sums2 (hRadical19 : NaturalRadicalProperties) (radicalPowerBound : KFullRadicalPowerBound)
    (hReciprocal : ReciprocalTripleGap) (hRadicalAux : IntegerAbcOfNaturalAbc) (hWeighted11 : WeightedFullTripleOfIntegerAbc)
    (hWeightedFermatCatalan : FermatCatalanOfFullTripleBound) (hWeightedTransfer : HighPowerSumFiniteOfFermatCatalan) :
    AbcImpliesFiniteHighPowerSums := fun habc =>
  hWeightedTransfer (abc_implies_weighted_fermat_catalan2 hRadical19 radicalPowerBound hReciprocal hRadicalAux hWeighted11 hWeightedFermatCatalan habc)

theorem abc_implies_asymptotic_weighted_fermat (hRadical19 : NaturalRadicalProperties) (radicalPowerBound : KFullRadicalPowerBound)
    (hRadicalAux : IntegerAbcOfNaturalAbc) (hWeighted11 : WeightedFullTripleOfIntegerAbc)
    (hAsymptoticWeightedFermat : AsymptoticFermatOfFullTripleBound) : AbcImpliesAsymptoticWeightedFermat := fun habc =>
  hAsymptoticWeightedFermat (abc_exists_powerful_refined_const hRadical19 radicalPowerBound hRadicalAux hWeighted11 habc (1 / 6) (by norm_num))

theorem abc_implies_radical_block_uniqueness2 (hRadical19 : NaturalRadicalProperties) (hTransfer67 : RadicalTripleBoundOfNaturalAbc)
    (hRadicalBlockUniqueness : RadicalBlockUniquenessOfTripleBound) : AbcImpliesRadicalBlockUniqueness := fun habc =>
  hRadicalBlockUniqueness ((habc (1 / 2) (by norm_num)).imp fun K hK => hTransfer67 hRadical19 K hK)

theorem abc_implies_finite_poly_factorials2 (hRadical19 : NaturalRadicalProperties) (hCoprimeAux : SmoothRadicalBound)
    (hPolynomialAux3 : PolynomialDepressionIdentity) (hFactorialAux3 : FactorialPowerIndexBound)
    (hRadicalAux : IntegerAbcOfNaturalAbc) (hTransfer67 : PowerFactorialBoundOfIntegerAbc)
    (hFinitePolynomialFactorials : PolynomialFactorialFiniteOfBounds) : AbcImpliesFinitePolynomialFactorials := fun habc =>
  hFinitePolynomialFactorials hPolynomialAux3 hFactorialAux3 fun ε hε =>
    (abc_exists_refined_const hRadical19 hRadicalAux habc ε hε).imp fun K hK =>
      hTransfer67 hRadical19 hCoprimeAux ε K hε hK

theorem abc_implies_finite_factorial_plus_one_sq (hRadical19 : NaturalRadicalProperties) (hCoprimeAux : SmoothRadicalBound)
    (hTransfer67 : FactorialSquareBoundOfNaturalAbc) (hFixedExponentTransfer : FactorialSquareFiniteOfBound) : AbcImpliesFiniteFactorialPlusOneSq :=
  fun habc => hFixedExponentTransfer ⟨1, (habc 1 one_pos).imp fun K hK => hTransfer67 hRadical19 hCoprimeAux 1 K one_pos hK⟩

theorem abc_implies_non_wieferich_count_bound2 (hRadical19 : NaturalRadicalProperties) (radicalPowerBound : KFullRadicalPowerBound)
    (hAbcNat : NaturalInequalityMonotone) (hExistence6 : SimpleDivisorNonWieferich) (hTransfer67 : PowerfulPartBoundOfNaturalAbc)
    (hBridge8 : PrimitiveDensityOfPowerfulPartBound) (hCountTransfer : NonWieferichCountOfPrimitiveDensity) : AbcImpliesNonWieferichCountBound :=
  fun habc => hCountTransfer hExistence6 <| hBridge8 fun ε hε =>
    (abc_exists_natural_const_ge_one hAbcNat habc ε hε).imp fun K hK => hTransfer67 hRadical19 radicalPowerBound ε K hε hK.1 hK.2

theorem abc_implies_finite_powerful_triples2 (hRadical19 : NaturalRadicalProperties) (radicalPowerBound : KFullRadicalPowerBound)
    (hTransfer67 : PowerfulTripleBoundOfNaturalAbc) (hSixthTransfer : PowerfulTripleFiniteOfBound) : AbcImpliesFinitePowerfulTriples :=
  fun habc => hSixthTransfer ((habc (1 / 6) (by norm_num)).imp fun K hK => hTransfer67 hRadical19 radicalPowerBound K hK)

theorem abc_implies_shifted_power_radical_bound (hRadical19 : NaturalRadicalProperties) (hRadicalAux : IntegerAbcOfNaturalAbc)
    (hTransfer67 : ShiftedPowerBoundOfIntegerAbc) (hPowerMinusOneAux : ShiftedPowerRadicalLowerOfInequality) : AbcImpliesShiftedPowerRadicalBound :=
  fun habc => hPowerMinusOneAux fun ε hε =>
    (abc_exists_refined_const hRadical19 hRadicalAux habc ε hε).imp fun K hK => hTransfer67 hRadical19 ε K hε hK

theorem abc_implies_finite_powerful_shifts2 (hRadical19 : NaturalRadicalProperties) (radicalPowerBound : KFullRadicalPowerBound)
    (hRadicalAux : IntegerAbcOfNaturalAbc) (hTransfer67 : ShiftedPowerBoundOfIntegerAbc)
    (hPowerMinusOneAux : ShiftedPowerRadicalLowerOfInequality) (hSixthTransfer : PowerfulPowerFiniteOfRadicalLower) :
    AbcImpliesFinitePowerfulShifts := fun habc =>
  hSixthTransfer radicalPowerBound (abc_implies_shifted_power_radical_bound hRadical19 hRadicalAux hTransfer67 hPowerMinusOneAux habc)

theorem abc_implies_finite_powerful_fact_shifts (hRadical19 : NaturalRadicalProperties) (radicalPowerBound : KFullRadicalPowerBound)
    (hCoprimeAux : SmoothRadicalBound) (hRadicalAux : IntegerAbcOfNaturalAbc)
    (hTransfer67 : ShiftedFactorialBoundOfIntegerAbc) (hSixthTransfer : PowerfulFactorialFiniteOfBound) :
    AbcImpliesFinitePowerfulFactShifts := fun habc =>
  hSixthTransfer radicalPowerBound <| (abc_exists_refined_const hRadical19 hRadicalAux habc (1 / 4) (by norm_num)).imp
    fun K hK => hTransfer67 hRadical19 hCoprimeAux (1 / 4) K (by norm_num) hK

theorem abc_implies_fibonacci_radical_bound2 (hRadical19 : NaturalRadicalProperties) (hSplitAux5 : FibonacciLucasSquareIdentity)
    (hRadicalAux : IntegerAbcOfNaturalAbc) (hTransfer67 : FibonacciBoundOfIntegerAbc)
    (hFibonacciRadicalBound : FibonacciRadicalLowerOfInequality) : AbcImpliesFibonacciRadicalBound := fun habc =>
  hFibonacciRadicalBound fun ε hε =>
    (abc_exists_refined_const hRadical19 hRadicalAux habc ε hε).imp fun K hK => hTransfer67 hRadical19 hSplitAux5 ε K hε hK

theorem abc_implies_finite_powerful_fibonacci2 (hRadical19 : NaturalRadicalProperties) (radicalPowerBound : KFullRadicalPowerBound)
    (hSplitAux5 : FibonacciLucasSquareIdentity) (hRadicalAux : IntegerAbcOfNaturalAbc) (hTransfer67 : FibonacciBoundOfIntegerAbc)
    (hFibonacciRadicalBound : FibonacciRadicalLowerOfInequality) (hSixthTransfer : PowerfulFibFiniteOfRadicalLower) :
    AbcImpliesFinitePowerfulFibonacci := fun habc =>
  hSixthTransfer radicalPowerBound (abc_implies_fibonacci_radical_bound2 hRadical19 hSplitAux5 hRadicalAux hTransfer67 hFibonacciRadicalBound habc)

theorem abc_implies_infinite_simple_fib_primes (hRadical19 : NaturalRadicalProperties) (radicalPowerBound : KFullRadicalPowerBound)
    (hSplitAux5 : FibonacciLucasSquareIdentity) (hRadicalAux : IntegerAbcOfNaturalAbc) (hTransfer67 : FibonacciBoundOfIntegerAbc)
    (hFibonacciRadicalBound : FibonacciRadicalLowerOfInequality) (hExistence6 : SimpleFibPrimesOfRadicalLower) :
    AbcImpliesInfiniteSimpleFibPrimes := fun habc =>
  hExistence6 radicalPowerBound (abc_implies_fibonacci_radical_bound2 hRadical19 hSplitAux5 hRadicalAux hTransfer67 hFibonacciRadicalBound habc)

theorem abc_implies_finite_geometric_sum_powers (hRadical19 : NaturalRadicalProperties) (hTransfer67 : GeometricSumBoundOfNaturalAbc)
    (hFiniteGeometricSumPowers : GeometricSumPowerFiniteOfBound) : AbcImpliesFiniteGeometricSumPowers := fun habc =>
  hFiniteGeometricSumPowers ((habc (1 / 17) (by norm_num)).imp fun K hK => hTransfer67 hRadical19 K hK)

theorem abc_implies_three_halves_power_gap2 (hRadical19 : NaturalRadicalProperties) (hAbcNat : NaturalInequalityMonotone)
    (hRadicalAux : IntegerAbcOfNaturalAbc) (hTransfer67 : RationalPowerGapOfIntegerAbc)
    (hThreeHalvesPowerGap : ThreeHalvesGapOfRationalPowerGap) : AbcImpliesThreeHalvesPowerGap := fun habc => by
  obtain ⟨K, hK1, hK⟩ := abc_exists_natural_const_ge_one hAbcNat habc (1 / 4) (by norm_num)
  exact hThreeHalvesPowerGap ⟨K, by linarith,
    hTransfer67 hRadical19 (1 / 4) K (by norm_num) hK1 (hRadicalAux hRadical19 (1 / 4) K (by norm_num) hK)⟩

theorem abc_implies_quotient_remainder_bound2 (hRadical19 : NaturalRadicalProperties) (hAbcNat : NaturalInequalityMonotone)
    (hRadicalAux : IntegerAbcOfNaturalAbc) (hTransfer67 : RationalPowerGapOfIntegerAbc)
    (hThreeHalvesPowerGap : ThreeHalvesGapOfRationalPowerGap) (hGapTransfer : ThreePowerRemainderOfThreeHalvesGap) :
    AbcImpliesQuotientRemainderBound := fun habc =>
  hGapTransfer (abc_implies_three_halves_power_gap2 hRadical19 hAbcNat hRadicalAux hTransfer67 hThreeHalvesPowerGap habc)

theorem abc_implies_equal_radical_gap2 (hRadical19 : NaturalRadicalProperties) (hTransfer67 : EqualRadicalBoundOfNaturalAbc)
    (hEqualRadicalGap : EqualRadicalGapOfInequality) : AbcImpliesEqualRadicalGap := fun habc =>
  hEqualRadicalGap fun ε hε => (habc ε hε).imp fun K hK => hTransfer67 hRadical19 ε K hε hK

theorem abc_implies_smooth_coprime_sum_bound2 (hCoprimeAux : SmoothRadicalBound)
    (hTransfer67 : SmoothSumBoundOfNaturalAbc) (hConclude3 : SmoothCoprimeSumOfInequality) : AbcImpliesSmoothCoprimeSumBound :=
  fun habc => hConclude3 <| (habc 1 one_pos).elim fun K hK =>
    ⟨1, K, one_pos, hTransfer67 hCoprimeAux 1 K one_pos hK⟩

theorem abc_implies_large_power_minus_one_factor (hRadical19 : NaturalRadicalProperties) (hArithmeticAux4 : DivisorCountSubpowerBound2)
    (hRadicalAux : IntegerAbcOfNaturalAbc) (hTransfer67 : ShiftedPowerBoundOfIntegerAbc)
    (hPowerMinusOneAux : ShiftedPowerRadicalLowerOfInequality) (hLargeFactor : LargePrimeFactorOfRadicalAndDivisors) : AbcImpliesLargePowerMinusOneFactor :=
  fun habc =>
    hLargeFactor hArithmeticAux4 (abc_implies_shifted_power_radical_bound hRadical19 hRadicalAux hTransfer67 hPowerMinusOneAux habc)

theorem abc_formulation_equivalence2 (hIndexAux4 : NaturalRadicalCompatibility) (hIndexBounds : AbcEquivalenceOfRadicalCompatibility) :
    AbcFormulationEquivalence :=
  hIndexBounds hIndexAux4

end ArithmeticResults
