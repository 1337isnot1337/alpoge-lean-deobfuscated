/- Reading edition
Conditional assembly reductions: assuming partition, unit-equation, rational/integer
image, factorial-periodicity, prime-exponent, block-reduction, coset-closure and
matrix-expansion component propositions as hypotheses, derives exponential-zero,
zero-sum partition, prime-power system bound/solvability, and matrix-product zero
finite-coset-union statements. Warning: the archive names
exponential_polynomial_bound_assembly, exponential_polynomial_bound_all and
exponential_polynomial_extended do not state bounds on exponential polynomials;
their conclusions are ExplicitPrimePowerBoundReduction,
PrimePowerBoundOfHeightEstimates and PrimePowerSolvabilityReduction respectively.
-/

module
public import P.Roth.E.ExponentialZeroSetsAndPrimePowerSystems

@[expose] public section

namespace ArithmeticCore.Roth2.Subspace2

theorem unit_equation_assembly (hN : BoundedFormHeightFiniteness) (hP : FinitePlaceSupportOfUnitProducts) (hU : UnitSumFinitenessOfHeightBound)
    (hB : RatioFinitenessOfUnitSums) (hV : MinimalZeroSumDecomposition) (hC : CosetEquationAndClosureLaws)
    (hA : ExponentialZerosOfFiniteRatios) : ExponentialZerosOfSubspaceBound :=
  fun hPremise6 => hA hV (hB hP (hU hPremise6 hN)) hC

theorem vanishing_partition_bound (A : ℕ → ℕ → ℕ) (hV : MinimalZeroSumDecomposition)
    (hU : NormalizedHeightBoundReduction A) (hA : PartitionBoundOfNormalizedHeight A) : PartitionBoundOfUnitHeightBound A :=
  fun hPremise6 => hA hV (hU hPremise6)

theorem exponential_polynomial_bound_assembly (A : ℕ → ℕ) (hDenominator3 : BoundedRationalImageDenominator) (hCF : BoundedRationalImageEquations)
    (hIntegerImage : IntegerImageOfRationalImageBounds) (hFactorialCongr : FactorialPeriodPowerCongruence) (hV : MinimalZeroSumDecomposition)
    (hPrimeExpBound : PrimeExponentBoundsOfHeightBound A) (hBlockReduction : BlockwiseExponentReduction) (hSystemBound3 : SystemExponentBoundOfBlockReduction A)
    (hAs : SolutionBoundOfExponentBound A) : ExplicitPrimePowerBoundReduction A :=
  fun hDataZ => hAs (hSystemBound3 (hIntegerImage hDenominator3 hCF) hFactorialCongr hV (hPrimeExpBound hDataZ) hBlockReduction) (hIntegerImage hDenominator3 hCF)

theorem exponential_polynomial_bound_all (hDenominator3 : BoundedRationalImageDenominator) (hCF : BoundedRationalImageEquations)
    (hIntegerImage : IntegerImageOfRationalImageBounds) (hFactorialCongr : FactorialPeriodPowerCongruence) (hV : MinimalZeroSumDecomposition)
    (hPrimeExpBound : ∀ A, PrimeExponentBoundsOfHeightBound A) (hBlockReduction : BlockwiseExponentReduction) (hSystemBound3 : ∀ A, SystemExponentBoundOfBlockReduction A)
    (hAs : ∀ A, SolutionBoundOfExponentBound A) : PrimePowerBoundOfHeightEstimates := by
  intro hDataZ
  choose A hA using hDataZ
  exact ⟨mixedSystemSolutionBound A, exponential_polynomial_bound_assembly A hDenominator3 hCF hIntegerImage hFactorialCongr hV (hPrimeExpBound A) hBlockReduction (hSystemBound3 A)
    (hAs A) hA⟩

theorem exponential_polynomial_extended (hDenominator3 : BoundedRationalImageDenominator) (hCF : BoundedRationalImageEquations)
    (hIntegerImage : IntegerImageOfRationalImageBounds) (hFactorialCongr : FactorialPeriodPowerCongruence) (hV : MinimalZeroSumDecomposition)
    (hPrimeExpBound : ∀ A, PrimeExponentBoundsOfHeightBound A) (hBlockReduction : BlockwiseExponentReduction) (hSystemBound3 : ∀ A, SystemExponentBoundOfBlockReduction A)
    (hAs : ∀ A, SolutionBoundOfExponentBound A) (hS : SolvabilityOfComputableSolutionBound) (hBC : PrimePowerBoundComputability) :
    PrimePowerSolvabilityReduction := by
  rintro ⟨A, hAComputable, hA⟩
  exact hS (fun x => mixedSystemSolutionBound A x.1 x.2.1 x.2.2.1 x.2.2.2) (hBC A hAComputable)
    (exponential_polynomial_bound_assembly A hDenominator3 hCF hIntegerImage hFactorialCongr hV (hPrimeExpBound A) hBlockReduction (hSystemBound3 A) (hAs A) hA)

theorem subspace_full_assembly (hN : BoundedFormHeightFiniteness) (hP : FinitePlaceSupportOfUnitProducts) (hU : UnitSumFinitenessOfHeightBound)
    (hB : RatioFinitenessOfUnitSums) (hV : MinimalZeroSumDecomposition) (hC : CosetEquationAndClosureLaws)
    (hA : ExponentialZerosOfFiniteRatios) (hInput68 : ExponentialSumClosureLaws) (hW : MatrixExpansionOfClosureLaws) :
    MatrixProductZerosOfSubspaceBound := by
  intro hPremise6 K _ _ N k m B A G hADiagonalizable
  have hE := unit_equation_assembly hN hP hU hB hV hC hA hPremise6
  have hSolSet : {n : Fin k → ℤ | ∀ l, MvPolynomial.eval (fun x => interleavedMatrixPowerProduct B A n x.1 x.2) (G l) = 0}
      = ⋂ l, {n | MvPolynomial.eval (fun x => interleavedMatrixPowerProduct B A n x.1 x.2) (G l) = 0} := by
    ext n
    simp
  rw [hSolSet]
  refine hC.2.2 k (Fin m) _ fun l => ?_
  obtain ⟨r, a, β, h⟩ := hW hInput68 K N k B A hADiagonalizable (G l)
  have hl : {n : Fin k → ℤ | MvPolynomial.eval (fun x => interleavedMatrixPowerProduct B A n x.1 x.2) (G l) = 0}
      = {n | exponentialSum a β n = 0} := by
    ext n
    simp only [Set.mem_ofPred_eq, h n]
  rw [hl]
  exact hE K r k a β

end ArithmeticCore.Roth2.Subspace2
