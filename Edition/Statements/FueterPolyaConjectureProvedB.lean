/- Reading edition
The proof identifies the public arithmetic constants with their imported counterparts by
unfolding definitions and rewriting previously established equalities, using recursion for
kappa18. It then transports the two imported rational results to the public rational
statement and combines them with the integer statement.
-/

import Statements.FueterPolyaConjecture
import P.Arithmetic.R.RationalPairingConclusions

theorem FueterPolyaRationalProof.definitions_eq :
    @FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.NoRatPairing = @_root_.ArithmeticCore.Deduction2.RationalValues2.NoPolynomialRationalPairing ∧
    @FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.RatInjective = @_root_.ArithmeticCore.Deduction2.RationalValues2.OddPowerInjectionAbove :=
  ⟨rfl, rfl⟩

theorem FueterPolyaRationalProof.importedConstantSizeC : @FueterPolyaConjecture.Arithmetic.ConstantTuple.constantSizeC = @_root_.ArithmeticCore.ConstantTuple2.importedConstantSizeC := rfl

theorem FueterPolyaRationalProof.importedComparisonConstant : @FueterPolyaConjecture.Arithmetic.BoundConstants.ConstantFamily.comparisonConstant = @_root_.ArithmeticCore.E.UniformDimensionBounds.importedComparisonConstant := rfl

theorem FueterPolyaRationalProof.importedComparisonConstantDiagonal : @FueterPolyaConjecture.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal = @_root_.ArithmeticCore.E.UniformDimensionBounds.importedComparisonConstantDiagonal := by
  delta FueterPolyaConjecture.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal _root_.ArithmeticCore.E.UniformDimensionBounds.importedComparisonConstantDiagonal
  rw [FueterPolyaRationalProof.importedComparisonConstant]

theorem FueterPolyaRationalProof.importedAuxiliaryConstant : @FueterPolyaConjecture.Arithmetic.BoundConstants.auxiliaryConstant = @_root_.ArithmeticCore.E.importedAuxiliaryConstant := rfl

theorem FueterPolyaRationalProof.importedConstantM : @FueterPolyaConjecture.Arithmetic.BoundConstants.constantM = @_root_.ArithmeticCore.E.importedConstantM := rfl

theorem FueterPolyaRationalProof.importedConstantC : @FueterPolyaConjecture.Arithmetic.BoundConstants.constantC = @_root_.ArithmeticCore.E.importedConstantC := by
  delta FueterPolyaConjecture.Arithmetic.BoundConstants.constantC _root_.ArithmeticCore.E.importedConstantC
  rw [FueterPolyaRationalProof.importedConstantSizeC]

theorem FueterPolyaRationalProof.constantH2 : @FueterPolyaConjecture.Arithmetic.BoundConstants.constantH = @_root_.ArithmeticCore.E.constantH2 := rfl

theorem FueterPolyaRationalProof.importedDerivativeConstant : @FueterPolyaConjecture.Arithmetic.BoundConstants.derivativeConstant = @_root_.ArithmeticCore.E.importedDerivativeConstant := by
  delta FueterPolyaConjecture.Arithmetic.BoundConstants.derivativeConstant _root_.ArithmeticCore.E.importedDerivativeConstant
  rw [FueterPolyaRationalProof.importedConstantM, FueterPolyaRationalProof.importedConstantC, FueterPolyaRationalProof.constantH2]

theorem FueterPolyaRationalProof.importedConstantZero : @FueterPolyaConjecture.Arithmetic.BoundConstants.constantZero = @_root_.ArithmeticCore.E.importedConstantZero := by
  delta FueterPolyaConjecture.Arithmetic.BoundConstants.constantZero _root_.ArithmeticCore.E.importedConstantZero
  rw [FueterPolyaRationalProof.importedComparisonConstantDiagonal, FueterPolyaRationalProof.importedAuxiliaryConstant, FueterPolyaRationalProof.importedDerivativeConstant]

theorem FueterPolyaRationalProof.importedPrimitiveElementConstant : @FueterPolyaConjecture.Arithmetic.primitiveElementConstant = @_root_.ArithmeticCore.importedPrimitiveElementConstant := rfl

theorem FueterPolyaRationalProof.importedNormFormConstant : @FueterPolyaConjecture.Arithmetic.normFormConstant = @_root_.ArithmeticCore.importedNormFormConstant := rfl

theorem FueterPolyaRationalProof.cRel : @FueterPolyaConjecture.Arithmetic.kappa1 = @_root_.ArithmeticCore.importedCRel := rfl

theorem FueterPolyaRationalProof.importedBlockSize : @FueterPolyaConjecture.Arithmetic.blockSize = @_root_.ArithmeticCore.importedBlockSize := by
  delta FueterPolyaConjecture.Arithmetic.blockSize _root_.ArithmeticCore.importedBlockSize
  rw [FueterPolyaRationalProof.importedPrimitiveElementConstant, FueterPolyaRationalProof.importedNormFormConstant, FueterPolyaRationalProof.cRel]

theorem FueterPolyaRationalProof.importedKappa2 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa2 = @_root_.ArithmeticCore.Roth2.Subspace2.importedKappa2 := rfl

theorem FueterPolyaRationalProof.discriminantHeightConstant : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa3 = @_root_.ArithmeticCore.Roth2.Subspace2.discriminantHeightConstant := rfl

theorem FueterPolyaRationalProof.baseScale3 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa4 = @_root_.ArithmeticCore.Roth2.Subspace2.baseScale3 := rfl

theorem FueterPolyaRationalProof.rankBound2 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa5 = @_root_.ArithmeticCore.Roth2.Subspace2.rankBound2 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa5 _root_.ArithmeticCore.Roth2.Subspace2.rankBound2
  rw [FueterPolyaRationalProof.baseScale3]

theorem FueterPolyaRationalProof.logSizeBound3 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa6 = @_root_.ArithmeticCore.Roth2.Subspace2.logSizeBound3 := rfl

theorem FueterPolyaRationalProof.auxCount3 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa7 = @_root_.ArithmeticCore.Roth2.Subspace2.auxCount3 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa7 _root_.ArithmeticCore.Roth2.Subspace2.auxCount3
  rw [FueterPolyaRationalProof.logSizeBound3]

theorem FueterPolyaRationalProof.logOffset2 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa8 = @_root_.ArithmeticCore.Roth2.Subspace2.logOffset2 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa8 _root_.ArithmeticCore.Roth2.Subspace2.logOffset2
  rw [FueterPolyaRationalProof.logSizeBound3, FueterPolyaRationalProof.auxCount3]

theorem FueterPolyaRationalProof.exponentScale : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa9 = @_root_.ArithmeticCore.Roth2.Subspace2.exponentScale := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa9 _root_.ArithmeticCore.Roth2.Subspace2.exponentScale
  rw [FueterPolyaRationalProof.logOffset2]

theorem FueterPolyaRationalProof.wittLength : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa10 = @_root_.ArithmeticCore.Roth2.Subspace2.wittLength := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa10 _root_.ArithmeticCore.Roth2.Subspace2.wittLength
  rw [FueterPolyaRationalProof.logSizeBound3, FueterPolyaRationalProof.exponentScale]

theorem FueterPolyaRationalProof.heightParam2 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa11 = @_root_.ArithmeticCore.Roth2.Subspace2.heightParam2 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa11 _root_.ArithmeticCore.Roth2.Subspace2.heightParam2
  rw [FueterPolyaRationalProof.logOffset2, FueterPolyaRationalProof.exponentScale]

theorem FueterPolyaRationalProof.relationDegree : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa12 = @_root_.ArithmeticCore.Roth2.Subspace2.relationDegree := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa12 _root_.ArithmeticCore.Roth2.Subspace2.relationDegree
  rw [FueterPolyaRationalProof.rankBound2, FueterPolyaRationalProof.wittLength, FueterPolyaRationalProof.heightParam2]

theorem FueterPolyaRationalProof.approxDenominator : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa13 = @_root_.ArithmeticCore.Roth2.Subspace2.approxDenominator := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa13 _root_.ArithmeticCore.Roth2.Subspace2.approxDenominator
  rw [FueterPolyaRationalProof.logOffset2, FueterPolyaRationalProof.exponentScale, FueterPolyaRationalProof.wittLength]

theorem FueterPolyaRationalProof.degreeProduct : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa14 = @_root_.ArithmeticCore.Roth2.Subspace2.degreeProduct := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa14 _root_.ArithmeticCore.Roth2.Subspace2.degreeProduct
  rw [FueterPolyaRationalProof.logOffset2, FueterPolyaRationalProof.exponentScale, FueterPolyaRationalProof.relationDegree]

theorem FueterPolyaRationalProof.maxExponent2 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa15 = @_root_.ArithmeticCore.Roth2.Subspace2.maxExponent2 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa15 _root_.ArithmeticCore.Roth2.Subspace2.maxExponent2
  rw [FueterPolyaRationalProof.rankBound2, FueterPolyaRationalProof.exponentScale]

theorem FueterPolyaRationalProof.importedOrder : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa16 = @_root_.ArithmeticCore.Roth2.Subspace2.importedOrder := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa16 _root_.ArithmeticCore.Roth2.Subspace2.importedOrder
  rw [FueterPolyaRationalProof.importedKappa2, FueterPolyaRationalProof.wittLength, FueterPolyaRationalProof.degreeProduct]

theorem FueterPolyaRationalProof.degreeIncrement : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa17 = @_root_.ArithmeticCore.Roth2.Subspace2.degreeIncrement := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa17 _root_.ArithmeticCore.Roth2.Subspace2.degreeIncrement
  rw [FueterPolyaRationalProof.heightParam2, FueterPolyaRationalProof.relationDegree, FueterPolyaRationalProof.approxDenominator, FueterPolyaRationalProof.importedOrder]

theorem FueterPolyaRationalProof.kappa18PointwiseEq (N q d t u : ℕ) : ∀ j : ℕ, FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa18 N q d t u j = _root_.ArithmeticCore.Roth2.Subspace2.degreeSeq N q d t u j
  | 0 => by rw [FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa18, _root_.ArithmeticCore.Roth2.Subspace2.degreeSeq]
  | 1 => by rw [FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa18, _root_.ArithmeticCore.Roth2.Subspace2.degreeSeq, FueterPolyaRationalProof.importedOrder]
  | j + 2 => by rw [FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa18, _root_.ArithmeticCore.Roth2.Subspace2.degreeSeq, FueterPolyaRationalProof.kappa18PointwiseEq N q d t u (j + 1), FueterPolyaRationalProof.importedOrder, FueterPolyaRationalProof.degreeIncrement]

theorem FueterPolyaRationalProof.degreeSeq : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa18 = @_root_.ArithmeticCore.Roth2.Subspace2.degreeSeq := by
  funext N q d t u j
  exact FueterPolyaRationalProof.kappa18PointwiseEq N q d t u j

theorem FueterPolyaRationalProof.slotDegreeBound : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa19 = @_root_.ArithmeticCore.Roth2.Subspace2.slotDegreeBound := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa19 _root_.ArithmeticCore.Roth2.Subspace2.slotDegreeBound
  rw [FueterPolyaRationalProof.importedOrder, FueterPolyaRationalProof.degreeIncrement, FueterPolyaRationalProof.degreeSeq]

theorem FueterPolyaRationalProof.controlCount : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa20 = @_root_.ArithmeticCore.Roth2.Subspace2.controlCount := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa20 _root_.ArithmeticCore.Roth2.Subspace2.controlCount
  rw [FueterPolyaRationalProof.rankBound2]

theorem FueterPolyaRationalProof.heightCap : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa21 = @_root_.ArithmeticCore.Roth2.Subspace2.heightCap := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa21 _root_.ArithmeticCore.Roth2.Subspace2.heightCap
  rw [FueterPolyaRationalProof.heightParam2, FueterPolyaRationalProof.approxDenominator, FueterPolyaRationalProof.maxExponent2, FueterPolyaRationalProof.controlCount]

theorem FueterPolyaRationalProof.totalSize : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa22 = @_root_.ArithmeticCore.Roth2.Subspace2.totalSize := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa22 _root_.ArithmeticCore.Roth2.Subspace2.totalSize
  rw [FueterPolyaRationalProof.rankBound2, FueterPolyaRationalProof.wittLength, FueterPolyaRationalProof.heightParam2, FueterPolyaRationalProof.relationDegree, FueterPolyaRationalProof.approxDenominator, FueterPolyaRationalProof.degreeProduct, FueterPolyaRationalProof.maxExponent2, FueterPolyaRationalProof.importedOrder, FueterPolyaRationalProof.degreeIncrement, FueterPolyaRationalProof.degreeSeq, FueterPolyaRationalProof.slotDegreeBound, FueterPolyaRationalProof.controlCount, FueterPolyaRationalProof.heightCap]

theorem FueterPolyaRationalProof.kappa23_2 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa23 = @_root_.ArithmeticCore.Roth2.Subspace2.kappa23_2 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa23 _root_.ArithmeticCore.Roth2.Subspace2.kappa23_2
  rw [FueterPolyaRationalProof.rankBound2, FueterPolyaRationalProof.approxDenominator, FueterPolyaRationalProof.maxExponent2]

theorem FueterPolyaRationalProof.kappa24_2 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa24 = @_root_.ArithmeticCore.Roth2.Subspace2.kappa24_2 := rfl

theorem FueterPolyaRationalProof.kappa25_2 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa25 = @_root_.ArithmeticCore.Roth2.Subspace2.kappa25_2 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa25 _root_.ArithmeticCore.Roth2.Subspace2.kappa25_2
  rw [FueterPolyaRationalProof.approxDenominator, FueterPolyaRationalProof.kappa24_2]

theorem FueterPolyaRationalProof.kappa26_2 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa26 = @_root_.ArithmeticCore.Roth2.Subspace2.kappa26_2 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa26 _root_.ArithmeticCore.Roth2.Subspace2.kappa26_2
  rw [FueterPolyaRationalProof.discriminantHeightConstant, FueterPolyaRationalProof.rankBound2, FueterPolyaRationalProof.maxExponent2, FueterPolyaRationalProof.controlCount]

theorem FueterPolyaRationalProof.kappa27_2 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa27 = @_root_.ArithmeticCore.Roth2.Subspace2.kappa27_2 := rfl

theorem FueterPolyaRationalProof.compositeKappa : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa28 = @_root_.ArithmeticCore.Roth2.Subspace2.compositeKappa := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa28 _root_.ArithmeticCore.Roth2.Subspace2.compositeKappa
  rw [FueterPolyaRationalProof.kappa23_2, FueterPolyaRationalProof.kappa25_2, FueterPolyaRationalProof.kappa26_2, FueterPolyaRationalProof.kappa27_2]

theorem FueterPolyaRationalProof.importedKappa29 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa29 = @_root_.ArithmeticCore.Roth2.Subspace2.importedKappa29 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa29 _root_.ArithmeticCore.Roth2.Subspace2.importedKappa29
  rw [FueterPolyaRationalProof.totalSize]

theorem FueterPolyaRationalProof.kappa30_2 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa30 = @_root_.ArithmeticCore.Roth2.Subspace2.kappa30_2 := rfl

theorem FueterPolyaRationalProof.blockPrimeSelectionBound : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa31 = @_root_.ArithmeticCore.Roth2.Subspace2.blockPrimeSelectionBound := rfl

theorem FueterPolyaRationalProof.integralApproximationDegreeFactor : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa32 = @_root_.ArithmeticCore.Roth2.Subspace2.integralApproximationDegreeFactor := rfl

theorem FueterPolyaRationalProof.reducedBasisConstant : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa33 = @_root_.ArithmeticCore.Roth2.Subspace2.reducedBasisConstant := rfl

theorem FueterPolyaRationalProof.secondMinkowskiConstant : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa34 = @_root_.ArithmeticCore.Roth2.Subspace2.secondMinkowskiConstant := rfl

theorem FueterPolyaRationalProof.wedgeRigidityConstant : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa35 = @_root_.ArithmeticCore.Roth2.Subspace2.wedgeRigidityConstant := rfl

theorem FueterPolyaRationalProof.integralPointScalingConstant : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa36 = @_root_.ArithmeticCore.Roth2.Subspace2.integralPointScalingConstant := rfl

theorem FueterPolyaRationalProof.wedgeHeightBoundConstant : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa37 = @_root_.ArithmeticCore.Roth2.Subspace2.wedgeHeightBoundConstant := rfl

theorem FueterPolyaRationalProof.exceptionalSubspaceThreshold : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa38 = @_root_.ArithmeticCore.Roth2.Subspace2.exceptionalSubspaceThreshold := rfl

theorem FueterPolyaRationalProof.importedKappa39 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa39 = @_root_.ArithmeticCore.Roth2.Subspace2.importedKappa39 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa39 _root_.ArithmeticCore.Roth2.Subspace2.importedKappa39
  rw [FueterPolyaRationalProof.wedgeHeightBoundConstant, FueterPolyaRationalProof.exceptionalSubspaceThreshold]

theorem FueterPolyaRationalProof.kappa40_2 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa40 = @_root_.ArithmeticCore.Roth2.Subspace2.kappa40_2 := rfl

theorem FueterPolyaRationalProof.importedKappa41 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa41 = @_root_.ArithmeticCore.Roth2.Subspace2.importedKappa41 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa41 _root_.ArithmeticCore.Roth2.Subspace2.importedKappa41
  rw [FueterPolyaRationalProof.importedConstantZero, FueterPolyaRationalProof.importedBlockSize, FueterPolyaRationalProof.compositeKappa, FueterPolyaRationalProof.importedKappa29, FueterPolyaRationalProof.kappa30_2, FueterPolyaRationalProof.blockPrimeSelectionBound]

theorem FueterPolyaRationalProof.importedSubspaceConstant : @FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.subspaceConstant = @_root_.ArithmeticCore.Deduction2.RationalValues2.importedSubspaceConstant := by
  delta FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.subspaceConstant _root_.ArithmeticCore.Deduction2.RationalValues2.importedSubspaceConstant
  rw [FueterPolyaRationalProof.integralApproximationDegreeFactor, FueterPolyaRationalProof.reducedBasisConstant, FueterPolyaRationalProof.secondMinkowskiConstant, FueterPolyaRationalProof.wedgeRigidityConstant, FueterPolyaRationalProof.integralPointScalingConstant, FueterPolyaRationalProof.importedKappa39, FueterPolyaRationalProof.kappa40_2, FueterPolyaRationalProof.importedKappa41]

theorem FueterPolyaRationalProof.importedSumOfTwoBounds : @FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.sumOfTwoBounds = @_root_.ArithmeticCore.Deduction2.RationalValues2.importedSumOfTwoBounds := rfl

theorem FueterPolyaRationalProof.termsConst : @FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.termsConst = @_root_.ArithmeticCore.Deduction2.RationalValues2.importedTermsConstant := by
  delta FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.termsConst _root_.ArithmeticCore.Deduction2.RationalValues2.importedTermsConstant
  rw [FueterPolyaRationalProof.importedSubspaceConstant, FueterPolyaRationalProof.importedSumOfTwoBounds]

theorem FueterPolyaRationalProof.rationalStatementAtImportedConstantEq :
    FueterPolyaConjecture.RationalStatement _root_.ArithmeticCore.Deduction2.RationalValues2.importedTermsConstant = ((type_of% @ArithmeticCore.Deduction2.RationalValues2.importedNoRatPairingProof) ∧
      (type_of% @ArithmeticCore.Deduction2.RationalValues2.importedRatInjectiveBoundProof)) :=
  rfl

theorem FueterPolyaRationalProof.target_matches :
    FueterPolyaConjecture.RationalCase = ((type_of% @ArithmeticCore.Deduction2.RationalValues2.importedNoRatPairingProof) ∧
      (type_of% @ArithmeticCore.Deduction2.RationalValues2.importedRatInjectiveBoundProof)) :=
  (congrArg FueterPolyaConjecture.RationalStatement FueterPolyaRationalProof.termsConst).trans FueterPolyaRationalProof.rationalStatementAtImportedConstantEq

theorem FueterPolyaRationalProof.published_result : FueterPolyaConjecture.RationalCase :=
  FueterPolyaRationalProof.target_matches.mpr ⟨@ArithmeticCore.Deduction2.RationalValues2.importedNoRatPairingProof, @ArithmeticCore.Deduction2.RationalValues2.importedRatInjectiveBoundProof⟩

theorem FueterPolyaRationalProof.proveFueterPolyaFromIntegerStatement (h : FueterPolyaConjecture.IntegerStatement) : FueterPolyaConjecture.Statement :=
  ⟨h, FueterPolyaRationalProof.published_result⟩
