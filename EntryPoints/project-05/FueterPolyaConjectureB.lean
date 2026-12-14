import Statements.FueterPolyaConjecture
import P.M90531

/-!
The proof identifies the public arithmetic constants with their imported counterparts by
unfolding definitions and rewriting previously established equalities, using recursion
for kappa18. It then transports the two imported rational results to the public rational
statement and combines them with the integer statement.

Source · project-05 · Statements.FueterPolyaConjectureProvedB · lines 1–202
-/

namespace ReadingEdition.FueterPolyaConjectureBAdapter

open w439130.v648205.w308999 renaming
  w906681 → importedNoRatPairing,
  w061301 → importedRatInjective,
  w131799 → importedSubspaceConstant,
  w036539 → importedSumOfTwoBounds,
  w971689 → importedTermsConstant,
  w574012 → importedNoRatPairingProof,
  w106459 → importedRatInjectiveBoundProof
open w439130.w949381 renaming
  w468242 → importedConstantSizeC
open w439130.E.w497490 renaming
  w472919 → importedComparisonConstant,
  w780137 → importedComparisonConstantDiagonal
open w439130.E renaming
  w933082 → importedAuxiliaryConstant,
  w815907 → importedConstantM,
  w305122 → importedConstantC,
  w295084 → importedConstantH,
  w963279 → importedDerivativeConstant,
  w858269 → importedConstantZero
open w439130 renaming
  w066321 → importedPrimitiveElementConstant,
  w148855 → importedNormFormConstant,
  w330191 → importedKappa1,
  w949398 → importedBlockSize
open w439130.v447140.v804606 renaming
  w420466 → importedKappa2,
  w087953 → importedKappa3,
  w780044 → importedKappa4,
  w818331 → importedKappa5,
  w051587 → importedKappa6,
  w530183 → importedKappa7,
  w786239 → importedKappa8,
  w852908 → importedKappa9,
  w907265 → importedKappa10,
  w493496 → importedKappa11,
  w391680 → importedKappa12,
  w851471 → importedKappa13,
  w376178 → importedKappa14,
  w710829 → importedKappa15,
  w457337 → importedKappa16,
  w540520 → importedKappa17,
  w494067 → importedKappa18,
  w970884 → importedKappa19,
  w823957 → importedKappa20,
  w951485 → importedKappa21,
  w898457 → importedKappa22,
  w712664 → importedKappa23,
  w326709 → importedKappa24,
  w465163 → importedKappa25,
  w248940 → importedKappa26,
  w435140 → importedKappa27,
  w854341 → importedKappa28,
  w135238 → importedKappa29,
  w761581 → importedKappa30,
  w893043 → importedKappa31,
  w426207 → importedKappa32,
  w326984 → importedKappa33,
  w029046 → importedKappa34,
  w004418 → importedKappa35,
  w112560 → importedKappa36,
  w235643 → importedKappa37,
  w414760 → importedKappa38,
  w662709 → importedKappa39,
  w645805 → importedKappa40,
  w994648 → importedKappa41

-- Both rational predicates agree definitionally with the predicates used by the
-- imported proofs.
theorem FueterPolyaRationalProof.rationalPredicatesEq :
    @FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.NoRatPairing = @importedNoRatPairing ∧
    @FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.RatInjective = @importedRatInjective :=
  ⟨rfl, rfl⟩

theorem FueterPolyaRationalProof.constantSizeCEq : @FueterPolyaConjecture.Arithmetic.ConstantTuple.constantSizeC = @importedConstantSizeC := rfl

theorem FueterPolyaRationalProof.comparisonConstantEq : @FueterPolyaConjecture.Arithmetic.BoundConstants.ConstantFamily.comparisonConstant = @importedComparisonConstant := rfl

-- Unfolding the diagonal specialization reduces its equality to that of the underlying
-- comparison constant.
theorem FueterPolyaRationalProof.comparisonConstantDiagonalEq : @FueterPolyaConjecture.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal = @importedComparisonConstantDiagonal := by
  delta FueterPolyaConjecture.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal importedComparisonConstantDiagonal
  rw [FueterPolyaRationalProof.comparisonConstantEq]

theorem FueterPolyaRationalProof.auxiliaryConstantEq : @FueterPolyaConjecture.Arithmetic.BoundConstants.auxiliaryConstant = @importedAuxiliaryConstant := rfl

theorem FueterPolyaRationalProof.constantMEq : @FueterPolyaConjecture.Arithmetic.BoundConstants.constantM = @importedConstantM := rfl

theorem FueterPolyaRationalProof.constantCEq : @FueterPolyaConjecture.Arithmetic.BoundConstants.constantC = @importedConstantC := by
  delta FueterPolyaConjecture.Arithmetic.BoundConstants.constantC importedConstantC
  rw [FueterPolyaRationalProof.constantSizeCEq]

theorem FueterPolyaRationalProof.constantHEq : @FueterPolyaConjecture.Arithmetic.BoundConstants.constantH = @importedConstantH := rfl

-- The derivative constant agrees once the three constituent constants M, C and H have
-- been identified.
theorem FueterPolyaRationalProof.derivativeConstantEq : @FueterPolyaConjecture.Arithmetic.BoundConstants.derivativeConstant = @importedDerivativeConstant := by
  delta FueterPolyaConjecture.Arithmetic.BoundConstants.derivativeConstant importedDerivativeConstant
  rw [FueterPolyaRationalProof.constantMEq, FueterPolyaRationalProof.constantCEq, FueterPolyaRationalProof.constantHEq]

-- The equality for constantZero combines the diagonal comparison, auxiliary and
-- derivative constant equalities.
theorem FueterPolyaRationalProof.constantZeroEq : @FueterPolyaConjecture.Arithmetic.BoundConstants.constantZero = @importedConstantZero := by
  delta FueterPolyaConjecture.Arithmetic.BoundConstants.constantZero importedConstantZero
  rw [FueterPolyaRationalProof.comparisonConstantDiagonalEq, FueterPolyaRationalProof.auxiliaryConstantEq, FueterPolyaRationalProof.derivativeConstantEq]

theorem FueterPolyaRationalProof.primitiveElementConstantEq : @FueterPolyaConjecture.Arithmetic.primitiveElementConstant = @importedPrimitiveElementConstant := rfl

theorem FueterPolyaRationalProof.normFormConstantEq : @FueterPolyaConjecture.Arithmetic.normFormConstant = @importedNormFormConstant := rfl

theorem FueterPolyaRationalProof.cRel : @FueterPolyaConjecture.Arithmetic.kappa1 = @importedKappa1 := rfl

-- The block size depends on the primitive element constant, the norm form constant and
-- kappa1.
theorem FueterPolyaRationalProof.blockSizeEq : @FueterPolyaConjecture.Arithmetic.blockSize = @importedBlockSize := by
  delta FueterPolyaConjecture.Arithmetic.blockSize importedBlockSize
  rw [FueterPolyaRationalProof.primitiveElementConstantEq, FueterPolyaRationalProof.normFormConstantEq, FueterPolyaRationalProof.cRel]

-- Establish the subspace constant equalities in dependency order so that later
-- definitions can reuse earlier results.
theorem FueterPolyaRationalProof.kappa2Eq : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa2 = @importedKappa2 := rfl

theorem FueterPolyaRationalProof.kappa3Eq : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa3 = @importedKappa3 := rfl

theorem FueterPolyaRationalProof.kappa4Eq : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa4 = @importedKappa4 := rfl

theorem FueterPolyaRationalProof.kappa5Eq : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa5 = @importedKappa5 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa5 importedKappa5
  rw [FueterPolyaRationalProof.kappa4Eq]

theorem FueterPolyaRationalProof.kappa6Eq : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa6 = @importedKappa6 := rfl

theorem FueterPolyaRationalProof.kappa7Eq : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa7 = @importedKappa7 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa7 importedKappa7
  rw [FueterPolyaRationalProof.kappa6Eq]

theorem FueterPolyaRationalProof.kappa8Eq : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa8 = @importedKappa8 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa8 importedKappa8
  rw [FueterPolyaRationalProof.kappa6Eq, FueterPolyaRationalProof.kappa7Eq]

theorem FueterPolyaRationalProof.kappa9Eq : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa9 = @importedKappa9 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa9 importedKappa9
  rw [FueterPolyaRationalProof.kappa8Eq]

theorem FueterPolyaRationalProof.kappa10Eq : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa10 = @importedKappa10 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa10 importedKappa10
  rw [FueterPolyaRationalProof.kappa6Eq, FueterPolyaRationalProof.kappa9Eq]

theorem FueterPolyaRationalProof.kappa11Eq : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa11 = @importedKappa11 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa11 importedKappa11
  rw [FueterPolyaRationalProof.kappa8Eq, FueterPolyaRationalProof.kappa9Eq]

theorem FueterPolyaRationalProof.kappa12Eq : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa12 = @importedKappa12 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa12 importedKappa12
  rw [FueterPolyaRationalProof.kappa5Eq, FueterPolyaRationalProof.kappa10Eq, FueterPolyaRationalProof.kappa11Eq]

theorem FueterPolyaRationalProof.kappa13Eq : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa13 = @importedKappa13 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa13 importedKappa13
  rw [FueterPolyaRationalProof.kappa8Eq, FueterPolyaRationalProof.kappa9Eq, FueterPolyaRationalProof.kappa10Eq]

theorem FueterPolyaRationalProof.kappa14Eq : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa14 = @importedKappa14 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa14 importedKappa14
  rw [FueterPolyaRationalProof.kappa8Eq, FueterPolyaRationalProof.kappa9Eq, FueterPolyaRationalProof.kappa12Eq]

theorem FueterPolyaRationalProof.kappa15Eq : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa15 = @importedKappa15 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa15 importedKappa15
  rw [FueterPolyaRationalProof.kappa5Eq, FueterPolyaRationalProof.kappa9Eq]

theorem FueterPolyaRationalProof.kappa16Eq : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa16 = @importedKappa16 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa16 importedKappa16
  rw [FueterPolyaRationalProof.kappa2Eq, FueterPolyaRationalProof.kappa10Eq, FueterPolyaRationalProof.kappa14Eq]

theorem FueterPolyaRationalProof.kappa17Eq : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa17 = @importedKappa17 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa17 importedKappa17
  rw [FueterPolyaRationalProof.kappa11Eq, FueterPolyaRationalProof.kappa12Eq, FueterPolyaRationalProof.kappa13Eq, FueterPolyaRationalProof.kappa16Eq]

-- The recursive definition of kappa18 requires separate comparisons at zero, at one and
-- at subsequent indices.
theorem FueterPolyaRationalProof.kappa18PointwiseEq (N q d t u : ℕ) : ∀ j : ℕ, FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa18 N q d t u j = importedKappa18 N q d t u j
  | 0 => by rw [FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa18, importedKappa18]
  | 1 => by rw [FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa18, importedKappa18, FueterPolyaRationalProof.kappa16Eq]
  -- At index j + 2 the recursive equality at j + 1 aligns the preceding term, leaving the
  -- equalities for kappa16 and kappa17.
  | j + 2 => by rw [FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa18, importedKappa18, FueterPolyaRationalProof.kappa18PointwiseEq N q d t u (j + 1), FueterPolyaRationalProof.kappa16Eq, FueterPolyaRationalProof.kappa17Eq]

theorem FueterPolyaRationalProof.kappa18Eq : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa18 = @importedKappa18 := by
  -- Function extensionality converts the pointwise comparison into an equality usable in
  -- later rewrites.
  funext N q d t u j
  exact FueterPolyaRationalProof.kappa18PointwiseEq N q d t u j

theorem FueterPolyaRationalProof.kappa19Eq : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa19 = @importedKappa19 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa19 importedKappa19
  rw [FueterPolyaRationalProof.kappa16Eq, FueterPolyaRationalProof.kappa17Eq, FueterPolyaRationalProof.kappa18Eq]

theorem FueterPolyaRationalProof.kappa20Eq : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa20 = @importedKappa20 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa20 importedKappa20
  rw [FueterPolyaRationalProof.kappa5Eq]

theorem FueterPolyaRationalProof.kappa21Eq : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa21 = @importedKappa21 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa21 importedKappa21
  rw [FueterPolyaRationalProof.kappa11Eq, FueterPolyaRationalProof.kappa13Eq, FueterPolyaRationalProof.kappa15Eq, FueterPolyaRationalProof.kappa20Eq]

-- Unfolding kappa22 exposes the previously identified constants, including the
-- recursive function kappa18.
theorem FueterPolyaRationalProof.kappa22Eq : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa22 = @importedKappa22 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa22 importedKappa22
  rw [FueterPolyaRationalProof.kappa5Eq, FueterPolyaRationalProof.kappa10Eq, FueterPolyaRationalProof.kappa11Eq, FueterPolyaRationalProof.kappa12Eq, FueterPolyaRationalProof.kappa13Eq, FueterPolyaRationalProof.kappa14Eq, FueterPolyaRationalProof.kappa15Eq, FueterPolyaRationalProof.kappa16Eq, FueterPolyaRationalProof.kappa17Eq, FueterPolyaRationalProof.kappa18Eq, FueterPolyaRationalProof.kappa19Eq, FueterPolyaRationalProof.kappa20Eq, FueterPolyaRationalProof.kappa21Eq]

theorem FueterPolyaRationalProof.kappa23Eq : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa23 = @importedKappa23 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa23 importedKappa23
  rw [FueterPolyaRationalProof.kappa5Eq, FueterPolyaRationalProof.kappa13Eq, FueterPolyaRationalProof.kappa15Eq]

theorem FueterPolyaRationalProof.kappa24Eq : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa24 = @importedKappa24 := rfl

theorem FueterPolyaRationalProof.kappa25Eq : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa25 = @importedKappa25 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa25 importedKappa25
  rw [FueterPolyaRationalProof.kappa13Eq, FueterPolyaRationalProof.kappa24Eq]

theorem FueterPolyaRationalProof.kappa26Eq : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa26 = @importedKappa26 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa26 importedKappa26
  rw [FueterPolyaRationalProof.kappa3Eq, FueterPolyaRationalProof.kappa5Eq, FueterPolyaRationalProof.kappa15Eq, FueterPolyaRationalProof.kappa20Eq]

theorem FueterPolyaRationalProof.kappa27Eq : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa27 = @importedKappa27 := rfl

theorem FueterPolyaRationalProof.kappa28Eq : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa28 = @importedKappa28 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa28 importedKappa28
  rw [FueterPolyaRationalProof.kappa23Eq, FueterPolyaRationalProof.kappa25Eq, FueterPolyaRationalProof.kappa26Eq, FueterPolyaRationalProof.kappa27Eq]

theorem FueterPolyaRationalProof.kappa29Eq : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa29 = @importedKappa29 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa29 importedKappa29
  rw [FueterPolyaRationalProof.kappa22Eq]

theorem FueterPolyaRationalProof.kappa30Eq : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa30 = @importedKappa30 := rfl

theorem FueterPolyaRationalProof.kappa31Eq : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa31 = @importedKappa31 := rfl

theorem FueterPolyaRationalProof.kappa32Eq : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa32 = @importedKappa32 := rfl

theorem FueterPolyaRationalProof.kappa33Eq : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa33 = @importedKappa33 := rfl

theorem FueterPolyaRationalProof.kappa34Eq : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa34 = @importedKappa34 := rfl

theorem FueterPolyaRationalProof.kappa35Eq : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa35 = @importedKappa35 := rfl

theorem FueterPolyaRationalProof.kappa36Eq : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa36 = @importedKappa36 := rfl

theorem FueterPolyaRationalProof.kappa37Eq : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa37 = @importedKappa37 := rfl

theorem FueterPolyaRationalProof.kappa38Eq : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa38 = @importedKappa38 := rfl

-- The definition of kappa39 specializes kappa38 using kappa37 and the zero function.
theorem FueterPolyaRationalProof.kappa39Eq : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa39 = @importedKappa39 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa39 importedKappa39
  rw [FueterPolyaRationalProof.kappa37Eq, FueterPolyaRationalProof.kappa38Eq]

theorem FueterPolyaRationalProof.kappa40Eq : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa40 = @importedKappa40 := rfl

-- The height threshold kappa41 combines the earlier arithmetic bounds with the subspace
-- constants kappa28 through kappa31.
theorem FueterPolyaRationalProof.kappa41Eq : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa41 = @importedKappa41 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa41 importedKappa41
  rw [FueterPolyaRationalProof.constantZeroEq, FueterPolyaRationalProof.blockSizeEq, FueterPolyaRationalProof.kappa28Eq, FueterPolyaRationalProof.kappa29Eq, FueterPolyaRationalProof.kappa30Eq, FueterPolyaRationalProof.kappa31Eq]

-- Rewriting the constituent functions identifies the composite subspace bound used in
-- the rational case.
theorem FueterPolyaRationalProof.subspaceConstantEq : @FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.subspaceConstant = @importedSubspaceConstant := by
  delta FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.subspaceConstant importedSubspaceConstant
  rw [FueterPolyaRationalProof.kappa32Eq, FueterPolyaRationalProof.kappa33Eq, FueterPolyaRationalProof.kappa34Eq, FueterPolyaRationalProof.kappa35Eq, FueterPolyaRationalProof.kappa36Eq, FueterPolyaRationalProof.kappa39Eq, FueterPolyaRationalProof.kappa40Eq, FueterPolyaRationalProof.kappa41Eq]

theorem FueterPolyaRationalProof.sumOfTwoBoundsEq : @FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.sumOfTwoBounds = @importedSumOfTwoBounds := rfl

-- The term bound is the sum of the subspace bounds at arguments (2, 1, 0) and (3, 1,
-- 0).
theorem FueterPolyaRationalProof.termsConst : @FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.termsConst = @importedTermsConstant := by
  delta FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.termsConst importedTermsConstant
  rw [FueterPolyaRationalProof.subspaceConstantEq, FueterPolyaRationalProof.sumOfTwoBoundsEq]

-- At the imported term bound the rational statement is definitionally the conjunction
-- of the two imported theorem types.
theorem FueterPolyaRationalProof.rationalStatementAtImportedConstantEq :
    FueterPolyaConjecture.RationalStatement importedTermsConstant = ((type_of% @importedNoRatPairingProof) ∧
      (type_of% @importedRatInjectiveBoundProof)) :=
  rfl

theorem FueterPolyaRationalProof.rationalCaseEqImportedConjunction :
    FueterPolyaConjecture.RationalCase = ((type_of% @importedNoRatPairingProof) ∧
      (type_of% @importedRatInjectiveBoundProof)) :=
  -- Applying congruence to RationalStatement transports the equality of term bounds to an
  -- equality of propositions.
  (congrArg FueterPolyaConjecture.RationalStatement FueterPolyaRationalProof.termsConst).trans FueterPolyaRationalProof.rationalStatementAtImportedConstantEq

theorem FueterPolyaRationalProof.proveRationalCase : FueterPolyaConjecture.RationalCase :=
  -- The reverse implication of the proposition equality converts the two imported proofs
  -- into a proof of RationalCase.
  FueterPolyaRationalProof.rationalCaseEqImportedConjunction.mpr ⟨@importedNoRatPairingProof, @importedRatInjectiveBoundProof⟩

-- The full statement follows by adjoining the established rational case to the assumed
-- integer statement.
theorem FueterPolyaRationalProof.proveFueterPolyaFromIntegerStatement (h : FueterPolyaConjecture.IntegerStatement) : FueterPolyaConjecture.Statement :=
  ⟨h, FueterPolyaRationalProof.proveRationalCase⟩

end ReadingEdition.FueterPolyaConjectureBAdapter
