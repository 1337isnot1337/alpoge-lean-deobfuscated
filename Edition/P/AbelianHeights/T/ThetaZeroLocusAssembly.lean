/- Reading edition
Combines a large family of theta, Jacobian, closure, and dimension inputs to describe the
zero locus on the nonvanishing locus, then deduces a further zero-locus consequence.
-/

module
public import P.AbelianHeights.T.ThetaProgramAssemblyTheorems
public import P.AbelianHeights.T.ThetaFrameConeIdealAndClosure

@[expose] public section

namespace ArithmeticCore.AbelianHeights2

theorem zero_locus_nonvanishing_of_inputs (hA : symplecticActionWellDefined2) (hM : minkowskiReductionExists)
    (hD : maxImDetAttained) (hR : reductionFromMinkowski) (hRigid : thetaCharacteristicIsTheta)
    (hSymmetry2 : thetaFunctionsSpannedByBasis2) (hN : thetaFunctionNonvanishing) (hT : thetaTransformationAssembly)
    (hS : thetaConstantLocalSmoothness) (hSeparation6 : reducedFrameNonvanishing)
    (hFinite34 : frameInvarianceReduction) (hF : frameNonvanishingReduction)
    (hExistsT : reducedThetaUniformBounds) (hStructInput : frameValuesSmooth) (hSecondInput5 : thetaFrameTransformationLaw)
    (hJC : closureFromInputs) (hJP : primeIdealFromSmoothness) (hUniformTheta : WeightedDimensionBound)
    (hFirstInput3 : algebraicDependenceFromDimBound) (hG : PrimitivePresentationExists)
    (hGeneric4 : DiscriminantNonvanishingDense) (hH : PolynomialComplementConnected2)
    (hL : PolynomialGrowthIsPolynomial) (hMCast2 : SeparableCoverConnectivityReduction) (hI : ImmersionImageOpenInZeroLocus)
    (hReach : zeroLocusFromInputs) : zeroLocusOnNonvanishingLocus :=
  hReach (hJP hS hStructInput) (hFirstInput3 hUniformTheta)
    (frame_nonvanishing_assembly hA hM hD hR hRigid hSymmetry2 hN hT hS hSeparation6 hFinite34 hF) hS hStructInput
    (hJC hA (reduction_theory_of_inputs hA hM hD hR) hSecondInput5 hS hStructInput hExistsT) hG hGeneric4 (hMCast2 hH hL) hI

theorem zero_locus_description_of_inputs (hIndexJ : zeroLocusOnNonvanishingLocus) (hH : levelTwoThetaNonvanishing)
    (hC : monomialNonzeroReduction) (hO : zeroLocusDescriptionConsequence) : GenericPointsAreThetaValues :=
  hO hIndexJ (apply_filtration_input hH hC)

end ArithmeticCore.AbelianHeights2
