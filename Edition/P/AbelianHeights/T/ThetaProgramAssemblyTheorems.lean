/- Reading edition
Combines named intermediate statements about symplectic actions, reduction theory, theta
function spaces, nonvanishing and filtrations into successively stronger conclusions of
the overall theta function program.
-/

module
public import P.AbelianHeights.T.ThetaWronskianAndImageClosure

@[expose] public section

namespace ArithmeticCore.AbelianHeights2

theorem reduction_theory_of_inputs (hA : symplecticActionWellDefined2) (hM : minkowskiReductionExists)
    (hD : maxImDetAttained) (hR : reductionFromMinkowski) : siegelReductionExists :=
  hR hA hM hD

theorem theta_space_of_inputs (hA : symplecticActionWellDefined2)
    (hRigid : thetaCharacteristicIsTheta) (hS : thetaFunctionsSpannedByBasis2) (hN : thetaFunctionNonvanishing)
    (hT : thetaTransformationAssembly) : thetaFunctionTransformationLaw :=
  hT hA hRigid hS hN

theorem modular_estimate_of_inputs (hA : symplecticActionWellDefined2) (hM : minkowskiReductionExists)
    (hD : maxImDetAttained) (hR : reductionFromMinkowski) (h₁ : thetaCharacteristicIsTheta) (h₂ : thetaFunctionsSpannedByBasis2)
    (h₃ : thetaProductAdditionFormula) (h₄ : reducedGaussianTailDomination) (h₅ : reducedSurjectivityFromBasis)
    (hT : thetaLevelTransformation) (hP : surjectivityFromReduction) : thetaProductSurjectivity :=
  hP hA (reduction_theory_of_inputs hA hM hD hR) (h₅ h₁ h₂ h₃ h₄) hT

theorem frame_nonvanishing_assembly (hA : symplecticActionWellDefined2)
    (hM : minkowskiReductionExists) (hD : maxImDetAttained) (hR : reductionFromMinkowski)
    (hRigid : thetaCharacteristicIsTheta) (hSymmetry2 : thetaFunctionsSpannedByBasis2) (hN : thetaFunctionNonvanishing) (hT : thetaTransformationAssembly)
    (hS : thetaConstantLocalSmoothness) (hSeparation6 : reducedFrameNonvanishing)
    (hFinite34 : frameInvarianceReduction) (hF : frameNonvanishingReduction) :
    frameNonvanishing :=
  hF hA (reduction_theory_of_inputs hA hM hD hR) hSeparation6
    (hFinite34 hA (theta_space_of_inputs hA hRigid hSymmetry2 hN hT) hS)

theorem algebraicity_assembly (hA : symplecticActionWellDefined2) (hM : minkowskiReductionExists)
    (hD : maxImDetAttained) (hR : reductionFromMinkowski) (hRigid : thetaCharacteristicIsTheta) (hSymmetry2 : thetaFunctionsSpannedByBasis2)
    (hN : thetaFunctionNonvanishing) (hT : thetaTransformationAssembly)
    (hS : thetaConstantLocalSmoothness) (hSeparation6 : reducedFrameNonvanishing)
    (hFinite34 : frameInvarianceReduction) (hF : frameNonvanishingReduction)
    (hExistsT : reducedThetaUniformBounds) (hC : coneClosureReduction) (hP : primeIdealReduction)
    (hAnalytic30 : thetaAlgebraicDependence) (hG : PrimitivePresentationExists) (hDataZ : DiscriminantNonvanishingDense)
    (hH : PolynomialComplementConnected2) (hL : PolynomialGrowthIsPolynomial)
    (hMCast2 : SeparableCoverConnectivityReduction) (hI : ImmersionImageOpenInZeroLocus) (hReach : coneConstructionReduction) :
    coneFromIdealWithMonomial :=
  hReach (hP hS) hAnalytic30
    (frame_nonvanishing_assembly hA hM hD hR hRigid hSymmetry2 hN hT hS hSeparation6 hFinite34 hF) hS
    (hC hA (reduction_theory_of_inputs hA hM hD hR)
      (theta_space_of_inputs hA hRigid hSymmetry2 hN hT) hS hExistsT) hG hDataZ (hMCast2 hH hL) hI

theorem apply_filtration_input (hH : levelTwoThetaNonvanishing)
    (hO : monomialNonzeroReduction) : completeSystemMonomialNonzero :=
  hO hH

theorem full_pipeline_assembly (hA : symplecticActionWellDefined2) (hM : minkowskiReductionExists)
    (hD : maxImDetAttained) (hR : reductionFromMinkowski) (hRigid : thetaCharacteristicIsTheta) (hSymmetry2 : thetaFunctionsSpannedByBasis2)
    (hN : thetaFunctionNonvanishing) (hT : thetaTransformationAssembly)
    (hS : thetaConstantLocalSmoothness) (hSeparation6 : reducedFrameNonvanishing)
    (hFinite34 : frameInvarianceReduction) (hF : frameNonvanishingReduction)
    (hExistsT : reducedThetaUniformBounds) (hSmooth15 : levelTwoThetaNonvanishing) (hImage18 : PerturbedThetaSmoothness)
    (hZBound7 : ReducedWronskianNonvanishing) (hDataZ : WronskianNonvanishingReduction)
    (hBC : ClosureRecoveryReduction) (hRelEq4 : SmoothnessImpliesIdealPrime)
    (hComparison20 : ThetaImageAlgebraicDependence) (hG : PrimitivePresentationExists)
    (hGeneric4 : DiscriminantNonvanishingDense) (hH : PolynomialComplementConnected2)
    (hL : PolynomialGrowthIsPolynomial) (hMCast2 : SeparableCoverConnectivityReduction) (hI : ImmersionImageOpenInZeroLocus)
    (hReach : ZariskiRecoveryAssembly) : ZariskiClosureCharacteristicRecovery :=
  hReach (hRelEq4 hImage18) hComparison20
    (frame_nonvanishing_assembly hA hM hD hR hRigid hSymmetry2 hN hT hS hSeparation6 hFinite34 hF)
    (hDataZ hA (reduction_theory_of_inputs hA hM hD hR)
      (theta_space_of_inputs hA hRigid hSymmetry2 hN hT) hImage18 hZBound7) hS hImage18
    (hBC hA (reduction_theory_of_inputs hA hM hD hR)
      (theta_space_of_inputs hA hRigid hSymmetry2 hN hT) hImage18 hExistsT hSmooth15)
    hG hGeneric4 (hMCast2 hH hL) hI

end ArithmeticCore.AbelianHeights2
