/- Reading edition
Combines bounded relation data, vanishing assignments and auxiliary estimates to derive
the factorization statement, then reduces its hypotheses to arithmetic inputs.
-/

import P.Arithmetic.S.ShearedRelationDataSpecifications
import P.Arithmetic.R.RelationDegreeAndHouseBounds
import P.Arithmetic.L.LogHouseClosureProperties
import P.Arithmetic.M.MinkowskiSmallIdealElement
import P.Arithmetic.I.IdealMultiplicityClassDecomposition
import P.Arithmetic.S.SplitElementIntoPowerProducts
import P.Arithmetic.B.BoundedIntegralBezoutRelations

noncomputable section
namespace ArithmeticCore.Gadget
open MvPolynomial NumberField Module ArithmeticCore.HeightElimination ArithmeticCore.F

theorem factorization_of_bounded_relation_data (hExists42 : ShearedFormDataExists) (hRelVanish3 : ShearedConstraintVanishing) (hB : ShearedFormHeightAndNormBounds) (hN : ShearedValueAndFactorBounds)
    (hL : LeadNormLowerBound) (hA : IndeterminateLogHouseBound) : IntegralTupleConstruction factorizationConstant := by
  intro F _ _ d q r K' hd hq hr G hG hsq B hB0 hBSpec a b hb hab hPowLe
  subst hd
  obtain ⟨R, hR⟩ := hExists42 F q r G B a b hq hr hG hsq hB0 hBSpec hb hab
  obtain ⟨h1, h2, h3, h4, h5, hArchBounds, h7, hAuxBound, hGrowth, hAux⟩ := hB F q r G B a b R hq hr hB0 hR hPowLe
  obtain ⟨n1, hMax, hSample, hPeriod⟩ := hN F q r G B a b R hq hr hB0 hR hPowLe
  refine ⟨StatementData.ht ((a : F) / b), R.tripleForm G, R.scaleInt, R.intCoeff2, R.denInt, R.scaledLeadingCoefficient G,
    logNorm2 (R.value2 G) / finrank ℚ F, R.constraintValues G K', le_rfl, ?_⟩
  have hle : (0 : ℝ) ≤ factorizationConstant (finrank ℚ F) q r * (onePlusLogAbsDiscriminant F + B) := by
    have : (1 : ℝ) ≤ onePlusLogAbsDiscriminant F := one_le_lD2 F
    positivity
  exact {
    rel := hRelVanish3 F q r K' G B a b R hR
    baseData20 := hR.baseData20
    coeff := h1
    additional_joint_input_proof := ⟨R.baseInt, R.leftPoly, R.rightPoly, rfl, hR.additional_joint_input_proof⟩
    ne := ⟨hR.nonzero3.1, hR.nonzero3.2.1, hR.nonzero3.2.2.1, h7, hArchBounds⟩
    const := ⟨h2, h3, h4, h5⟩
    small := ⟨hle, hPowLe⟩
    point := ⟨hAuxBound, hGrowth⟩
    norm_a := hAux
    mean := ⟨n1, hMax⟩
    beta := hSample
    core := hPeriod
    lead := hL F q r K' G B a b R hq hr hB0 hR hPowLe
    all := hA F q r K' G B a b R hq hr hB0 hR hPowLe }

theorem factorization_of_components (hAux78 : SmallIntegralRepresentatives) (hPL : InfinitePlaceLowerBound) (hSC : BoundedGoodShearExists)
    (hSA : ShearIdentities) (hShearSqfree : ShearPreservesSquarefree) (hShearCoeff2 : ShearCoeffLogHouseBound) (hBezoutHeight : BinaryFormBezoutHeightBound) (hTS : ProjectiveLossInvariance)
    (hSetup14 : ShearLossInvariance) (hPowerBal : PowerBalancingFactors) (hEvalRad : EvaluationRadicalBound) (hHomEval : HomogeneousEvalLogHouseBound)
    (hBoundedShear : BoundedShearFromCoordinateBounds) (hRE : RelationDataFromShearAndBezout) (hRelVanish3 : ShearedConstraintVanishing) (hB : ShearedFormHeightAndNormBounds) (hN : ValueBoundsFromEvalAndSize)
    (hL : LeadNormBoundFromIntegralSize) (hA : IndeterminateBoundsFromEvalAndSize) : IntegralTupleConstruction factorizationConstant :=
  factorization_of_bounded_relation_data
    (hRE (hBoundedShear hAux78 hPL hSC hSA hShearCoeff2 log_house_properties2) hBezoutHeight hSA hShearSqfree hTS hSetup14 hPowerBal hEvalRad (split_of_power_decomposition power_factorization_log_bound minkowski_small_ideal_element log_house_properties2) exists_bounded_integral_representative)
    hRelVanish3 hB (hN hHomEval log_house_properties2) (hL log_house_properties2) (hA hHomEval log_house_properties2)

end ArithmeticCore.Gadget
