/- Reading edition
Chains many hypothesized descent, valuation, determinant and reduction statements about
short Weierstrass curves to derive successive conditional conclusions on heights, counts,
torsion, integral points and minimal models.
-/

module
public import P.Consequences.D.DuplicationDeterminantHeightReduction
public import P.Consequences.S.ShortCurveNonsingularReductionCriteria
public import P.Consequences.C.CanonicalHeightBoundViaShortModels

@[expose] public section

namespace ArithmeticResults

theorem height_descent_assembly (hH : CanonicalHeightProperties3) (hF : DuplicationXRepFormula) (hC : DuplicationGcdDivisibility)
    (hA : DuplicationLogNormBound) (hI : DuplicationProductsIndependent) (integralStep : IndependenceToNonzeroDeterminant)
    (badPrimeDvd : BadPrimeDeterminantDivisibility) (hN : NonsingularDuplicationGcdUnit) (hU : DuplicationDetUpperBoundReduction)
    (hL : DuplicationDetLowerBoundReduction) (hP : DeterminantHeightFromLocalBounds) : DeterminantHeightInequality :=
  assemble_determinant_height_bound hH hF hC hA hI integralStep badPrimeDvd hN (determinant_height_reduction hU hL hP)

theorem reduction_properties_of_local (h0 : ShortNonsingularSubClosed) (h1 : ShortFactorialOfSubClosure)
    (h2 : ShortTwelveOfSubClosure) (hB : ReductionCriteriaOfShortCurve) :
    NonsingularReductionClosedUnderSub ∧ FactorialMultipleNonsingular ∧ TwelveMultipleNonsingular :=
  hB h0 (h1 h0) (h2 h0)

theorem point_count_assembly (hH : CanonicalHeightProperties3) (hF : DuplicationXRepFormula) (hC : DuplicationGcdDivisibility)
    (hA : DuplicationLogNormBound) (hI : DuplicationProductsIndependent) (integralStep : IndependenceToNonzeroDeterminant)
    (badPrimeDvd : BadPrimeDeterminantDivisibility) (hN : NonsingularDuplicationGcdUnit) (hU : DuplicationDetUpperBoundReduction)
    (hL : DuplicationDetLowerBoundReduction) (hP : DeterminantHeightFromLocalBounds) (hComparison13 : CanonicalNaiveComparisonReduction)
    (h0 : ShortNonsingularSubClosed) (h1 : ShortFactorialOfSubClosure) (h2 : ShortTwelveOfSubClosure)
    (hB : ReductionCriteriaOfShortCurve) (hS : RadicalToBadPrimeLogSum) (hE : LargeCurveHeightReduction)
    (reductionInput4 : ExtendLargeCurveHeightBound) : RadicalToCanonicalHeightBound :=
  have hReduction66 := reduction_properties_of_local h0 h1 h2 hB
  assemble_radical_to_canonical_height hH (hComparison13 hH.1 hF hC hA)
    (height_descent_assembly hH hF hC hA hI integralStep badPrimeDvd hN hU hL hP) hReduction66.1 hReduction66.2.1 hReduction66.2.2 hS
    hE reductionInput4

theorem discriminant_bound_assembly (hH : CanonicalHeightProperties3) (hF : DuplicationXRepFormula) (hC : DuplicationGcdDivisibility)
    (hA : DuplicationLogNormBound) (hI : DuplicationProductsIndependent) (integralStep : IndependenceToNonzeroDeterminant)
    (badPrimeDvd : BadPrimeDeterminantDivisibility) (hN : NonsingularDuplicationGcdUnit) (hU : DuplicationDetUpperBoundReduction)
    (hL : DuplicationDetLowerBoundReduction) (hP : DeterminantHeightFromLocalBounds) (hComparison13 : CanonicalNaiveComparisonReduction)
    (h0 : ShortNonsingularSubClosed) (h1 : ShortFactorialOfSubClosure) (h2 : ShortTwelveOfSubClosure)
    (hB : ReductionCriteriaOfShortCurve) (hS : RadicalToBadPrimeLogSum) (hE : LargeCurveHeightReduction)
    (reductionInput4 : ExtendLargeCurveHeightBound) (hD : CurveToDiscriminantHeightBound) : RadicalToDiscriminantHeightBound :=
  radical_to_discriminant_height
    (point_count_assembly hH hF hC hA hI integralStep badPrimeDvd hN hU hL hP hComparison13 h0 h1 h2 hB hS hE reductionInput4) hD

theorem scaled_torsion_assembly (hH : CanonicalHeightProperties3) (hF : DuplicationXRepFormula) (hC : DuplicationGcdDivisibility)
    (hA : DuplicationLogNormBound) (hI : DuplicationProductsIndependent) (integralStep : IndependenceToNonzeroDeterminant)
    (badPrimeDvd : BadPrimeDeterminantDivisibility) (hN : NonsingularDuplicationGcdUnit) (hU : DuplicationDetUpperBoundReduction)
    (hL : DuplicationDetLowerBoundReduction) (hP : DeterminantHeightFromLocalBounds) (hComparison13 : CanonicalNaiveComparisonReduction)
    (h0 : ShortNonsingularSubClosed) (h1 : ShortFactorialOfSubClosure) (h2 : ShortTwelveOfSubClosure)
    (hB : ReductionCriteriaOfShortCurve) (hS : RadicalToBadPrimeLogSum) (hT : PrimitiveTorsionOrderReduction)
    (scalingEquiv : ScalingPointEquivalence) (primitiveDecomp : PrimitiveScalingDecomposition2) (primitiveToGeneral : PrimitiveToGeneralTorsionOrder) :
    RadicalToTorsionOrderBound :=
  have hReduction66 := reduction_properties_of_local h0 h1 h2 hB
  assemble_radical_to_torsion_order hH (hComparison13 hH.1 hF hC hA)
    (height_descent_assembly hH hF hC hA hI integralStep badPrimeDvd hN hU hL hP) hReduction66.1 hReduction66.2.1 hReduction66.2.2 hS
    hT scalingEquiv primitiveDecomp primitiveToGeneral

theorem counted_torsion_assembly (hH : CanonicalHeightProperties3) (hF : DuplicationXRepFormula)
    (hC : DuplicationGcdDivisibility) (hA : DuplicationLogNormBound) (hI : DuplicationProductsIndependent) (integralStep : IndependenceToNonzeroDeterminant)
    (badPrimeDvd : BadPrimeDeterminantDivisibility) (hN : NonsingularDuplicationGcdUnit) (hU : DuplicationDetUpperBoundReduction)
    (hL : DuplicationDetLowerBoundReduction) (hP : DeterminantHeightFromLocalBounds) (hComparison13 : CanonicalNaiveComparisonReduction)
    (h0 : ShortNonsingularSubClosed) (h1 : ShortFactorialOfSubClosure) (h2 : ShortTwelveOfSubClosure)
    (hB : ReductionCriteriaOfShortCurve) (hS : RadicalToBadPrimeLogSum) (hT : PrimitiveTorsionOrderReduction)
    (scalingEquiv : ScalingPointEquivalence) (primitiveDecomp : PrimitiveScalingDecomposition2) (primitiveToGeneral : PrimitiveToGeneralTorsionOrder)
    (torsionCard : TorsionOrderToCardinality) : RadicalToTorsionCardBound :=
  radical_to_torsion_cardinality
    (scaled_torsion_assembly hH hF hC hA hI integralStep badPrimeDvd hN hU hL hP hComparison13 h0 h1 h2 hB hS
      hT scalingEquiv primitiveDecomp primitiveToGeneral) hF torsionCard

theorem integral_point_assembly (hH : CanonicalHeightProperties3) (hF : DuplicationXRepFormula)
    (hC : DuplicationGcdDivisibility) (hA : DuplicationLogNormBound) (hI : DuplicationProductsIndependent) (integralStep : IndependenceToNonzeroDeterminant)
    (badPrimeDvd : BadPrimeDeterminantDivisibility) (hN : NonsingularDuplicationGcdUnit) (hU : DuplicationDetUpperBoundReduction)
    (hL : DuplicationDetLowerBoundReduction) (hP : DeterminantHeightFromLocalBounds) (hComparison13 : CanonicalNaiveComparisonReduction)
    (h0 : ShortNonsingularSubClosed) (h1 : ShortFactorialOfSubClosure) (h2 : ShortTwelveOfSubClosure)
    (hB : ReductionCriteriaOfShortCurve) (hS : RadicalToBadPrimeLogSum) (hE : LargeCurveHeightReduction)
    (reductionInput4 : ExtendLargeCurveHeightBound) (hT : PrimitiveTorsionOrderReduction)
    (scalingEquiv : ScalingPointEquivalence) (primitiveDecomp : PrimitiveScalingDecomposition2) (primitiveToGeneral : PrimitiveToGeneralTorsionOrder)
    (torsionCard : TorsionOrderToCardinality) (hInt : IntegralPointRankReduction) : RadicalAndHeightToIntegralCount :=
  assemble_integral_point_rank_bound hH (hComparison13 hH.1 hF hC hA)
    (point_count_assembly hH hF hC hA hI integralStep badPrimeDvd hN hU hL hP hComparison13 h0 h1 h2 hB hS hE reductionInput4)
    (counted_torsion_assembly hH hF hC hA hI integralStep badPrimeDvd hN hU hL hP hComparison13 h0 h1 h2 hB hS
      hT scalingEquiv primitiveDecomp primitiveToGeneral torsionCard) hInt

theorem minimal_model_assembly (hH : CanonicalHeightProperties3) (hF : DuplicationXRepFormula)
    (hC : DuplicationGcdDivisibility) (hA : DuplicationLogNormBound) (hI : DuplicationProductsIndependent) (integralStep : IndependenceToNonzeroDeterminant)
    (badPrimeDvd : BadPrimeDeterminantDivisibility) (hN : NonsingularDuplicationGcdUnit) (hU : DuplicationDetUpperBoundReduction)
    (hL : DuplicationDetLowerBoundReduction) (hP : DeterminantHeightFromLocalBounds) (hComparison13 : CanonicalNaiveComparisonReduction)
    (h0 : ShortNonsingularSubClosed) (h1 : ShortFactorialOfSubClosure) (h2 : ShortTwelveOfSubClosure)
    (hB : ReductionCriteriaOfShortCurve) (hS : RadicalToBadPrimeLogSum) (hE : LargeCurveHeightReduction)
    (reductionInput4 : ExtendLargeCurveHeightBound) (hSM : ShortModelComparisonFromInputs) (hM : MinimalModelCommonScaleBound)
    (hV : VariableChangeAffinePointEquivalence) (minimalInput : AffineLogHeightDifferenceBound)
    (hMin : CanonicalHeightBoundTransfer) : RadicalToMinimalCurveHeightBound :=
  radical_to_minimal_curve_height_bound
    (point_count_assembly hH hF hC hA hI integralStep badPrimeDvd hN hU hL hP hComparison13 h0 h1 h2 hB hS hE reductionInput4)
    hSM hM hV hH minimalInput hMin

end ArithmeticResults
