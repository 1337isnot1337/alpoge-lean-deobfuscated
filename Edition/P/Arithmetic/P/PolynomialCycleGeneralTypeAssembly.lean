/- Reading edition
Combines valuation and derivation criteria to obtain general type, short-period
rationality and existence statements, then derives conditional density and nondensity
results for polynomial coefficients.
-/

import P.Arithmetic.P.PolynomialPeriodGeometryStatements
import P.Arithmetic.N.NonarchimedeanCycleEstimateConditions

noncomputable section

open Polynomial Function
open scoped Classical

namespace ArithmeticCore.DiscreteRankOneValuation

open ArithmeticCore.V.SchemeSetting2

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {e n : ℕ}

def deriveCoefficients2 (D : Derivation k K K) (f : K[X]) : K[X] := f.sum fun i a => monomial i (D a)
def normalizedDeformationRatio [NeZero n] (Z : PolynomialCycle K e n) (D : Fin e → Derivation k K K) : K :=
  augmentedCoeffDet Z.f (fun i => deriveCoefficients2 (D i) Z.f) / (Z.convolveMatrix - 1)
def IsDualDerivationFamily (z : Fin e → K) (D : Fin e → Derivation k K K) : Prop := ∀ i j, D i (z j) = if i = j then 1 else 0
structure IsGenericNormalizedCycle (k : Type) [Field k] [Algebra k K] (Z : PolynomialCycle K e n) : Prop where
  zero : Z.x 0 = 0
  one : Z.x 1 = 1
  gen : IntermediateField.adjoin k (Set.range Z.x) = ⊤
  dim : HasTrdeg2 k K e
def Over (Z : PolynomialCycle K e n) (Z' : CycleWithMarkedCriticalPoints (AlgebraicClosure K) e n) : Prop :=
  Z'.f = Z.f.map (algebraMap K _) ∧ ∀ a, Z'.x a = algebraMap K _ (Z.x a)
def IsDivisorialCoordinateSystem (k : Type) [Field k] [Algebra k K] (O : ValuationSubring K) (z : Fin e → K) (i₀ : Fin e) : Prop :=
  (∀ i, z i ∈ O) ∧ z i₀ ≠ 0 ∧ O.valuation (z i₀) < 1 ∧ (∀ y : K, y ≠ 0 → ∃ m : ℤ, O.valuation y = O.valuation (z i₀) ^ m) ∧
    ∀ P : MvPolynomial {i // i ≠ i₀} k, P ≠ 0 → O.valuation (MvPolynomial.aeval (fun i => z i.1) P) = 1
end

def ForAllPositiveTrdegFunctionFields (P : ∀ (k K : Type) [Field k] [Field K] [Algebra k K], ℕ → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (e : ℕ), 1 ≤ e → HasTrdeg2 k K e →
    (⊤ : IntermediateField k K).FG → P k K e

def DivisorialCoordinatesExist : Prop := ForAllPositiveTrdegFunctionFields fun k K _ _ _ e => ∀ O : ValuationSubring K, IsDivisorial2 k e O →
  ∃ (z : Fin e → K) (i₀ : Fin e), IsDivisorialCoordinateSystem k O z i₀
def IntegralDualDerivationBasisExists : Prop := ForAllPositiveTrdegFunctionFields fun k K _ _ _ e => ∀ (O : ValuationSubring K) (z : Fin e → K) (i₀ : Fin e),
  IsDivisorialCoordinateSystem k O z i₀ → ∃ D : Fin e → Derivation k K K, IsDualDerivationFamily z D ∧ (∀ i, ∀ y ∈ O, D i y ∈ O) ∧
    ∀ δ : Derivation k K K, δ = ∑ i, δ (z i) • D i
def Frame : Prop := ForAllPositiveTrdegFunctionFields fun k K _ _ _ e => ∀ O : ValuationSubring K, IsDivisorial2 k e O →
  ∃ (v : AbsoluteValue (AlgebraicClosure K) ℝ) (q : ℝ) (z : Fin e → K) (i₀ : Fin e) (D : Fin e → Derivation k K K)
    (D' : Fin e → Derivation k (AlgebraicClosure K) (AlgebraicClosure K)), NonarchimedeanTrivialOnNaturals v ∧ 0 < q ∧ q < 1 ∧
    (∀ y : K, y ∈ O ↔ v (algebraMap K _ y) ≤ 1) ∧ v (algebraMap K _ (z i₀)) = q ∧
    (∀ y : K, y ≠ 0 → ∃ m : ℤ, v (algebraMap K _ y) = q ^ m) ∧ (∀ i, z i ∈ O) ∧ IsDualDerivationFamily z D ∧
    (∀ i, ∀ y ∈ O, D i y ∈ O) ∧
    (∀ i y, D' i (algebraMap K _ y) = algebraMap K _ ((if i = i₀ then z i₀ else 1) * D i y)) ∧
    ∀ i h, v (D' i h) ≤ v h
def DivisorialGeneralTypeCriterion : Prop := ForAllPositiveTrdegFunctionFields fun k K _ _ _ e => ∀ (ι : Type) (y : ι → K) (m : ℕ) (H : K)
  (Ω : (Fin e → Derivation k K K) → K), IntermediateField.adjoin k (Set.range y) = ⊤ → H ≠ 0 →
  (∀ (A : Matrix (Fin e) (Fin e) K) D, Ω (fun i => ∑ j, A i j • D j) = A.det * Ω D) →
  (∀ z D, IsDualDerivationFamily z D → Ω D ≠ 0) →
  (∀ O : ValuationSubring K, IsDivisorial2 k e O → ∃ z D, (∀ i, z i ∈ O) ∧ IsDualDerivationFamily z D ∧ Ω D ^ m * H ∈ O ∧
    ∀ a, Ω D ^ m * H * y a ∈ O) → IsGeneralType2 k K e

def ForAllNormalizedGeneratingCycles (P : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (e n : ℕ) [NeZero n], PolynomialCycle K e n → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (e n : ℕ) [NeZero n] (Z : PolynomialCycle K e n),
    IsGenericNormalizedCycle k Z → P k K e n Z

def GenericNormalizedCycleExistence : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (e n : ℕ) [NeZero n] (f : K[X]), 1 ≤ e →
  e + 2 ≤ n → IsGenericNormalizedPeriodicPolynomial k (e + 1) n f → ∃ Z : PolynomialCycle K e n, IsGenericNormalizedCycle k Z
def DualCoeffDetNonvanishing : Prop := ForAllNormalizedGeneratingCycles fun k K _ _ _ e _ _ Z => ∀ (z : Fin e → K) (D : Fin e → Derivation k K K), IsDualDerivationFamily z D →
  augmentedCoeffDet Z.f (fun i => deriveCoefficients2 (D i) Z.f) ≠ 0
def CycleMultiplierNeOne : Prop := ForAllNormalizedGeneratingCycles fun _ _ _ _ _ _ _ _ Z => Z.convolveMatrix ≠ 1
def CycleExtensionExistence : Prop := ForAllNormalizedGeneratingCycles fun _ _ _ _ _ _ _ _ Z => ∃ Z', Over Z Z'
def DivisorialRegularityBounds : Prop := ForAllNormalizedGeneratingCycles fun k K _ _ _ e n _ Z => ∀ S, 2 ≤ e → e + 3 ≤ n → IsAdmissibleSubset e n S →
  ∀ O : ValuationSubring K, IsDivisorial2 k e O → ∃ (z : Fin e → K) (D : Fin e → Derivation k K K),
    (∀ i, z i ∈ O) ∧ IsDualDerivationFamily z D ∧ normalizedDeformationRatio Z D ^ (pairExponent e n * (pairExponent e n + 1)) * Z.weightedThetaProduct S ^ (pairExponent e n + 1) ∈ O ∧
    ∀ a, normalizedDeformationRatio Z D ^ (pairExponent e n * (pairExponent e n + 1)) * Z.weightedThetaProduct S ^ (pairExponent e n + 1) * Z.x a ∈ O

def PeriodicPolynomialTrdegBound : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (d n : ℕ) (f : K[X]),
  2 ≤ d → 0 < n → f.natDegree = d → IsPeriodicPt (fun z => f.eval z) n 0 → f.eval 0 = 1 →
  IntermediateField.adjoin k (Set.range f.coeff) = ⊤ → ∀ s : Fin d → K, ¬ AlgebraicIndependent k s
def NormalizedCoefficientRelation : Prop := ∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], 3 ≤ d → d + 2 ≤ n →
  ∀ u : Fin (d - 1) → Fin (d + 1), ∃ Ψ : MvPolynomial (Fin (d - 1)) F, Ψ ≠ 0 ∧ ∀ f : F[X], f.natDegree = d →
    minimalPeriod (fun z => f.eval z) 0 = n → f.eval 0 = 1 → MvPolynomial.eval (fun i => f.coeff (u i)) Ψ = 0
def FixedPeriodCoefficientRelation : Prop := ∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], 3 ≤ d → d + 2 ≤ n →
  ∃ Ψ : MvPolynomial (Fin (d + 1)) F, Ψ ≠ 0 ∧ ∀ (f : F[X]) (x : F), f.natDegree = d →
    minimalPeriod (fun z => f.eval z) x = n → MvPolynomial.eval (fun i : Fin (d + 1) => f.coeff i) Ψ = 0

structure ProofInputs2 : Prop where
  packingClassification : ComplexPolynomialAreaInequality
  toIntermediate : ComplexPolynomialAreaInequality → ComplexPartialFractionRigidity
  rigidityStep : ComplexPartialFractionRigidity → AlgebraicallyClosedFieldCase
  gaussianCombinations : PolynomialDiskEstimates
  steps : PolynomialDiskEstimates → OrbitExpansionBounds
  classData : PolynomialDiskEstimates → CycleRadiusClassBounds → BackwardDiskRadiusDichotomy
  classes : PolynomialDiskEstimates → CycleRadiusClassBounds
  dual : Dual
  dual_map : Dual → ResidueNormAttainment
  edge : TopRadiusProperties
  trace : PushforwardIdentities
  lift : PolynomialDiskEstimates → Lift
  back : PolynomialDiskEstimates → TopRadiusProperties → PushforwardIdentities → Lift → TopRadiusPreimage
  combineLift : AlgebraicallyClosedFieldCase → PolynomialDiskEstimates → CycleRadiusClassBounds → Dual → TopRadiusProperties → PushforwardIdentities → Lift → NoMaximumAtInvariantRadius
  below : PolynomialDiskEstimates → CycleRadiusClassBounds → Dual → TopRadiusProperties → PushforwardIdentities → Lift → NoTopBelowRadius
  isometric : BackwardDiskRadiusDichotomy → ResidueNormAttainment → TopRadiusProperties → TopRadiusPreimage → NoMaximumAtInvariantRadius → NoTopBelowRadius → ResidueBoundOfPushDefect
  minor : BlockDeterminantComparison
  covolume : Dual → PushforwardIdentities → ResidueBoundOfPushDefect → BlockDeterminantComparison → CriticalEvaluationDetBound
  toRegular3 : CriticalEvaluationDetBound → AugmentedCoeffDetBound
  smooth : AlgebraicallyClosedFieldCase → BlockDeterminantComparison → IntegralDeformationBound
  count : Count2
  vandermondeBound : PolynomialDiskEstimates → Count2 → WeightedVandermondeBound
  cases : PolynomialDiskEstimates → OrbitExpansionBounds → CycleRadiusClassBounds → WeightedVandermondeBound → SizeOrResidueCycle
  theta : PolynomialDiskEstimates → OrbitExpansionBounds → WeightedVandermondeBound → SizeOrResidueCycle → WeightedThetaBounds
  extra : PolynomialDiskEstimates → OrbitExpansionBounds → WeightedVandermondeBound → SmallPairOfLargeOrbitPoint
  regular : PolynomialDiskEstimates → OrbitExpansionBounds → WeightedVandermondeBound → SizeOrResidueCycle → WeightedThetaBounds → SmallPairOfLargeOrbitPoint → Regular2
  continuous3 : AdmissibleOrbitSubsetExistence
  discrete : DivisorialCoordinatesExist
  cancelsOnSteps3 : IntegralDualDerivationBasisExists
  frame : DivisorialCoordinatesExist → IntegralDualDerivationBasisExists → Frame
  base_input4 : DivisorialGeneralTypeCriterion
  finitePlace2 : GenericNormalizedCycleExistence
  frameData4 : DualCoeffDetNonvanishing
  smoothFrame : IntegralDeformationBound → DualCoeffDetNonvanishing → CycleMultiplierNeOne
  genericSequence2 : CycleExtensionExistence
  frame_of_inputs : PolynomialDiskEstimates → AugmentedCoeffDetBound → IntegralDeformationBound → Regular2 → Frame → DualCoeffDetNonvanishing → CycleMultiplierNeOne → CycleExtensionExistence → DivisorialRegularityBounds
  conclude2 : AdmissibleOrbitSubsetExistence → DivisorialGeneralTypeCriterion → GenericNormalizedCycleExistence → DualCoeffDetNonvanishing → CycleMultiplierNeOne → CycleExtensionExistence → DivisorialRegularityBounds → GeneralType2
  dimension : PeriodicPolynomialTrdegBound
  combineInputs3 : ImportedBombieriLang → GeneralType2 → PeriodicPolynomialTrdegBound → NormalizedCoefficientRelation
  toOutput : NormalizedCoefficientRelation → FixedPeriodCoefficientRelation
  dense_imp : StatementData.ProjectivePreperiodicPointBound → FixedPeriodCoefficientRelation → LongPeriodCoefficientNonDensity
  bound_input : NormalizedCycleFieldIsPurelyTranscendental
  denseExists : Exists
  dense : ShortPeriodCoefficientDensity

theorem ProofInputs2.general_type_rationality_and_existence (h : ProofInputs2) : GeneralType2 ∧ NormalizedCycleFieldIsPurelyTranscendental ∧ Exists := by
  have hr := h.rigidityStep (h.toIntermediate h.packingClassification)
  have hg := h.gaussianCombinations
  have hs := h.steps hg
  have hc := h.classes hg
  have hl := h.lift hg
  have hi := h.isometric (h.classData hg hc) (h.dual_map h.dual) h.edge (h.back hg h.edge h.trace hl)
    (h.combineLift hr hg hc h.dual h.edge h.trace hl) (h.below hg hc h.dual h.edge h.trace hl)
  have ht := h.toRegular3 (h.covolume h.dual h.trace hi h.minor)
  have hm := h.smooth hr h.minor
  have hra := h.vandermondeBound hg h.count
  have hca := h.cases hg hs hc hra
  have hRegular := h.regular hg hs hra hca (h.theta hg hs hra hca) (h.extra hg hs hra)
  have hFrame := h.smoothFrame hm h.frameData4
  exact ⟨h.conclude2 h.continuous3 h.base_input4 h.finitePlace2 h.frameData4 hFrame h.genericSequence2
    (h.frame_of_inputs hg ht hm hRegular (h.frame h.discrete h.cancelsOnSteps3) h.frameData4 hFrame h.genericSequence2), h.bound_input, h.denseExists⟩

theorem ProofInputs2.period_nondensity_and_density (h : ProofInputs2) (hB : ImportedBombieriLang) (hM : StatementData.ProjectivePreperiodicPointBound) :
    LongPeriodCoefficientNonDensity ∧ ShortPeriodCoefficientDensity :=
  ⟨h.dense_imp hM (h.toOutput (h.combineInputs3 hB h.general_type_rationality_and_existence.1 h.dimension)), h.dense⟩

end ArithmeticCore.DiscreteRankOneValuation
