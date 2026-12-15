/- Reading edition
Lists the lemma statements and implications that chain the degree theory, growth
estimates, and abstract intersection pairing facts into the final effective domination and
dual criterion.
-/

import P.Arithmetic.D.DegreeTheoryStatementCatalog

noncomputable section

namespace ArithmeticCore.CurveModuli.ResidueCriterionForApproximation

open ValuedFunctionFields IntermediateField Module Set
open scoped NNReal

def ExistsMultiplicativelyIndependentValues : Prop := ∀ m : ℕ, ∃ q : Fin m → ℝ≥0, (∀ i, q i ≠ 0) ∧ ∀ β : Fin m → ℤ, ∏ i, q i ^ β i = 1 → β = 0

def ResidueAndValueGroupOfIndependentValues : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] [IsAlgClosed F] (m : ℕ) (x : Fin m → M)
  (v : Valuation M ℝ≥0), Algebra.IsAlgebraic (adjoin F (range x)) M → IsTrivialOnConstants F v → (∀ i, x i ≠ 0) →
    (∀ β : Fin m → ℤ, ∏ i, v (x i) ^ β i = 1 → β = 0) → (∀ u, v u = 1 → ∃ c, v (u - algebraMap F M c) < 1) ∧
      ∀ u, u ≠ 0 → ∃ (e : ℕ) (β : Fin m → ℤ), 0 < e ∧ v u ^ e = ∏ i, v (x i) ^ β i

def ExistsFamilyWithDistinctValuations : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] (v : Valuation M ℝ≥0), IsTrivialOnConstants F v →
  (∀ u, v u = 1 → ∃ c, v (u - algebraMap F M c) < 1) → ∀ (d : ℕ) (f : Fin d → M), LinearIndependent F f →
    ∃ g : Fin d → M, (∀ i, g i ∈ Submodule.span F (range f)) ∧ (∀ i, g i ≠ 0) ∧ Function.Injective fun i => v (g i)

def BigSmoothTransverseSpecializationExists : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] [IsAlgClosed F] (m : ℕ) (x : Fin m → M),
  IsFiniteTranscendenceBasis F x → ∃ X : Finset M, IsAlgebraicGeneratingSet F X ∧ HasPolynomialSectionGrowth F m X

def FactorialDimLimit : Prop := ∀ m d α : ℕ, (∀ p₀ : ℕ, ∃ p ≥ p₀, d * p ^ m ≤ α * (p + m).choose m) → m.factorial * d ≤ α

def BinomialAsymptoticGap : Prop := ∀ (r c : ℕ) (α β θ : ℝ), 0 ≤ α → 0 ≤ β → θ < α - (r + 1) * β → ∀ n₀ : ℕ, ∃ n ≥ n₀,
  θ * (n + c : ℕ) ^ (r + 1) <
    (r + 1).factorial * (α * (n + (r + 1)).choose (r + 1) - (n + c : ℕ) * (β * (n + c + r).choose r))

def DifferenceSectionDimensionLowerBound : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] (r : ℕ) (I : (Fin (r + 1) → Finset M) → ℕ),
  IntersectionNumberAxioms F I → ∀ A B, IsAlgebraicGeneratingSet F A → IsAlgebraicGeneratingSet F B → ∃ c : ℕ, ∀ n : ℕ, ∃ d : ℕ,
    HasIndependentFamily F (boundedSections F ((n + c) • (logSize id A - logSize id B))) d ∧ I (fun _ => A) * (n + (r + 1)).choose (r + 1) ≤
      d + (n + c) * (I (Fin.cons B fun _ => A) * (n + c + r).choose r)

def IntersectionGrowthLowerBound : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] (r : ℕ) (I : (Fin (r + 1) → Finset M) → ℕ),
  IntersectionNumberAxioms F I → ∀ X A B, IsAlgebraicGeneratingSet F X → HasPolynomialSectionGrowth F (r + 1) X → IsAlgebraicGeneratingSet F A → IsAlgebraicGeneratingSet F B → ∀ θ : ℝ, 0 ≤ θ →
    θ < I (fun _ => A) - (r + 1) * (I (Fin.cons B fun _ => A) : ℝ) → ∀ n₀ : ℕ, ∃ n ≥ n₀,
      n • (logSize id A - logSize id B) ∈ Vojta F ∧ ∃ A', IsAlgebraicGeneratingSet F A' ∧ n • (logSize id A - logSize id B) + logSize id X - logSize id A' ∈ Vojta F ∧
        ∀ A'', IsAlgebraicGeneratingSet F A'' → logSize id A'' = logSize id A' → θ * n ^ (r + 1) ≤ I fun _ => A''

def InterIsMultilinear : Prop := ∀ (G : Type) [AddCommGroup G] (C shiftSet : Set G) (r : ℕ) (I : (Fin (r + 1) → G) → ℝ),
  Inter C shiftSet I → MultilinearMonotone C shiftSet I

def PairOfIntersection : Prop := ∀ (G : Type) [AddCommGroup G] (C shiftSet : Set G) (r : ℕ) (I : (Fin (r + 1) → G) → ℝ),
  Inter C shiftSet I → Pair C shiftSet r fun A B => I (Fin.cons B fun _ => A)

def VolumeGrowthRate : Prop := ∀ (G : Type) [AddCommGroup G] (C shiftSet : Set G) (r : ℕ) (l : G → G → ℝ) (X : G), Setup2 C shiftSet r l X →
  ∀ P ∈ C, ∀ N ∈ C, ∀ c : ℕ, 0 < c → c • (P - N) - X ∈ shiftSet → ∃ ω : ℝ, 0 < ω ∧
    (∀ η > 0, ∃ A ∈ C, ∃ k : ℕ, 0 < k ∧ k • (P - N) - A ∈ shiftSet ∧ (ω - η) * k ^ (r + 1) ≤ l A A) ∧
      ∀ A ∈ C, ∀ B ∈ C, ∀ k : ℕ, 0 < k → k • (P - N) - (A - B) ∈ shiftSet → l A A - (r + 1) * l A B ≤ ω * k ^ (r + 1)

def PlainLimitMultipleBound : Prop := ∀ r : ℕ, ∃ κ : ℝ, 0 < κ ∧ ∀ (G : Type) [AddCommGroup G] (C shiftSet : Set G) (l : G → G → ℝ) (X : G),
  Setup2 C shiftSet r l X → ∀ P ∈ C, ∀ N ∈ C, ∀ c : ℕ, 0 < c → c • (P - N) - X ∈ shiftSet →
    ∃ A ∈ C, ∃ k : ℕ, 0 < k ∧ k • (P - N) - A ∈ shiftSet ∧ k * (l A P - l A N) ≤ κ * l A A

def UniformEffectiveDifferenceCriterion : Prop := ∀ r : ℕ, ∃ τ : ℝ, 0 < τ ∧ ∀ (G : Type) [AddCommGroup G] (C shiftSet : Set G) (l : G → G → ℝ) (X : G),
  Setup2 C shiftSet r l X → ∀ P ∈ C, ∀ N ∈ C, ∀ H ∈ C, ∀ c : ℕ, 0 < c → c • (P - N) - X ∈ shiftSet →
    (∀ A ∈ C, τ * l A H ≤ l A P - l A N) → ∃ n : ℕ, 0 < n ∧ n • (P - N - H) ∈ shiftSet

def EffectiveMultipleOfPairingInequality : Prop := ∀ (G : Type) [AddCommGroup G] (C shiftSet : Set G) (r : ℕ) (l : G → G → ℝ) (X : G), Setup2 C shiftSet r l X →
  ∀ P ∈ C, ∀ N ∈ C, ∀ H ∈ C, ∀ ε : ℝ, 0 < ε → (∀ A ∈ C, ε * l A H ≤ l A P - l A N) → ∃ n : ℕ, n • (P - N) - H ∈ shiftSet

def ConePlainLimitRepresentation : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] [CharZero F] [IsAlgClosed F] (r : ℕ)
  (x : Fin (r + 1) → M), IsFiniteTranscendenceBasis F x → ∃ l X, Setup2 (Cone F (M := M)) (Vojta F) r l X ∧ ∀ φ ∈ Cone F (M := M),
    ∃ (η : Finset M → ℝ) (γ : ℝ), IsSpecializationHeight F η ∧ 0 < γ ∧ ∀ B, IsAlgebraicGeneratingSet F B → l φ (logSize id B) = γ * η B

def EffectiveDifferenceOfHeightInequalities : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] [CharZero F] [IsAlgClosed F],
  (⊤ : IntermediateField F M).FG → ∀ (P N H Z : Finset M) (ε : ℝ), 0 < ε → IsAlgebraicGeneratingSet F H →
    (∀ η, IsSpecializationHeight F η → ε * η H ≤ η P - η N) → ∃ n : ℕ, n • (logSize id P - logSize id N) - logSize id Z ∈ Vojta F

def DistinctValuesIndependentStep : Prop := TrivialValuationIndependenceAndAlgebraicity
def WeightedPolynomialValuationStatement : Prop := WeightedPolynomialValuationExists
def PrescribedValuesStep : Prop := GluingAndGenusBound.AlgebraicValuationExtension → WeightedPolynomialValuationExists → PrescribedValuesExist
def LogSizeAdditivityStep : Prop := ValClosureSumRealization
def DominationStep : Prop := BigValClosureDominates
def HeightAdditivityStep : Prop := NormMeanDegreeAxioms → HeightAdditiveMonotone
def DivisionStep : Prop := WeightedPolynomialValuationExists → LinearRelationPolynomialFactorization
def InterpolatedDimensionReduction : Prop := LinearRelationPolynomialFactorization → InterpolatedDimensionAdditivity
def UpperCutStep : Prop := InterpolatedDimensionAdditivity → UpperImpliesCut
def UpperInductionStep : Prop := PrescribedValuesExist → UpperInduction
def LiftStatement2 : Prop := Lift
def ExchangeStep : Prop := AlgebraicIndependentCardBound
def ComplexSubfieldFromCardBound : Prop := AlgebraicIndependentCardBound → ComplexSubfieldExistenceAndExchange
def BaseChangeStep : Prop := TranscendenceBasisBaseChange
def ConjugationStep : Prop := Lift → AlgebraicCoefficientsOfModelCoordinate
def ModelIndependenceReduction : Prop := AlgebraicIndependentCardBound → TranscendenceBasisBaseChange → AlgebraicCoefficientsOfModelCoordinate → ModelCoordinatesAlgebraicallyIndependent
def IndepStep : Prop := ComplexSubfieldExistenceAndExchange → TranscendenceBasisBaseChange → ModelCoordinatesAlgebraicallyIndependent → Indep
def liftReduction : Prop := Lift → indexWeightInvariance
def SpanDimensionTransferStatement : Prop := SpanDimensionTransfer
def MonomialCountStep : Prop := monomialCount
def LowerBoundStep : Prop := BigValClosureDominates → SpanDimensionTransfer → monomialCount → ActiveKeysBounded
def ValuationOfWeightedSumReduction : Prop := GluingAndGenusBound.AlgebraicValuationExtension → TrivialValuationIndependenceAndAlgebraicity → ValuationOfIndependentWeightedSum
def SingleTranscendentalStep : Prop := AlgebraicIndependentCardBound → SingleTranscendentalGenerates
def GenericSumStep : Prop := ValuationOfIndependentWeightedSum → SingleTranscendentalGenerates → GenericSumValueFormula
def DegreeHeightStep : Prop := NormMeanDegreeAxioms → FunctionFieldInputs → DegreeEqualsMeanLogHeight
def GaloisIndexStep : Prop := GaloisRelIndexCorrespondence
def KernelIndexStep : Prop := RelIndexKernelFormula
def MainStatement3 : Prop := AutomorphismExtensionFixingTranscendental
def ConstantExtensionDegreeReduction : Prop := GaloisRelIndexCorrespondence → RelIndexKernelFormula → AutomorphismExtensionFixingTranscendental → ConstantExtensionDegreeFormula
def CanonicalRatioStep : Prop := DegreeEqualsMeanLogHeight → ConstantExtensionDegreeFormula → FinrankFirstMomentFormula
def IndexWeightRepresentationReduction : Prop := Indep → GenericSumValueFormula → FinrankFirstMomentFormula → IndexWeightPositiveMultipleRepresentation
def IntersectionFunctionExistenceReduction : Prop := UpperImpliesCut → UpperInduction → Lift → Indep → indexWeightInvariance → ActiveKeysBounded → IndexWeightPositiveMultipleRepresentation → IntersectionFunctionExists
def IndependentWeightsStep : Prop := ExistsMultiplicativelyIndependentValues
def FullOfAlgebraic : Prop := TrivialValuationIndependenceAndAlgebraicity → ResidueAndValueGroupOfIndependentValues
def StageRepresentativesFromValuationLaws : Prop := TrivialValuationIndependenceAndAlgebraicity → ExistsFamilyWithDistinctValuations
def TransversalityStep : Prop := TrivialValuationIndependenceAndAlgebraicity → PrescribedValuesExist → ValClosureSumRealization → ExistsMultiplicativelyIndependentValues → ResidueAndValueGroupOfIndependentValues → ExistsFamilyWithDistinctValuations → BigSmoothTransverseSpecializationExists
def FactorialLimitStep : Prop := FactorialDimLimit
def BinomialGapStep : Prop := BinomialAsymptoticGap
def CutEstimateStep : Prop := DifferenceSectionDimensionLowerBound
def GrowthStep : Prop := ValClosureSumRealization → FactorialDimLimit → BinomialAsymptoticGap → DifferenceSectionDimensionLowerBound → IntersectionGrowthLowerBound
def MultilinearStep : Prop := InterIsMultilinear
def TelescopingStep : Prop := InterIsMultilinear → PairOfIntersection
def VolumeGrowthStep : Prop := VolumeGrowthRate
def RatioBoundStep : Prop := VolumeGrowthRate → PlainLimitMultipleBound
def RestrictedHomCompositionFromPlainLimit : Prop := PlainLimitMultipleBound → UniformEffectiveDifferenceCriterion
def RestrictedHomCompositionReduction : Prop := UniformEffectiveDifferenceCriterion → EffectiveMultipleOfPairingInequality
def FewOptimalStep : Prop := ValClosureSumRealization → BigValClosureDominates → HeightAdditiveMonotone → IntersectionFunctionExists → BigSmoothTransverseSpecializationExists → IntersectionGrowthLowerBound → PairOfIntersection → ConePlainLimitRepresentation
def EffectiveDifferenceReduction : Prop := TrivialValuationIndependenceAndAlgebraicity → ValClosureSumRealization → BigValClosureDominates → HeightAdditiveMonotone → ComplexSubfieldExistenceAndExchange → EffectiveMultipleOfPairingInequality → ConePlainLimitRepresentation → EffectiveDifferenceOfHeightInequalities
def DualStep : Prop := TrivialValuationIndependenceAndAlgebraicity → EffectiveDifferenceOfHeightInequalities → Dual

end ArithmeticCore.CurveModuli.ResidueCriterionForApproximation
