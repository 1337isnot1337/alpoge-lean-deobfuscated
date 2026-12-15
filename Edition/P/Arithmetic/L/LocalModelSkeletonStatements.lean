/- Reading edition
Packages statements about glued skeleton data, Gauss-point valuations, coordinate
parametrizations and unit factorizations for local models of degenerating curves,
organized as implication steps feeding a combined ground structure.
-/

import P.Arithmetic.C.CurveFunctionFieldStatementCatalog
import P.Arithmetic.S.SemistableModelAxiomPackage

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields

open Module
open scoped NNReal Classical

structure GlobalGeometryInputs : Prop where
  saturated_of_lift_base : FunctionFieldInputs
  degreeSub : NormMeanDegreeAxioms
  taylorGaussNorm : GaussPointProperties

namespace LocalData

def GluedSkeletonSpec : Prop := ∀ (L : Type) [Field L] (S : NodalConfiguration L),
  (∀ i, S.d i = 2 * genus2 L (S.K i) - 2 + S.val i) ∧ (∀ i P, S.indicatorDivisor i P = if ⟨i, P⟩ ∈ S.nodeSupport2 then 1 else 0) ∧
  (∀ β, S.gen β ≠ 0 ∧ β.2.order3 (S.gen β) = (S.X β.1).K β.2 + S.indicatorDivisor β.1 β.2) ∧
  ∀ n E q, (∀ β ∈ S.nodeSupport2, E β.1 β.2 = 0) → (q ∈ S.gluedDifferentials n E ↔
    (∀ i, q i ∈ (S.X i).R n (n • S.indicatorDivisor i + E i)) ∧ ∀ β ∈ S.nodeSupport2,
      β.2.val (q β.1 * S.gen β ^ n) = (-1) ^ n * (S.other4 β).2.val (q (S.other4 β).1 * S.gen (S.other4 β) ^ n))

def GaussPointDerivationBounds : Prop := holdsForAllPlaces fun L _ F _ _ _ _ _ _ X b =>
  (∀ w z, IsGaussValuation2 b w z → X.D z ≠ 0 ∧ ∀ f, w (X.D f / X.D z) ≤ w f) ∧
  ∀ (S : NodalConfiguration L) (V : ReductionData5 F S), IsReductionModel b V → ∀ i, IsGaussValuation2 b (V.v i) (V.z i) ∧ (∀ f, ∃ c, V.v i f = b c) ∧
    ∀ f, V.v i f ≤ 1 → (∀ c, V.red i f ≠ algebraMap L (S.K i) c) → IsGaussValuation2 b (V.v i) f

def ReductionCommutesWithDifferential : Prop := holdsForAllPreModels fun _ _ _ _ _ _ _ _ _ X _ S M =>
  ∀ i f, M.v i f ≤ 1 → M.reduceQuotientByDerivPow X 1 (X.D f) i = (S.X i).D (M.red i f)

def SectionSpaceDimensionBounds : Prop := holdsForAllPreModels fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ (s : S.ι → F) (W : Submodule Ω F), s ≠ 0 →
  Module.Finite Ω W → HasOrthogonalBasis b (fun q => Finset.univ.sup fun i => M.v i (q * s i)) W

def CommonDenominatorBound2 : Prop := holdsForAllPreModels fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β,
  (∀ ξ, M.IsAdmissibleScale b β ξ → M.v β.1 (M.par β - algebraMap Ω F ξ) = 1 ∧
    M.red β.1 (M.par β - algebraMap Ω F ξ) = M.red β.1 (M.par β) ∧
    (β ∈ S.nodeSupport2 → M.v (S.other4 β).1 (M.par β - algebraMap Ω F ξ) = b ξ)) ∧
  (β ∈ S.nodeSupport2 → ∀ x, M.Over x β → x.order3 (M.par β) = 0) ∧
  ∀ a, a ≠ 0 → ∃ m : Ω →₀ ℤ, (∀ ξ ∈ m.support, M.IsAdmissibleScale b β ξ) ∧ ∀ x, M.Over x β → x.order3 a = m (x.val (M.par β)) ∧
    x.order3 (m.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) = x.order3 a

def OneOfOrderAndReduction : Prop := holdsForAllPreModels fun _ _ _ _ _ _ _ _ _ _ b _ M => ∀ β u, (∀ x, M.Over x β → x.order3 u = 0) →
  M.v β.1 u = 1 → β.2.OrderAtLeast3 1 (M.red β.1 u - 1) → M.One b β u

def BoundedParameterExpansion : Prop := holdsForAllPreModels fun _ Ω _ _ _ _ _ _ _ _ b S M => ∀ β, ∀ a ∈ M.CoordPolynomial β,
  ∃ (n : ℕ) (e : Ω) (c c' : ℕ → Ω) (u : _), b e ≤ 1 ∧ (∀ k, b (c k) ≤ 1 ∧ b (c' k) ≤ 1) ∧ M.One b β u ∧
    a = (e • 1 + ∑ k ∈ Finset.range n, (c k • M.par β ^ (k + 1) + c' k • M.par (S.other4 β) ^ (k + 1))) * u

def HasValueAt : Prop := holdsForAllPreModels fun L Ω _ _ _ _ _ _ _ _ b _ M => ∀ β, (∃ x, M.Over x β) ∧ ∀ a ∈ M.CoordPolynomial β,
  β.2.OrderAtLeast3 0 (M.red β.1 a) ∧ ∀ x, M.Over x β → b (x.val a - algebraMap L Ω (β.2.val (M.red β.1 a))) < 1

def Lift : Prop := holdsForAllPreModels fun L _ _ _ _ _ _ _ _ _ _ S M => ∀ (β : S.ComponentPlace) y, β.2.OrderAtLeast3 0 y →
  ∃ a ∈ M.CoordPolynomial β, M.red β.1 a = y ∧ (β ∈ S.nodeSupport2 → M.red (S.other4 β).1 a = algebraMap L _ (β.2.val y))

def ExistsParametrizedPlaces : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ _ b _ M => ∀ β c, c ≠ 0 → M.IsAdmissibleScale b β c →
  ∃ P : L → Place5 Ω F, (∀ l, l ≠ 0 → M.Over (P l) β ∧ (P l).val (M.par β) = algebraMap L Ω l * c) ∧
    ∀ a, a ≠ 0 → ∃ s ≠ 0, ∀ᶠ l in Filter.cofinite, (P l).order3 a = 0 ∧ b ((P l).val a) = s

def GeneratorData : Prop := holdsForAllPreModels fun _ _ _ _ _ _ _ _ _ X _ S M => ∀ β, (∀ x, M.Over x β → x.order3 (M.gen X β) = X.K x) ∧
  M.differentialNorm X (-1) β.1 (M.gen X β) = 1 ∧ M.differentialNorm X (-1) (S.other4 β).1 (M.gen X β) = 1 ∧
    β.2.order3 (M.reduceQuotientByDerivPow X (-1) (M.gen X β) β.1 / S.gen β) = 0

def GluedSkeletonStep : Prop := FunctionFieldInputs → GluedSkeletonSpec
def SkeletonSpecStep : Prop := FunctionFieldInputs → GluedSkeletonSpec → SkeletonAxioms
def ImportedGaussSum : Prop := GaussNormOfLaurentSums
def GaussPointStep : Prop := GlobalGeometryInputs → GaussPointDerivationBounds
def ReductionDifferentialStep : Prop := GlobalGeometryInputs → GaussPointDerivationBounds → ReductionCommutesWithDifferential ∧ VertexGaussValuationProperties
def DimensionStep : Prop := GlobalGeometryInputs → GaussPointDerivationBounds → SectionSpaceDimensionBounds
def CoordinateCoverStep : Prop := GlobalGeometryInputs → BranchCoordinateProperties
def CommonDenominatorStep : Prop := GlobalGeometryInputs → BranchCoordinateProperties → CommonDenominatorBound2
def OneCriterionOfLocalData : Prop := GlobalGeometryInputs → GaussPointDerivationBounds → BranchCoordinateProperties → CommonDenominatorBound2 → OneOfOrderAndReduction
def BoundedFactorOfInputs : Prop := GlobalGeometryInputs → GaussPointDerivationBounds → BranchCoordinateProperties → CommonDenominatorBound2 → OneOfOrderAndReduction → BranchFactorization
def LaurentParametrizationStep : Prop := GlobalGeometryInputs → GaussNormOfLaurentSums → GaussPointDerivationBounds → BranchCoordinateProperties → BranchFactorization → BoundedParameterExpansion
def HasValueStep : Prop := GlobalGeometryInputs → BranchCoordinateProperties → BoundedParameterExpansion → HasValueAt
def liftStep5 : Prop := GlobalGeometryInputs → BranchCoordinateProperties → CommonDenominatorBound2 → BranchFactorization → Lift
def SplitStatement : Prop := GlobalGeometryInputs → BranchCoordinateProperties → BoundedParameterExpansion → HasValueAt → UniformRepresentability
def ParametrizationStatement : Prop := GlobalGeometryInputs → BranchCoordinateProperties → CommonDenominatorBound2 → BranchFactorization → BranchValuationDichotomy
def ParametrizedPlacesOfBoundedFactor : Prop := GlobalGeometryInputs → BranchCoordinateProperties → BranchFactorization → ExistsParametrizedPlaces
def UniformBoundsStep : Prop := GlobalGeometryInputs → BranchCoordinateProperties → BranchFactorization → HasValueAt → ExistsParametrizedPlaces → UniformShiftedDegreeBounds
def LocalEstimateStep : Prop := GlobalGeometryInputs → BranchCoordinateProperties → CommonDenominatorBound2 → BranchFactorization → SlopeEstimate
def GeneratorPropertiesOfMarkedBranches : Prop := GlobalGeometryInputs → SkeletonAxioms → BranchCoordinateProperties → CommonDenominatorBound2 → ReductionCommutesWithDifferential → VertexGaussValuationProperties → GeneratorData ∧ JetGeneratorAntisymmetry
def DegreeTheoryOfInputs : Prop := GlobalGeometryInputs → SkeletonAxioms → GaussPointDerivationBounds → GeneratorData → JetGeneratorAntisymmetry → SumComponentDegrees
def SectionFillingStep : Prop := GlobalGeometryInputs → SkeletonAxioms → GaussPointDerivationBounds → SectionSpaceDimensionBounds → HasValueAt → Lift → SumComponentDegrees → AdaptedModelExistence
def GapChangeCriterionOfInputs : Prop := FunctionFieldInputs → ModelTransport

end LocalData

structure LocalModelInputs : Prop where
  skel : SkeletonAxioms
  gaussSum : GaussNormOfLaurentSums
  vertex : VertexGaussValuationProperties
  coord : BranchCoordinateProperties
  factor : BranchFactorization
  split : UniformRepresentability
  inside : BranchValuationDichotomy
  middle : UniformShiftedDegreeBounds
  stepBound8 : SlopeEstimate
  degree : SumComponentDegrees
  fill : AdaptedModelExistence
  move : ModelTransport
  jetData : JetGeneratorAntisymmetry
  cover2 : LocalData.GaussPointDerivationBounds
  rank4 : LocalData.ReductionCommutesWithDifferential
  clear : LocalData.CommonDenominatorBound2
  unit : LocalData.OneOfOrderAndReduction
  coneGenerators : LocalData.GeneratorData

end ArithmeticCore.ValuedFunctionFields
