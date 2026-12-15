/- Reading edition
States the key propositions for glued section dimensions, specialization of rank, Gauss
supremum formulas, generator twists, automorphism invariance, Wronskian nonvanishing and
eventual orthonormality, plus implications linking them and a packaging structure.
-/

import P.Arithmetic.L.LocalModelSkeletonStatements

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields

open Module
open scoped NNReal Classical

def NodalConfiguration.Auxiliary3 {L : Type} [Field L] (S : NodalConfiguration L) (ε : L) (E : ∀ i, Divisor2 L (S.K i)) (γ : ∀ β : S.ComponentPlace, S.K β.1) :
    Set (∀ i, S.K i) := {q | (∀ i, q i ∈ riemannRochSpace2 L (E i)) ∧ ∀ β ∈ S.nodeSupport2,
      β.2.val (q β.1 * γ β) = ε * (S.other4 β).2.val (q (S.other4 β).1 * γ (S.other4 β))}

def NodalConfiguration.DisjointSupport {L : Type} [Field L] (S : NodalConfiguration L) (T : Set S.ι) : Prop := ∀ β ∈ S.nodeSupport2, β.1 ∈ T → (S.other4 β).1 ∉ T

def GaussianRayAgreement.reduceScaledValue {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {S : NodalConfiguration L} (M : GaussianRayAgreement Ω F S)
    (s : S.ι → Ω) (G : S.ComponentPlace → F) (β : S.ComponentPlace) : S.K β.1 := M.red β.1 ((s β.1)⁻¹ • G β)

namespace Statements3

def DivisorInterpolation : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (E : Divisor2 k F)
  (Z : Finset (Place5 k F)) (γ : Place5 k F → F) (c : Place5 k F → k), (∀ P ∈ Z, γ P ≠ 0 ∧ P.order3 (γ P) = E P) →
    2 * (genus2 k F : ℤ) - 2 + Z.card < E.indexWeight → ∃ q ∈ riemannRochSpace2 k E, ∀ P ∈ Z, P.val (q * γ P) = c P

def GluedRiemannRoch : Prop := ∀ (L : Type) [Field L] (S : NodalConfiguration L) (ε : L) (E : ∀ i, Divisor2 L (S.K i))
  (γ : ∀ β : S.ComponentPlace, S.K β.1) (T : Set S.ι), ε * ε = 1 → (∀ β ∈ S.nodeSupport2, γ β ≠ 0 ∧ β.2.order3 (γ β) = E β.1 β.2) →
    S.DisjointSupport T → (∀ i ∈ T, 2 * (genus2 L (S.K i) : ℤ) - 2 < (E i).indexWeight) → (∀ i ∉ T, S.d i < (E i).indexWeight) →
      2 * (finrank L (Submodule.span L (S.Auxiliary3 ε E γ)) : ℤ) = ∑ i, (2 * (E i).indexWeight - S.d i)

def ReductionFinrankBoundAndLifting : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ _ _ S M => ∀ (s : S.ι → F) (W : Submodule Ω F)
  (U : Submodule L (∀ i, S.K i)), s ≠ 0 → Module.Finite Ω W → Module.Finite L U →
  (∀ q ∈ W, (∀ i, M.v i (q * s i) ≤ 1) → (fun i => M.red i (q * s i)) ∈ U) → finrank Ω W ≤ finrank L U ∧
    (finrank L U ≤ finrank Ω W → ∀ y ∈ U, ∃ q ∈ W, ∀ i, M.v i (q * s i) ≤ 1 ∧ M.red i (q * s i) = y i)

def LocalDataApproximation : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (s : S.ι → Ω) (G : S.ComponentPlace → F)
  (E : ∀ i, Divisor2 L (S.K i)), (∀ i, s i ≠ 0) →
  (∀ β ∈ S.nodeSupport2, G (S.other4 β) = G β ∧ M.v β.1 (G β) = b (s β.1) ∧ β.2.order3 (M.reduceScaledValue s G β) = E β.1 β.2) →
    ∃ D : Divisor2 Ω F, D.indexWeight = ∑ i, (E i).indexWeight ∧ (∀ β ∈ S.nodeSupport2, ∀ x, M.Over x β → D x = x.order3 (G β)) ∧
      (∀ x, M.sp x ∉ S.nodeSupport2 → E (M.sp x).1 (M.sp x).2 = 0 → D x = 0) ∧
      ∀ a ∈ riemannRochSpace2 Ω D, (∀ i, M.v i (s i • a) ≤ 1) → (fun i => M.red i (s i • a)) ∈ S.Auxiliary3 1 E (M.reduceScaledValue s G)

def SectionFamilyProperties : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (s : S.ι → Ω) (G : S.ComponentPlace → F) (T : Set S.ι)
  (Z : Finset S.ComponentPlace) (y : ∀ i, S.K i), (∀ i, s i ≠ 0) → (∀ β ∈ S.nodeSupport2, G (S.other4 β) = G β ∧ M.v β.1 (G β) = b (s β.1)) →
  S.DisjointSupport T → (∀ i ∈ T, 2 * (genus2 L (S.K i) : ℤ) - 2 < ∑ β ∈ S.nodeSupport2 with β.1 = i, β.2.order3 (M.reduceScaledValue s G β)) →
  (∀ β ∈ S.nodeSupport2, β.2.OrderAtLeast3 0 (y β.1 * M.reduceScaledValue s G β) ∧
    β.2.val (y β.1 * M.reduceScaledValue s G β) = (S.other4 β).2.val (y (S.other4 β).1 * M.reduceScaledValue s G (S.other4 β))) →
  (∀ β ∉ S.nodeSupport2, β.1 ∈ T ∨ β ∈ Z → β.2.OrderAtLeast3 0 (y β.1)) →
    ∃ a : F, (∀ i, M.v i (s i • a) ≤ 1 ∧ M.red i (s i • a) = y i) ∧
      (∀ β ∈ S.nodeSupport2, ∀ x, M.Over x β → x.OrderAtLeast3 0 (a * G β)) ∧
      ∀ β ∉ S.nodeSupport2, β.1 ∈ T ∨ β ∈ Z → ∀ x, M.Over x β → x.OrderAtLeast3 0 a

def GaussSupFormula : Prop := holdsForAllPreModels fun _ _ _ _ _ _ _ _ _ X b _ M => ∀ n ≥ (0 : ℤ), ∀ q ∈ X.R n 0,
  (∀ w z, IsGaussValuation2 b w z → w (q / X.D z ^ n) ≤ gaussSupNorm X n b q) ∧ gaussSupNorm X n b q = Finset.univ.sup fun i => M.differentialNorm X n i q

def ReductionLandsInGlued : Prop := holdsForAllPreModels fun _ Ω F _ _ _ _ _ _ X _ S M => ∀ (n : ℤ) (E : Divisor2 Ω F),
  (∀ x, E x ≠ 0 → M.sp x ∉ S.nodeSupport2) → ∀ q ∈ X.R n E, (∀ i, M.differentialNorm X n i q ≤ 1) → M.reduceQuotientByDerivPow X n q ∈ S.gluedDifferentials n (M.push E)

def GeneratorTwistValuation : Prop := holdsForAllPreModels fun _ _ _ _ _ _ _ _ _ X _ S M => ∀ β (n : ℤ) q,
  M.v β.1 (q * M.gen X β ^ n) = M.differentialNorm X n β.1 q ∧ M.v (S.other4 β).1 (q * M.gen X β ^ n) = M.differentialNorm X n (S.other4 β).1 q ∧
  (q ≠ 0 → ∀ x, M.Over x β → x.order3 (q * M.gen X β ^ n) = x.order3 q + n * X.K x) ∧
  ∃ u, u ≠ 0 ∧ β.2.order3 u = 0 ∧ (β ∈ S.nodeSupport2 → β.2.val u = 1) ∧
    (M.differentialNorm X n β.1 q ≤ 1 → M.red β.1 (q * M.gen X β ^ n) = M.reduceQuotientByDerivPow X n q β.1 * S.gen β ^ n * u)

def FrameAutomorphismInvariance : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F] (X : Frame Ω F)
  (j : SemilinearFieldIso Ω F F), j.σ X.x = X.x → (∀ f, X.D (j.σ f) = j.σ (X.D f)) ∧ (∀ n, ∀ q ∈ X.R n 0, j.σ q ∈ X.R n 0) ∧
    ∀ n (b b' : Valuation Ω ℝ≥0), (∀ c, b' c = b (j.τ c)) → ∀ q, gaussSupNorm X n b' q = gaussSupNorm X n b (j.σ q)

def InvariantBasisDescent : Prop := forAllCopyFamilies fun _ Ω F _ _ _ _ _ _ _ C => ∀ W : Submodule Ω F, Module.Finite Ω W →
  (∀ γ, ∀ q ∈ W, C.ρ γ q ∈ W) → ∃ (r : ℕ) (e : Fin r → F), Submodule.span Ω (Set.range e) = W ∧
    LinearIndependent Ω e ∧ (∀ γ i, C.ρ γ (e i) = e i) ∧
    ∀ a : Fin r → Ω, (∀ γ, C.ρ γ (∑ i, a i • e i) = ∑ i, a i • e i) ↔ ∀ i, a i ∈ C.N.1

def WronskianCondition : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F] (X : Frame Ω F) (r : ℕ)
  (e : Fin r → F), LinearIndependent Ω e → (Matrix.of fun i j : Fin r => X.D^[i] (e j)).det ≠ 0

def GenericUnitOnGauss : Prop := forAllCopyFamilies fun L _ F _ _ _ _ _ _ t C => ∀ f : F, f ≠ 0 →
  AlmostEverywhereOnPlaces fun b : NormalizedPlace L t => ∀ w, IsGaussValuation2 b.1 w C.X.x → w f = 1

def EventuallyOrthonormal : Prop := forAllCopyFamilies fun _ Ω F _ _ _ _ _ _ _ C => ∀ n ≥ (0 : ℤ), ∀ (r : ℕ) (e : Fin r → F),
  LinearIndependent Ω e → (∀ i, e i ∈ C.X.R n 0) → AlmostEverywhereOnPlaces fun b => IsOrthonormal2 b.1 (C.ν n b) e

def SubmultiplicativeNorms : Prop := forAllCopyFamilies fun _ _ _ _ _ _ _ _ _ _ C => ∀ b, ∀ n ≥ (0 : ℤ), HasOrthogonalBasis b.1 (C.ν n b) (C.X.R n 0) ∧
  ∀ n' ≥ (0 : ℤ), ∀ q ∈ C.X.R n 0, ∀ q' ∈ C.X.R n' 0, q * q' ∈ C.X.R (n + n') 0 ∧
    C.ν (n + n') b (q * q') ≤ C.ν n b q * C.ν n' b q'

def CoefficientNormProperties : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0) (A : Set V) (r : ℕ)
  (e : Fin r → V), LinearIndependent Ω e → (∀ i, e i ∈ A) →
    (∀ q ∈ A, ∃ a : Fin r → Ω, (∀ i, b (a i) ≤ 1) ∧ q = ∑ i, a i • e i) → IsOrthonormal2 b (spanGauge b A) e

def FixedOrthonormalBasis : Prop := forAllCopyFamilies fun _ Ω F _ _ _ _ _ _ _ C => ∀ b, ∀ n ≥ (0 : ℤ), ∃ (r : ℕ) (e : Fin r → F),
  Submodule.span Ω (Set.range e) = C.X.R n 0 ∧ (∀ γ i, C.ρ γ (e i) = e i) ∧ (∀ i, C.ν n b (e i) ≤ 1) ∧
    IsOrthonormal2 b.1 (C.hat n b) e ∧ ∀ a : Fin r → Ω, (∀ γ, C.ρ γ (∑ i, a i • e i) = ∑ i, a i • e i) → ∀ i, a i ∈ C.N.1

def HatNormProperties : Prop := forAllCopyFamilies fun _ Ω _ _ _ _ _ _ _ _ C => ∀ n ≥ (0 : ℤ), ∀ b, ∀ q ∈ C.X.R n 0,
  C.ν n b q ≤ C.hat n b q ∧ ((∀ γ, C.ρ γ q = q) → ∃ c ∈ C.N.1, C.hat n b q = b.1 c) ∧
  (∀ (γ : Ω ≃ₐ[C.N.1] Ω) b', b.IsPullbackBy γ b' → C.ν n b' q = C.ν n b (C.ρ γ q) ∧ C.hat n b' q = C.hat n b (C.ρ γ q)) ∧
  ∀ n' ≥ (0 : ℤ), ∀ q' ∈ C.X.R n' 0, C.hat (n + n') b (q * q') ≤ C.hat n b q * C.hat n' b q'

def InterpolationStep : Prop := FunctionFieldInputs → DivisorInterpolation
def GluedDimensionStep : Prop := FunctionFieldInputs → SkeletonAxioms → DivisorInterpolation → GluedRiemannRoch
def GluedConsequenceStep : Prop := FunctionFieldInputs → SkeletonAxioms → GluedRiemannRoch → SplitSectionDimension
def SpecializationStep : Prop := GlobalGeometryInputs → LocalModelInputs → ReductionFinrankBoundAndLifting
def LocalDataApproximationReduction : Prop := GlobalGeometryInputs → LocalModelInputs → LocalDataApproximation
def SectionFamilyReduction : Prop := GlobalGeometryInputs → LocalModelInputs → GluedRiemannRoch → ReductionFinrankBoundAndLifting → LocalDataApproximation → SectionFamilyProperties
def GeneratorTwistStep : Prop := GlobalGeometryInputs → LocalModelInputs → GeneratorTwistValuation
def GaussSupStep : Prop := GlobalGeometryInputs → LocalModelInputs → GeneratorTwistValuation → GaussSupFormula
def ReductionLandsStep : Prop := GlobalGeometryInputs → LocalModelInputs → GeneratorTwistValuation → ReductionLandsInGlued
def PrimalityReduction : Prop := GlobalGeometryInputs → LocalModelInputs → ReductionFinrankBoundAndLifting → GaussSupFormula → ReductionLandsInGlued → SplitSectionDimension → Approximation3 ∧ IntegralPluricanonicalLifting
def InterpolationDataStep : Prop := GlobalGeometryInputs → LocalModelInputs → GeneratorTwistValuation → GaussSupFormula → BranchChainOrderBounds
def FrameAutomorphismStep : Prop := FunctionFieldInputs → FrameAutomorphismInvariance
def QuantitativeMatrixDescentReduction2 : Prop := NormMeanDegreeAxioms → InvariantBasisDescent
def WronskianCriterionReduction : Prop := FunctionFieldInputs → WronskianCondition
def GenericUnitStep : Prop := GlobalGeometryInputs → GaussNormOfLaurentSums → GenericUnitOnGauss
def EventualOrthonormalStep : Prop := GlobalGeometryInputs → LocalModelInputs → ImportedModelsCofinite → GaussSupFormula → WronskianCondition → GenericUnitOnGauss → EventuallyOrthonormal
def SubmultiplicativeStep : Prop := GlobalGeometryInputs → LocalModelInputs → ImportedModelsCofinite → GaussSupFormula → SubmultiplicativeNorms
def GaugeFromMassInput : Prop := CoefficientNormProperties
def FixedOrthonormalStep : Prop := GlobalGeometryInputs → FrameAutomorphismInvariance → InvariantBasisDescent → SubmultiplicativeNorms → CoefficientNormProperties → FixedOrthonormalBasis
def HatNormStep : Prop := GlobalGeometryInputs → FrameAutomorphismInvariance → SubmultiplicativeNorms → FixedOrthonormalBasis → HatNormProperties
def HatNormConclusionStep : Prop := GlobalGeometryInputs → FrameAutomorphismInvariance → InvariantBasisDescent → EventuallyOrthonormal → SubmultiplicativeNorms → CoefficientNormProperties → FixedOrthonormalBasis → HatNormProperties → MainResults

end Statements3

structure MainInputs2 : Prop where
  forms2 : Approximation3
  kernel2 : SplitSectionDimension
  map_inl3 : IntegralPluricanonicalLifting
  chains : BranchChainOrderBounds
  eval : Statements3.DivisorInterpolation
  glueing : Statements3.GluedRiemannRoch
  reduce : Statements3.ReductionFinrankBoundAndLifting
  twist : Statements3.SectionFamilyProperties
  realize : Statements3.GeneratorTwistValuation
  gaussSupNorm : Statements3.GaussSupFormula
  commutesD : Statements3.FrameAutomorphismInvariance

end ArithmeticCore.ValuedFunctionFields
