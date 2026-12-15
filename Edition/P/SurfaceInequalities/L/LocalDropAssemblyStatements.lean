/- Reading edition
Defines divisor classes and the many propositions used in the local drop argument,
including symmetry transport, cofinite behavior, pairing bounds and their reduction
implications.
-/

import P.SurfaceInequalities.L.LocalDropStatementGraph
import P.SurfaceInequalities.L.LocalDropStatementInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

section CMFieldProperties2

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ} {t : Ω}

structure ContinuousExtensionLifts (E : Ext Ω F ρ r) (N : FiniteIntermediateField L t) (j : (Ω ≃ₐ[N.1] Ω) → SemilinearFieldIso Ω F F) : Prop where
  base : ∀ γ c, (j γ).τ c = γ c
  fixed : ∀ γ, E.PreservesExtension L t (j γ)
  one : ∀ f, (j 1).σ f = f
  cont : ∀ f, ∃ N' : FiniteIntermediateField L t, ∀ γ γ', (∀ a ∈ N'.1, γ a = γ' a) → (j γ).σ f = (j γ').σ f

variable (L Ω) in
def HoldsForGenericLinearCombination {ι : Type} [Fintype ι] (s : ι → F) (p : F → Prop) : Prop :=
  ∃ Z : Finset (ι → L), 0 ∉ Z ∧ ∀ l : ι → L, (∀ z ∈ Z, l ⬝ᵥ z ≠ 0) → p (∑ i, mapConstant Ω (l i) * s i)

variable (K : Type) [Field K] [Algebra Ω K] [Algebra F K] (t) (E : Ext Ω F ρ r) (d : Finset (GeneratorDatum Ω F ρ))

def hCompatR2 : RationalDivisor K := localSelection (algebraMap F K ∘ fun i : d => i.1.s)

def c1_2 : RationalDivisor K := (1 / 3 : ℚ) • (localSelection (algebraMap F K ∘ fun q : E.l => q.1) - (E.k : ℚ) • eval2 K t)

def generatorDefectDivisor : RationalDivisor K := hCompatR2 K d + c1_2 t K E - localSelection (algebraMap F K ∘ fun i : d => i.1.g.2)

variable (L) in
def IsAdmissible8 (n : ℤ) (z : NormalizedPlace L t → ℝ) (q : F) : Prop := ∀ b, ∃ μ, depthCondition t E b.1 d μ ∧ weightedDivisorSum E.X μ n q ≤ z b

end CMFieldProperties2

def forAllIntersectionPairings (p : ∀ (L Ω F K : Type) [Field L] [Field Ω] [Field F] [Field K] [Algebra L Ω] [Algebra Ω F] [Algebra Ω K]
    [Algebra F K] [IsCurveFunctionField Ω F] (_ : Ω) (ρ r : ℕ), Ext Ω F ρ r → (RationalDivisor K →ₗ[ℚ] RationalDivisor K →ₗ[ℚ] ℝ) → Prop) : Prop :=
  ForAllValidExtensions fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (K : Type) [Field K] [Algebra Ω K] [Algebra F K] [IsScalarTower Ω F K],
    FunctionFieldBase Ω (algebraMap F K E.X.x) → ∀ B, IsIntersectionPairing L t (algebraMap F K E.X.x) B → p L Ω F K t ρ r E B

def ExtensionExistenceWithKernelInclusion : Prop := forAllCopyFamilies fun L Ω F _ _ _ _ _ _ t C => ∀ (r : ℕ) (ξ : Fin r → F →ₗ[Ω] Ω) (d : Derivation ℤ Ω Ω)
  (a : Derivation ℤ F F), d t = 1 → (∀ c, d (algebraMap L Ω c) = 0) → ExtendsDerivation d a →
  (∀ η ∈ C.X.R 2 0, (∀ i, ξ i η = 0) → derivationResidueSum C.X a η = 0) →
    ∃ (ρ : ℕ) (E : Ext Ω F ρ r) (η : _), E.X = C.X ∧ E.Is L t η ξ ∧ ∀ v, E.Ξ *ᵥ v = 0 → E.κ ⬝ᵥ v = 0

def ExtensionDerivationsOnAlgebraicClosure : Prop := ForAllValidExtensions fun L Ω F _ _ _ _ _ _ t ρ r E η ξ =>
  FunctionFieldBase Ω (algebraMap F (AlgebraicClosure F) E.X.x) ∧ 0 < finrank Ω⟮E.X.x⟯ F ∧
  ∃ A A', DerivationPair L t (algebraMap F (AlgebraicClosure F) E.X.x) A A' ∧
    ∀ f, A (algebraMap F _ f) = algebraMap F _ (E.a f) ∧ A' (algebraMap F _ f) = algebraMap F _ (E.X.D f)

def compatibleActionExists : Prop := ForAllValidExtensions fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ N₀ : FiniteIntermediateField L t,
  ∃ (N : FiniteIntermediateField L t) (j : _), N₀.1 ≤ N.1 ∧ ContinuousExtensionLifts E N j

def labelSymmetryTransport : Prop := ForAllValidExtensions fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ j, E.PreservesExtension L t j → ∀ (b b' : NormalizedPlace L t) n d,
  b.IsPullbackBy j.τ b' → (AdmissibleLocalExtensionData L t E n b'.1 d → AdmissibleLocalExtensionData L t E n b.1 (d.image (GeneratorDatum.mapEmbedding2 j))) ∧
    ∀ z y, determinantDropBound E b'.1 d z y → determinantDropBound E b.1 (d.image (GeneratorDatum.mapEmbedding2 j)) z y

def countSymmetryTransport : Prop := ForAllValidExtensions fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ j, E.PreservesExtension L t j → ∀ (b b' : NormalizedPlace L t) n d μ 𝒱 z,
  b.IsPullbackBy j.τ b' → Count2 t E n b'.1 d μ 𝒱 z → ∃ μ' hMem3, Count2 t E n b.1 (d.image (GeneratorDatum.mapEmbedding2 j)) μ' hMem3 z ∧
    ∀ (k : ℤ) q, q ≠ 0 → weightedDivisorSum E.X μ' k (j.σ q) = weightedDivisorSum E.X μ k q

def GrowthFunctionBoundedEnlargement : Prop := ForAllValidExtensions fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : NormalizedPlace L t) n d d' y, Good L t E n b.1 d y →
  d ⊆ d' → (∀ i ∈ d', i ∈ d ∨ IsBoundedByFamily b.1 d i) → Good L t E n b.1 d' y

def InfiniteDepthScaling : Prop := ForAllValidExtensions fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : NormalizedPlace L t) n d y (c : Ω), c ≠ 0 →
  Good L t E n b.1 d y → Good L t E n b.1 (d.image (GeneratorDatum.scale15 c)) y

def Bounded2 : Prop := ForAllValidExtensions fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b₀ : NormalizedPlace L t) n d d', AdmissibleLocalExtensionData L t E n b₀.1 d →
  PreservesConstantsAndValuation E n d' → ∃ A : Finset Ω, ∀ (b : NormalizedPlace L t) (c c' : Ω), c ≠ 0 → b.1 c' ≤ b.1 c → (∀ a ∈ A, b.1 (c' * a) ≤ b.1 c) →
    ∀ i ∈ d', IsBoundedByFamily b.1 (d.image (GeneratorDatum.scale15 c)) (i.scale15 c')

def cofiniteGenericBehavior : Prop := ForAllValidExtensions fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ n d, PreservesConstantsAndValuation E n d → AlmostEverywhereOnPlaces fun b : NormalizedPlace L t =>
  coefficientLattice b.1 d = {v | ∀ j, b.1 (v j) ≤ 1} ∧ determinantDropBound E b.1 d 0 0 ∧ (∀ v ∈ coefficientLattice b.1 d, b.1 (E.κ ⬝ᵥ v * t) ≤ 1) ∧
  Count2 t E n b.1 d 0 ∅ 0 ∧ ∀ V, IsUnitBounded b.1 V → supScalarValuation d V ≠ 0 ∧ supSecondValuation d V ≠ 0 ∧
    supSecondValuation d V ^ 3 * baseValuationPower t E V = supScalarValuation d V ^ 3 * E.l.sup V.valuation

def CofiniteExtensionDataOfOnePoint : Prop := ForAllValidExtensions fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b₀ : NormalizedPlace L t) n d, AdmissibleLocalExtensionData L t E n b₀.1 d →
  AlmostEverywhereOnPlaces fun b : NormalizedPlace L t => AdmissibleLocalExtensionData L t E n b.1 d

def FiniteWitnessCondition : Prop := ForAllTranscendentalElements fun L Ω _ _ _ t => ∀ (I : Type) (N : FiniteIntermediateField L t) (scale15 : Ω → I → I)
  (mv : (Ω ≃ₐ[N.1] Ω) → I → I) (p : NormalizedPlace L t → Finset I → Prop) (dom : NormalizedPlace L t → Finset I → I → Prop),
  (∀ i, ∃ N' : FiniteIntermediateField L t, ∀ γ γ', (∀ a ∈ N'.1, γ a = γ' a) → mv γ i = mv γ' i) →
  (∀ (γ : Ω ≃ₐ[N.1] Ω) b b' d, b.IsPullbackBy γ b' → p b' d → p b (d.image (mv γ))) → (∀ b, ∃ d, p b d) →
  (∀ b d, p b d → AlmostEverywhereOnPlaces fun b' => p b' d) → (∀ b d d', p b d → d ⊆ d' → (∀ i ∈ d', i ∈ d ∨ dom b d i) → p b d') →
  (∀ b d c, c ≠ 0 → p b d → p b (d.image (scale15 c))) →
  (∀ b₀ b₁ d d', p b₀ d → p b₁ d' → ∃ A : Finset Ω, ∀ b c c', c ≠ 0 → b.1 c' ≤ b.1 c →
    (∀ a ∈ A, b.1 (c' * a) ≤ b.1 c) → ∀ i ∈ d', dom b (d.image (scale15 c)) (scale15 c' i)) → ∃ d, ∀ b, p b d

def freeSplitConfigExists : Prop := ForAllValidExtensions fun L Ω F _ _ _ _ _ _ t ρ r E η ξ =>
  (∀ b : NormalizedPlace L t, ∃ (S : NodalConfiguration L) (M : GaussianRayAgreement Ω F S), FreeSplitConfiguration E.X b.1 M ∅) ∧ AlmostEverywhereOnPlaces fun b : NormalizedPlace L t =>
    ∃ (S : NodalConfiguration L) (M : GaussianRayAgreement Ω F S), FreeSplitConfiguration E.X b.1 M ∅ ∧ S.nodeSupport2 = ∅ ∧ localDropBound E.X b.1 M ∅ ξ ≤ 0

def GrowthApproximationInFirstMoment : Prop := ForAllValidExtensions fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (φ : NormalizedPlace L t → ℝ) (ε : ℝ), IsAdmissiblePlaceFunction φ →
  (∀ b, PolynomialEstimates L E.X b.1 ξ (φ b)) → 0 < ε → ∃ (y : NormalizedPlace L t → ℝ) (n : ℕ), IsAdmissiblePlaceFunction y ∧ mean2 y ≤ mean2 φ + ε ∧
    ∀ b, ∃ d, Good L t E n b.1 d (y b)

def UniformGrowthWitnessExistence : Prop := ForAllValidExtensions fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (y : NormalizedPlace L t → ℝ) n, IsAdmissiblePlaceFunction y →
  (∀ b, ∃ d, Good L t E n b.1 d (y b)) → ∃ d, ∀ b, Good L t E n b.1 d (y b)

def GenericLinearCombinationPrinciple : Prop := ∀ (L Ω F : Type) [Field L] [Infinite L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (ι : Type)
  [Fintype ι] (s : ι → F), (∀ p, HoldsForGenericLinearCombination L Ω s p → ∃ l : ι → L, p (∑ i, mapConstant Ω (l i) * s i)) ∧ (s ≠ 0 →
    ∀ 𝒱 : Finset (ValuationSubring F), (∀ V ∈ 𝒱, Over L Ω V) →
      HoldsForGenericLinearCombination L Ω s fun q => q ≠ 0 ∧ ∀ V ∈ 𝒱, V.valuation q = Finset.univ.sup fun i => V.valuation (s i))

def sectionDivisorClasses : Prop := ForAllValidExtensions fun L Ω F _ _ _ _ _ _ t ρ r E η ξ =>
  ((fun q : E.l => q.1) ≠ 0 ∧ poleDivisor Ω (fun q : E.l => q.1) = (3 : ℤ) • E.X.K) ∧ ∀ n d, PreservesConstantsAndValuation E n d →
    ((fun i : d => i.1.s) ≠ 0 ∧ poleDivisor Ω (fun i : d => i.1.s) = (n : ℤ) • E.X.K) ∧
    ((fun i : d => i.1.g.2) ≠ 0 ∧ poleDivisor Ω (fun i : d => i.1.g.2) = (n + 1 : ℤ) • E.X.K) ∧
    ∀ i ∈ d, i.s ∈ E.X.R n 0 ∧ i.g.2 ∈ E.X.R (n + 1) 0

def PointedCurveExistence : Prop := ForAllValidExtensions fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (y z : NormalizedPlace L t → ℝ) (n : ℕ) d, IsAdmissiblePlaceFunction z →
  (∀ b, Good L t E n b.1 d (y b)) → (∀ b z', determinantDropBound E b.1 d z' (y b) → z' ≤ z b) →
    HoldsForGenericLinearCombination L Ω (fun i : d => i.1.g.2) (IsAdmissible8 L t E d (n + 1) z) ∧ HoldsForGenericLinearCombination L Ω (fun i : d => i.1.s) (IsAdmissible8 L t E d n 0) ∧
      HoldsForGenericLinearCombination L Ω (fun q : E.l => q.1) (IsAdmissible8 L t E d 3 0)

def PlaceHeightMomentMinorant : Prop := ForAllValidExtensions fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ n d, PreservesConstantsAndValuation E n d → ∀ y : Place5 Ω F,
  ∃ ψ : NormalizedPlace L t → ℝ, IsAdmissiblePlaceFunction ψ ∧ 3 * mean2 ψ = 3 * negativeFirstMoment L (fun i : d => i.1.s) t y + negativeFirstMoment L (fun q : E.l => q.1) t y -
    E.k - 3 * negativeFirstMoment L (fun i : d => i.1.g.2) t y ∧ ∀ b μ, depthCondition t E b.1 d μ → ψ b ≤ μ y

def pairingFirstMomentBound : Prop := forAllIntersectionPairings fun L Ω F K _ _ _ _ _ _ _ _ _ t ρ r E B => ∀ n d, PreservesConstantsAndValuation E n d → ∀ (ι : Type) [Fintype ι]
  (s : ι → F) (k : ℤ) (z : NormalizedPlace L t → ℝ), s ≠ 0 → poleDivisor Ω s = k • E.X.K → IsAdmissiblePlaceFunction z → HoldsForGenericLinearCombination L Ω s (IsAdmissible8 L t E d k z) →
    finrank Ω⟮E.X.x⟯ F * B (generatorDefectDivisor t K E d) (localSelection (algebraMap F K ∘ s)) ≤ mean2 z

def canonicalPairingFacts : Prop := forAllIntersectionPairings fun L Ω F K _ _ _ _ _ _ _ _ _ t ρ r E B => isNef L Ω B (c1_2 t K E) ∧
  B (eval2 K t) (eval2 K t) = 0 ∧ finrank Ω⟮E.X.x⟯ F * B (eval2 K t) (c1_2 t K E) = 2 * genus2 Ω F - 2

def copyBoundBySelfPairing : Prop := forAllIntersectionPairings fun L Ω F K _ _ _ _ _ _ _ _ _ t ρ r E B => ∀ C : WeightedCopyFamily L F t, C.X = E.X →
  C.twelveLambdaSubMeanDelta ≤ finrank Ω⟮E.X.x⟯ F * B (c1_2 t K E) (c1_2 t K E)

def LogarithmicDataOfExtension : Prop := forAllIntersectionPairings fun L Ω F K _ _ _ _ _ _ _ _ _ t ρ r E B => ∀ (A A' : Derivation ℤ K K) n d
  (ν : NormalizedPlace L t → (Fin ρ → Ω) → ℝ≥0),
  (∀ f, A (algebraMap F K f) = algebraMap F K (E.a f) ∧ A' (algebraMap F K f) = algebraMap F K (E.X.D f)) →
  (∀ b : NormalizedPlace L t, AdmissibleLocalExtensionData L t E n b.1 d) → HasGaloisOrthonormalBasis ν (⊤ : Submodule Ω (Fin ρ → Ω)) →
  (∀ b v, ν b v ≤ 1 ↔ v ∈ coefficientLattice b.1 d) →
    Vojta L Ω (generatorDefectDivisor t K E d) ∧ ∃ G, LogarithmicGeneratorData A A' E.κ ν (hNegS d) G (hCompatR2 K d) (c1_2 t K E) (generatorDefectDivisor t K E d)

def isNontrivialCluster : Prop := forAllIntersectionPairings fun L Ω F K _ _ _ _ _ _ _ _ _ t ρ r E B => ∀ n d (z : NormalizedPlace L t → ℝ) (k : ℕ), PreservesConstantsAndValuation E n d →
  IsAdmissiblePlaceFunction z → Vojta L Ω (generatorDefectDivisor t K E d) → HoldsForGenericLinearCombination L Ω (fun i : d => i.1.g.2) (IsAdmissible8 L t E d (n + 1) z) →
  HoldsForGenericLinearCombination L Ω (fun i : d => i.1.s) (IsAdmissible8 L t E d n 0) → HoldsForGenericLinearCombination L Ω (fun q : E.l => q.1) (IsAdmissible8 L t E d 3 0) →
    IntersectionFormConditions L t B (hCompatR2 K d + (k : ℚ) • eval2 K t) (c1_2 t K E) (generatorDefectDivisor t K E d) (mean2 z / finrank Ω⟮E.X.x⟯ F)

def extensionExistenceReduction : Prop := GaloisBasis → ProjectiveLineToolkit → ExtensionExistenceWithKernelInclusion
def ExtensionDerivationsOfBase : Prop := GaloisBasis → ExtensionDerivationsOnAlgebraicClosure
def compatibleActionReduction : Prop := GaloisBasis → compatibleActionExists
def labelSymmetryReduction : Prop := GaloisBasis → labelSymmetryTransport
def countSymmetryReduction : Prop := GaloisBasis → countSymmetryTransport
def monotoneSubadditiveReduction : Prop := GaloisBasis → GrowthFunctionBoundedEnlargement
def InfiniteDepthScalingOfInputs : Prop := GaloisBasis → InfiniteDepthScaling
def BoundednessReduction : Prop := GaloisBasis → ProjectiveLineToolkit → sectionDivisorClasses → Bounded2
def cofiniteBehaviorReduction : Prop := GaloisBasis → ProjectiveLineToolkit → sectionDivisorClasses → cofiniteGenericBehavior
def CofiniteExtensionDataOfInputs : Prop := GaloisBasis → ProjectiveLineToolkit → sectionDivisorClasses → cofiniteGenericBehavior → CofiniteExtensionDataOfOnePoint
def MainHeightStatementOfBase : Prop := GaloisBasis → FiniteWitnessCondition
def freeSplitReduction : Prop := GaloisBasis → ProjectiveLineToolkit → freeSplitConfigExists
def GrowthApproximationOfInputs : Prop := GaloisBasis → SectionFamilyProperties → GrowthFunctionExistenceOfLocalData → compatibleActionExists → labelSymmetryTransport → countSymmetryTransport → freeSplitConfigExists → GrowthApproximationInFirstMoment
def globalModelReduction : Prop := GaloisBasis → compatibleActionExists → labelSymmetryTransport → countSymmetryTransport → GrowthFunctionBoundedEnlargement → InfiniteDepthScaling → Bounded2 → cofiniteGenericBehavior → CofiniteExtensionDataOfOnePoint → FiniteWitnessCondition →
  UniformGrowthWitnessExistence
def nullstellensatzWitnessStatement : Prop := GenericLinearCombinationPrinciple
def sectionDivisorReduction : Prop := GaloisBasis → sectionDivisorClasses
def PointedCurveExistenceOfInputs : Prop := GaloisBasis → compatibleActionExists → countSymmetryTransport → cofiniteGenericBehavior → GenericLinearCombinationPrinciple → sectionDivisorClasses → PointedCurveExistence
def degreeBalanceReduction : Prop := GaloisBasis → ProjectiveLineToolkit → sectionDivisorClasses → PlaceHeightMomentMinorant
def pairingBoundReduction : Prop := GaloisBasis → GenericLinearCombinationPrinciple → sectionDivisorClasses → PlaceHeightMomentMinorant → pairingFirstMomentBound
def canonicalPairingReduction : Prop := GaloisBasis → ProjectiveLineToolkit → sectionDivisorClasses → canonicalPairingFacts
def copyBoundReduction : Prop := GaloisBasis → ProjectiveLineToolkit → DerivationDivisorBalance → freeSplitConfigExists → sectionDivisorClasses → canonicalPairingFacts → copyBoundBySelfPairing
def LogarithmicDataOfExtensionInputs : Prop := GaloisBasis → ProjectiveLineToolkit → LocalDivisorGeneratorLaws → sectionDivisorClasses → cofiniteGenericBehavior → LogarithmicDataOfExtension
def nontrivialClusterReduction : Prop := GaloisBasis → ExtensionDerivationsOnAlgebraicClosure → sectionDivisorClasses → pairingFirstMomentBound → canonicalPairingFacts → copyBoundBySelfPairing → isNontrivialCluster

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
