/- Reading edition
States the propositions for each step of the wide-scale argument, such as scale existence,
lifting, package properties, monotonicity, scaling, global models and pairings, as
implications from common hypotheses.
-/

import P.SurfaceInequalities.W.WideScaleLocalPackages

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.IsAdmissible9

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

structure AuxiliaryHypotheses : Prop where
  k : GaloisBasis
  projectiveIndex : ProjectiveLineToolkit
  gen : LocalDivisorGeneratorLaws
  genSpec : MatrixHeightUniformity
  logSummable : DualBoundOfLocalShift
  matrixNormDrop : MatrixDropDeterminantBounds
  flags : dropReduction
  transversal : SuccessiveMinimaSplit
  generation3 : ExistsGeneralCaseBasis
  genBound : HeightPairingLowerBound
  thin : UniformBoxBoundStatement
  flag : TaggedSpanAndBasis
  localData15 : TriangularGadgetBounds
  twist : SectionFamilyProperties
  canonical2 : DerivationDivisorBalance
  mean : BranchPlaceResidueFormula
  adapted : AdaptedBasisExistence
  frames : FramesExistence
  generators4 : DirectionalBoundExistence
  span : Span
  ideal : LocalDropAssembly.SignedParameterGeneratorBounds
  slotData2 : ExpressionBoundExistence
  canonicalData : AdmissibleExtensionBuild
  zeros : OrderSumBound
  placeData5 : BasisChangeInvariance
  finiteness8 : ExtensionExistenceWithKernelInclusion
  closure : ExtensionDerivationsOnAlgebraicClosure
  mainEstimate : compatibleActionExists
  boundData : countSymmetryTransport
  bounded : LocalDropAssembly.Bounded2
  comparison8 : cofiniteGenericBehavior
  glue : FiniteWitnessCondition
  cubicSection : freeSplitConfigExists
  nullstellensatz : GenericLinearCombinationPrinciple
  poleDivisor : sectionDivisorClasses
  horizontal : canonicalPairingFacts
  volume4 : copyBoundBySelfPairing
  vert : isNontrivialCluster

def LocalOrderComparison : Prop := forAllFreeSplitConfigs fun L Ω F _ _ _ _ _ _ X b S M P => ∀ ω, (∀ β ∈ P, M.IsAdmissibleScale b β ω) →
  ∃ N₀ > 0, ∀ N > 0, N₀ ∣ N → ∃ k, WittWeightAtLeast b M P ω N k

def ScaleConstraintsExist : Prop := forAllAdaptedBases fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ ω N k, WittWeightAtLeast b M P ω N k →
  ∃ la, NodeScalingConditions b M P ω io la

def PowerAndSignedTwistDegreeBounds : Prop := forAllFreeSplitConfigs fun L Ω F _ _ _ _ _ _ X b S M P => ∀ N G (k : S.ComponentPlace → ℕ), 0 < N → CanonicalGeneratorDegreeBounds X M N G →
  (∀ β, k (S.other4 β) = k β) → (∀ β, k β ≤ N) → CanonicalGeneratorDegreeBounds X M (N * N) (G ^ N) ∧ ∀ ε : F, ε = 1 ∨ ε = -1 → ∀ q : S.ComponentPlace → F,
    (∀ β, q β = if β ∈ P ∨ S.other4 β ∈ P then M.par β + ε * M.par (S.other4 β) else 1) →
      CompatibleLocalGenerators M (fun β => G β ^ N * q β ^ k β) ∧ ∀ i, S.d i + 2 < componentDegree M (fun β => G β ^ N * q β ^ k β) i

def SignedTwistDegreeBounds {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : NodalConfiguration L} (M : GaussianRayAgreement Ω F S)
    (P : Finset S.ComponentPlace) (G : S.ComponentPlace → F) (k : S.ComponentPlace → ℕ) : Prop := CompatibleLocalGenerators M G ∧ (∀ β, 1 ≤ k β) ∧ ∀ ε : F, ε = 1 ∨ ε = -1 →
  ∀ q : S.ComponentPlace → F, (∀ β, q β = if β ∈ P ∨ S.other4 β ∈ P then M.par β + ε * M.par (S.other4 β) else 1) →
    CompatibleLocalGenerators M (fun β => G β * q β ^ k β) ∧ ∀ i, S.d i + 2 < componentDegree M (fun β => G β * q β ^ k β) i

def BranchValuationAndApproximation : Prop := forAllFreeSplitConfigs fun L Ω F _ _ _ _ _ _ X b S M P => ∀ G k, SignedTwistDegreeBounds M P G k →
  (∃ J : Finset F, ∀ β V, DominatesBranchChart M P β V → J.sup V.valuation = V.valuation (G β * selectedParameter M P β ^ k β)) ∧
  ∀ β₀, ∃ s : F, ∀ β V, DominatesBranchChart M P β V →
    (s - if β = β₀ ∨ S.other4 β = β₀ then G β₀ else 0) / (G β * selectedParameter M P β ^ k β) ∈ V

def Lift : Prop := forAllAdaptedBases fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam G k, CompatibleLocalApproximations E M P io f lam →
  SignedTwistDegreeBounds M P G k → ∃ Γ : Finset (SubFamily F ρ), ∀ β V, DominatesBranchChart M P β V →
    (Γ.sup fun g => V.valuation g.2) = V.valuation (G β * selectedParameter M P β ^ k β / M.gen E.X β) ∧
    ∀ g ∈ Γ, g - g.2 • (lam β, 1) ∈ scaledSpan V (G β * selectedParameter M P β ^ k β)
      (insert ((selectedParameter M P β ^ 2)⁻¹ • up F (selectedCoordinateVector P io (1 : Fin ρ → Ω) β)) (scaledCoordinateLifts F (1 : Fin ρ → Ω)))

def LocalGeneratorsExist : Prop := forAllAdaptedBases fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam n G k ω la τ,
  CompatibleLocalApproximations E M P io f lam → CanonicalGeneratorDegreeBounds E.X M n G → SignedTwistDegreeBounds M P G k → NodeScalingConditions b M P ω io la →
    ∃ d d', LocalGeneratorPackage E.X M P τ lam G k io la d d'

def PencilMembership : Prop := forAllAdaptedBases fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam G (c : L) d,
  CompatibleLocalApproximations E M P io f lam → IntegralDerivationLift E b M (t - algebraMap L Ω c) lam → LocalGeneratorSystem E.X M P (t - algebraMap L Ω c) lam G d →
    (∀ β ∈ P, b ((t - algebraMap L Ω c) * E.κ (io β)) ≤ M.v (S.other4 β).1 (M.par β)) ∧
    ∀ β (V : ValuationSubring F), (∀ a ∈ M.CoordPolynomial β, a ∈ V) →
      ((algebraMap Ω F (t - algebraMap L Ω c))⁻¹, 0) ∈ pencilGeneratorSet E d ∧
      contractPair E.κ (lam β, 1) ∈ scaledSpan V (M.gen E.X β) (pencilGeneratorSet E d)

def ForAllLocalPackages (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] (_ : Ω)
    (ρ r : ℕ) (_ : Ext Ω F ρ r) (_ : Fin r → F →ₗ[Ω] Ω) (_ : Valuation Ω ℝ≥0) (S : NodalConfiguration L), GaussianRayAgreement Ω F S →
      Finset S.ComponentPlace → Ω → ℕ → ℕ → Finset (GeneratorDatum Ω F ρ) → Finset (GeneratorDatum Ω F ρ) → Prop) : Prop :=
  forAllAdaptedBases fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam n N G k ω la (c : L) d d', CompatibleLocalApproximations E M P io f lam →
    CanonicalGeneratorDegreeBounds E.X M n G → IntegralDerivationLift E b M (t - algebraMap L Ω c) lam → 0 < N → WittWeightAtLeast b M P ω N k → NodeScalingConditions b M P ω io la →
      LocalGeneratorPackage E.X M P (t - algebraMap L Ω c) lam G k io la d d' → p L Ω F t ρ r E ξ b S M P ω n N d d'

def PackageAdmissible : Prop := ForAllLocalPackages fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P ω n N d d' => PreservesConstantsAndValuation E n d ∧ ContainsScaledCoordinateLifts d d ∧ ContainsScaledCoordinateLifts d d'

def PackageLocalWeights : Prop := ForAllLocalPackages fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P ω n N d d' =>
  (∀ V, IsUnitBounded b V → LocalSpanValuationCondition t E N b d d' V) ∧ ∃ c : L, ∀ v ∈ coefficientLattice b d, b (E.κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1

def PackageDropBound : Prop := ForAllLocalPackages fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P ω n N d d' =>
  ∀ y, localDropBound E.X b M P ω ξ ≤ y → determinantDropBound E b d (∑ β ∈ P, size2 (b ω) ^ 2 / M.branchLength β) y

def PackageCountBound : Prop := ForAllLocalPackages fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P ω n N d d' =>
  ∃ μ 𝒱, Count2 t E n b d μ 𝒱 (N ^ 2 * ∑ β ∈ P, size2 (b ω) ^ 2 / M.branchLength β)

def GrowthFunctionChangeOfBasis : Prop := ForAllValidExtensions fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ m : Matrix (Fin ρ) (Fin ρ) Ω, m.det ≠ 0 →
  ∀ n N (b : NormalizedPlace L t) d d' y, Good L t (E.changeBasis m) n N b.1 d d' y →
    Good L t E n N b.1 (d.image (GeneratorDatum.changeBasis m)) (d'.image (GeneratorDatum.changeBasis m)) y

def GrowthFunctionExistenceOfLocalData : Prop := ForAllValidExtensions fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : NormalizedPlace L t) (S : NodalConfiguration L) (M : GaussianRayAgreement Ω F S) P ω
  N G k y, FreeSplitConfiguration E.X b.1 M P → 0 < N → CanonicalGeneratorDegreeBounds E.X M N G → WittWeightAtLeast b.1 M P ω N k → localDropBound E.X b.1 M P ω ξ ≤ y →
    ∃ d d', Good L t E (N * N) N b.1 d d' y

def ModelTransport : Prop := ForAllValidExtensions fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ j, E.PreservesExtension L t j → ∀ (b b' : NormalizedPlace L t) n N d d' y,
  b.IsPullbackBy j.τ b' → Good L t E n N b'.1 d d' y → Good L t E n N b.1 (d.image (GeneratorDatum.mapEmbedding2 j)) (d'.image (GeneratorDatum.mapEmbedding2 j)) y

def GrowthFunctionBoundedEnlargement : Prop := ForAllValidExtensions fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : NormalizedPlace L t) n N d d' e e' y,
  Good L t E n N b.1 d d' y → d ⊆ e → d' ⊆ e' → (∀ i ∈ e, i ∈ d ∨ IsBoundedByFamily b.1 d i) → (∀ i ∈ e', IsLocallySpanned b.1 d' i) →
    Good L t E n N b.1 e e' y

def InfiniteDepthScaling : Prop := ForAllValidExtensions fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : NormalizedPlace L t) n N d d' y (c : Ω), c ≠ 0 →
  Good L t E n N b.1 d d' y → Good L t E n N b.1 (d.image (GeneratorDatum.scale15 c)) (d'.image (GeneratorDatum.scale15 c)) y

def CofiniteExtensionDataOfOnePoint : Prop := ForAllValidExtensions fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b₀ : NormalizedPlace L t) n N d d', 0 < N →
  AdmissibleLocalExtensionData L t E n N b₀.1 d d' → AlmostEverywhereOnPlaces fun b : NormalizedPlace L t => AdmissibleLocalExtensionData L t E n N b.1 d d' ∧ LocalDropAssembly.AdmissibleLocalExtensionData L t E n b.1 d

def Bounded2 : Prop := ForAllValidExtensions fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b₀ b₁ : NormalizedPlace L t) n N d d' e e',
  AdmissibleLocalExtensionData L t E n N b₀.1 d d' → AdmissibleLocalExtensionData L t E n N b₁.1 e e' → ∃ A : Finset Ω, ∀ (b : NormalizedPlace L t) (c c' : Ω), c ≠ 0 →
    b.1 c' ≤ b.1 c → (∀ a ∈ A, b.1 (c' * a) ≤ b.1 c) → ∀ i ∈ e', IsLocallySpanned b.1 (d'.image (GeneratorDatum.scale15 c)) (i.scale15 c')

def GrowthApproximationInFirstMoment : Prop := ForAllValidExtensions fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (φ : NormalizedPlace L t → ℝ) (ε : ℝ), IsAdmissiblePlaceFunction φ →
  (∀ b, HasLocalDropBound L E.X b.1 ξ (φ b)) → 0 < ε → ∃ (y : NormalizedPlace L t → ℝ) (n N : ℕ), 0 < N ∧ IsAdmissiblePlaceFunction y ∧
    mean2 y ≤ mean2 φ + ε ∧ ∀ b, ∃ d d', Good L t E n N b.1 d d' (y b)

def UniformGrowthWitnessExistence : Prop := ForAllValidExtensions fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (y : NormalizedPlace L t → ℝ) n N, 0 < N → IsAdmissiblePlaceFunction y →
  (∀ b, ∃ d d', Good L t E n N b.1 d d' (y b)) → ∃ d d', ∀ b, Good L t E n N b.1 d d' (y b)

def PointedCurveExistence : Prop := ForAllValidExtensions fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (z : NormalizedPlace L t → ℝ) (n : ℕ) d, IsAdmissiblePlaceFunction z →
  PreservesConstantsAndValuation E n d → (∀ b, ∃ z' μ 𝒱, z' ≤ z b ∧ Count2 t E n b.1 d μ 𝒱 z') →
    HoldsForGenericLinearCombination L Ω (fun i : d => i.1.g.2) (IsAdmissible8 L t E d (n + 1) z) ∧ HoldsForGenericLinearCombination L Ω (fun i : d => i.1.s) (IsAdmissible8 L t E d n 0) ∧
      HoldsForGenericLinearCombination L Ω (fun q : E.l => q.1) (IsAdmissible8 L t E d 3 0)

def LogarithmicDataOfExtension : Prop := forAllIntersectionPairings fun L Ω F K _ _ _ _ _ _ _ _ _ t ρ r E B => ∀ (A A' : Derivation ℤ K K) n N d d', 0 < N →
  (∀ f, A (algebraMap F K f) = algebraMap F K (E.a f) ∧ A' (algebraMap F K f) = algebraMap F K (E.X.D f)) →
  (∀ b : NormalizedPlace L t, AdmissibleLocalExtensionData L t E n N b.1 d d') → ∀ (s : ℕ) (π : Matrix (Fin s) (Fin ρ) Ω) κ'
    (ν' : NormalizedPlace L t → (Fin s → Ω) → ℝ≥0), HasGaloisOrthonormalBasis ν' (⊤ : Submodule Ω (Fin s → Ω)) →
    (∀ b, ∀ v ∈ coefficientLattice b.1 d, ν' b (π *ᵥ v) ≤ 1) → κ' ᵥ* π = E.κ → boundedByFiniteCentres ν' κ' → Vojta L Ω (generatorDefectDivisor t K E d) ∧
      ∃ P G G' Ψ, WideScaleLogarithmicData A A' κ' ν' P G G' Ψ N (hCompatR2 K d) (c1_2 t K E) ((1 / N : ℚ) • generatorDefectDivisor t K E d)

def DivisorConeGeneration : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K],
  (∀ (ι : Type) [Fintype ι] (s : ι → K), IsPolarizedBound (localSelection s)) ∧ (∀ D D' : RationalDivisor K, IsPolarizedBound D → IsPolarizedBound D' → IsPolarizedBound (D + D')) ∧
  (∀ (q : ℚ) (D : RationalDivisor K), 0 ≤ q → IsPolarizedBound D → IsPolarizedBound (q • D)) ∧ ∀ D : RationalDivisor K, ∃ D', IsPolarizedBound D' ∧ IsPolarizedBound (D' - D)

def SpanSumStatement : Prop := ∀ (K W : Type) [Field K] [IsAlgClosed K] [AddCommGroup W] [Module K W] (G₁ G₂ : Finset W)
  (D D₁ D₂ : RationalDivisor K), IsPolarizedBound (D - D₁) → IsPolarizedBound (D - D₂) → ∃ G : Finset W, ∀ V u u₁ secondVolume, RepresentsDivisorValuation D V u → RepresentsDivisorValuation D₁ V u₁ →
    RepresentsDivisorValuation D₂ V secondVolume → unitSubmodule G V = scaledSpan V (u / u₁) G₁ ⊔ scaledSpan V (u / secondVolume) G₂

def WideScaleLogarithmicReduction : Prop := ForAllFieldTowers fun L Ω K _ _ _ _ _ t x => ∀ A A', DerivationPair L t x A A' → ∀ (r : ℕ) κ
  (ν : NormalizedPlace L t → (Fin r → Ω) → ℝ≥0) P G G' Ψ N D baseVec2 orthVec Q, WideScaleLogarithmicData A A' κ ν P G G' Ψ N D baseVec2 orthVec → IsPolarizedBound Q →
    IsPolarizedBound (D - orthVec + Q) → ∃ (H H' : _) (D' : _) (k : ℕ), LogarithmicGeneratorData A A' κ ν P H D' baseVec2 orthVec ∧
      Sub L Ω H H' D' (D - orthVec + Q + (k : ℚ) • eval2 K t)

def NefPairingStatement : Prop := ForAllFieldTowers fun L Ω K _ _ _ _ _ t x => ∀ B, IsIntersectionPairing L t x B → (∀ D, IsPolarizedBound D → isNef L Ω B D) ∧
  ∀ (r : ℕ) (G G' : Finset (SubFamily K (r + 1))) D D' (ε : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω) e M, Sub L Ω G G' D D' →
    basisExtendsRows ε e → IsDominatingDivisorFamily L Ω G e M → isNef L Ω B (M (Fin.last r).castSucc - D + D')

def SelfIntersectionBoundOfNonnegFlagDegrees : Prop := ForAllTaggedSlots fun L Ω K _ _ _ _ _ t x r ν P G D baseVec2 orthVec => ∀ B z G' D', IsIntersectionPairing L t x B →
  IntersectionFormConditions L t B (D' + orthVec) baseVec2 orthVec z → isNef L Ω B D' → Sub L Ω G G' D D' →
  (∀ i, 0 ≤ flagDegreeIncrement (Ω := Ω) ν (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω) i) →
    B baseVec2 baseVec2 ≤ avgLogCovolume ν (⊤ : Submodule Ω (Fin (r + 1) → Ω)) * B (eval2 K t) baseVec2 + 3 * z

def TangentSolutionStep : Prop := AuxiliaryHypotheses → LocalOrderComparison
def ScaleExistenceStep : Prop := AuxiliaryHypotheses → ScaleConstraintsExist
def PowerAndSignedTwistBoundsOfInputs : Prop := AuxiliaryHypotheses → PowerAndSignedTwistDegreeBounds
def SeparatedByPointsStep : Prop := AuxiliaryHypotheses → BranchValuationAndApproximation
def liftStep5 : Prop := AuxiliaryHypotheses → Lift
def LocalGeneratorsStep : Prop := AuxiliaryHypotheses → BranchValuationAndApproximation → Lift → LocalGeneratorsExist
def PencilMembershipStep : Prop := AuxiliaryHypotheses → PencilMembership
def PackageAdmissibleStep : Prop := AuxiliaryHypotheses → PackageAdmissible
def PackageWeightsStep : Prop := AuxiliaryHypotheses → PencilMembership → PackageLocalWeights
def PackageDropStep : Prop := AuxiliaryHypotheses → PackageDropBound
def PackageCountStep : Prop := AuxiliaryHypotheses → PackageCountBound
def ShiftCompatibleStep : Prop := AuxiliaryHypotheses → GrowthFunctionChangeOfBasis
def GapChangeCriterionOfInputs : Prop := AuxiliaryHypotheses → ModelTransport
def monotoneSubadditiveReduction : Prop := AuxiliaryHypotheses → GrowthFunctionBoundedEnlargement
def InfiniteDepthScalingOfInputs : Prop := AuxiliaryHypotheses → InfiniteDepthScaling
def CofiniteExtensionDataOfInputs : Prop := AuxiliaryHypotheses → CofiniteExtensionDataOfOnePoint
def BoundednessReduction : Prop := AuxiliaryHypotheses → Bounded2
def GrowthApproximationOfInputs : Prop := AuxiliaryHypotheses → LocalOrderComparison → GrowthFunctionExistenceOfLocalData → ModelTransport → GrowthApproximationInFirstMoment
def globalModelReduction : Prop := AuxiliaryHypotheses → ModelTransport → GrowthFunctionBoundedEnlargement → InfiniteDepthScaling → CofiniteExtensionDataOfOnePoint → Bounded2 → UniformGrowthWitnessExistence
def PointedCurveExistenceOfInputs : Prop := AuxiliaryHypotheses → PointedCurveExistence
def LogarithmicDataOfExtensionInputs : Prop := AuxiliaryHypotheses → LogarithmicDataOfExtension
def DivisorConeGenerationStatement : Prop := DivisorConeGeneration
def FiniteSpanCombinationStatement : Prop := SpanSumStatement
def WideScaleReductionOfInputs : Prop := AuxiliaryHypotheses → DivisorConeGeneration → SpanSumStatement → WideScaleLogarithmicReduction
def NefPairingStep : Prop := AuxiliaryHypotheses → NefPairingStatement
def SelfIntersectionBoundOfInputs : Prop := AuxiliaryHypotheses → LeadingDivisorExistence → LeadingDivisorQuadraticBound → NefPairingStatement → SelfIntersectionBoundOfNonnegFlagDegrees

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.IsAdmissible9
