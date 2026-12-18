/- Reading edition
Defines twisted local representatives, cyclic a-th root covers, lifting and transfer
properties under homeomorphisms and families, and representability conditions for theta
maps, then organizes them into bundled input structures and implications.
-/

import P.Varieties.A.AnalyticOperatorModelAxiomBundle
import P.Varieties.P.ProjectiveVarietyDeformationFramework

noncomputable section

open MvPolynomial Filter Topology Metric UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel

namespace ProjectiveVarieties2.OperatorModel

variable {n : ℕ}

def valid4 (a : ℕ) {Z : KahlerManifold n} (Γ : Z.M → ℂ) (c : ComplexChart n Z.M) (y : E n) : ℂ := (toMatrix5 (toP c y)).det ^ a * Γ (c.symm y)

def IsCoverDatum (a : ℕ) (Z : KahlerManifold n) (Γ : Z.M → ℂ) : Prop :=
  0 < a ∧ ∀ x, Γ x ≠ 0 ∧ ∃ c : ComplexChart n Z.M, IsHolomorphicChart c ∧ x ∈ c.source ∧ IsHolomorphicNear (valid4 a Γ c) (c x)

def IsChartLift {Y Z : KahlerManifold n} (π : Y.M → Z.M) (c' : ComplexChart n Y.M) (c : ComplexChart n Z.M) : Prop :=
  ∀ y ∈ c'.source, π y ∈ c.source ∧ c' y = c (π y)

structure IsCyclicCover (a : ℕ) (Z : KahlerManifold n) (Γ : Z.M → ℂ) (Y : KahlerManifold n) (π : Y.M → Z.M) (Ω : Y.M → ℂ) : Prop where
  compat15 : IsCoverDatum a Z Γ
  exists_holomorphic_chart_of_graph_projection : ∀ y : Y.M, IsChartLift π (chartAt (E n) y) (chartAt (E n) (π y))
  g : ∀ y, Y.g y = Z.g (π y)
  top : IsLocallyHolomorphic (n := n) Ω
  pow : ∀ y, Ω y ^ a = Γ (π y)
  bij : ∀ x ζ, ζ ^ a = Γ x → ∃! y, π y = x ∧ Ω y = ζ

def twistedFunctionsCompatible (a : ℕ) {Z₀ Z : KahlerManifold n} (Γ₀ : Z₀.M → ℂ) (Γ : Z.M → ℂ) (Φ : Z₀.M ≃ₜ Z.M) : Prop := ∃ ρ : Z₀.M → ℂ, ∀ x,
  ρ x ^ a * Γ₀ x = Γ (Φ x) ∧ ∃ (c₀ : ComplexChart n Z₀.M) (c : ComplexChart n Z.M), IsHolomorphicChart c₀ ∧ IsHolomorphicChart c ∧ x ∈ c₀.source ∧ Φ x ∈ c.source ∧
    ContinuousAt (fun x' => (toMatrix5 (toP c (c (Φ x')))).det * ρ x' / (toMatrix5 (toP c₀ (c₀ x'))).det) x

def hasLocalDbarPotential (Z : KahlerManifold n) (μ : Z.M → E n →L[ℝ] E n) : Prop := ∀ x, ∃ c W θ, ∃ φ : E n → ℂ, IsLocalRepresentative μ c W x ∧
  IsLocalKahlerPrimitive (chartMetric Z.g c) θ (c x) ∧ ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ φ y ∧ ∀ k, antiholomorphicPartial k φ y = ∑ j, W y j * chartMetric Z.g c y j k
def HasLocalPotential (Z : KahlerManifold n) (μ : Z.M → E n →L[ℝ] E n) : Prop := ∃ (w : Z.M → E n) (f : Z.M → ℂ), ∀ c x, IsHolomorphicChart c → x ∈ c.source →
  IsLocalRepresentative μ c (chartVector w c) x ∧ ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) ∧
    ∀ k, antiholomorphicPartial k (f ∘ c.symm) (c x) = ∑ j, chartVector w c (c x) j * chartMetric Z.g c (c x) j k

def forAllCovers (p : ∀ (n _a : ℕ) (Z : KahlerManifold n) (fZ : Z.M → ℂ) (Y : KahlerManifold n) (fibreMap2 : Y.M → Z.M) (fY : Y.M → ℂ), Prop) : Prop :=
  ∀ (n a : ℕ) (Z : KahlerManifold n) (Γ : Z.M → ℂ) (Y : KahlerManifold n) (π : Y.M → Z.M) (Ω : Y.M → ℂ), IsCyclicCover a Z Γ Y π Ω → p n a Z Γ Y π Ω

def powerFunctionLocalFacts : Prop := ∀ (n a : ℕ) (Z : KahlerManifold n) (Γ : Z.M → ℂ), IsCoverDatum a Z Γ →
  (∀ (c : ComplexChart n Z.M) x, IsHolomorphicChart c → x ∈ c.source → IsHolomorphicNear (valid4 a Γ c) (c x) ∧ valid4 a Γ c (c x) ≠ 0 ∧
    (∀ c' : ComplexChart n Z.M, IsHolomorphicChart c' → x ∈ c'.source → (toMatrix5 (toP c (c x))).det = (toMatrix5 (toP c' (c' x))).det *
      (toMatrix5 (translateWitt c c' (c x))).det ∧ IsHolomorphicNear (fun y => (toMatrix5 (translateWitt c c' y)).det) (c x)) ∧
    ∀ ζ, ζ ^ a = valid4 a Γ c (c x) → ∃ r : E n → ℂ, r (c x) = ζ ∧ IsHolomorphicNear r (c x) ∧ ∀ᶠ y in 𝓝 (c x), r y ^ a = valid4 a Γ c y) ∧
  ∀ Γ', IsCoverDatum a Z Γ' → IsLocallyConstant fun x => Γ' x / Γ x

def CyclicCoversExist : Prop := ∀ (n a : ℕ) (Z : KahlerManifold n) (Γ : Z.M → ℂ), IsCoverDatum a Z Γ →
  ∃ (Y : KahlerManifold n) (π : Y.M → Z.M) (Ω : Y.M → ℂ), IsCyclicCover a Z Γ Y π Ω

def CyclicCoverIsCovering : Prop := forAllCovers fun n a Z _ Y π _ => Continuous π ∧ Function.Surjective π ∧
  (∀ (c : ComplexChart n Z.M) y, π y ∈ c.source → ∃ c', y ∈ c'.source ∧ IsChartLift π c' c) ∧
  (∀ c' (c : ComplexChart n Z.M), IsChartLift π c' c → (IsHolomorphicChart c → IsHolomorphicChart c') ∧
    (∀ z ∈ c'.target, z ∈ c.target ∧ π (c'.symm z) = c.symm z ∧ toP c' z = toP c z ∧ fromChartDeriv c' z = fromChartDeriv c z) ∧
    ∀ μ W, ∀ y ∈ c'.source, IsLocalRepresentative μ c W (π y) → IsLocalRepresentative (μ ∘ π) c' W y) ∧
  (∀ μ : Z.M → E n →L[ℝ] E n, (IsLocallyDbarExact μ → IsLocallyDbarExact (μ ∘ π)) ∧ (IsGloballyDbarExact μ → IsGloballyDbarExact (μ ∘ π)) ∧ (hasLocalDbarPotential Z μ → hasLocalDbarPotential Y (μ ∘ π))) ∧
  ∀ (c : ComplexChart n Z.M), ∀ x ∈ c.source, ∃ c' : Fin a → ComplexChart n Y.M, (∀ i, IsChartLift π (c' i) c) ∧ ∀ᶠ z in 𝓝 (c x),
    (∀ i, z ∈ (c' i).target) ∧ Set.BijOn (fun i => (c' i).symm z) Set.univ (π ⁻¹' {c.symm z})

def coverLiftsHomeomorphisms : Prop := forAllCovers fun n a Z Γ Y π _ => ∀ (Z₀ : KahlerManifold n) Γ₀ (Y₀ : KahlerManifold n) (π₀ : Y₀.M → Z₀.M) Ω₀
    (Φ : Z₀.M ≃ₜ Z.M),
  IsCyclicCover a Z₀ Γ₀ Y₀ π₀ Ω₀ → twistedFunctionsCompatible a Γ₀ Γ Φ → ∃ Ψ : Y₀.M ≃ₜ Y.M, ∀ y, π (Ψ y) = Φ (π₀ y)
def liftedHomeomorphPreservesStructure : Prop := forAllCovers fun n a Z _ Y π _ => ∀ (Z₀ : KahlerManifold n) Γ₀ (Y₀ : KahlerManifold n) (π₀ : Y₀.M → Z₀.M) Ω₀
    (Φ : Z₀.M ≃ₜ Z.M) (Ψ : Y₀.M ≃ₜ Y.M),
  IsCyclicCover a Z₀ Γ₀ Y₀ π₀ Ω₀ → (∀ y, π (Ψ y) = Φ (π₀ y)) → (PullbackChartsHolomorphic Φ → PullbackChartsHolomorphic Ψ) ∧ (PreservesKahlerClass Φ → PreservesKahlerClass Ψ) ∧
    ∀ μ μ₀, (∀ x, ∃ c W, IsLocalRepresentative μ c W (Φ x) ∧ IsLocalRepresentative μ₀ (pullbackChart Φ c) W x) →
      ∀ y, ∃ c W, IsLocalRepresentative (μ ∘ π) c W (Ψ y) ∧ IsLocalRepresentative (μ₀ ∘ π₀) (pullbackChart Ψ c) W y

def twistedCompatibilityTransfers : Prop := ∀ (n a : ℕ) (Z₀ Z : KahlerManifold n) (Γ₀ : Z₀.M → ℂ) (Γ : Z.M → ℂ) (Φ : Z₀.M ≃ₜ Z.M), IsCoverDatum a Z₀ Γ₀ →
  IsCoverDatum a Z Γ → (PullbackChartsHolomorphic Φ → twistedFunctionsCompatible a Γ₀ Γ Φ) ∧
    ∀ Γ₀' Γ', IsCoverDatum a Z₀ Γ₀' → IsCoverDatum a Z Γ' → twistedFunctionsCompatible a Γ₀' Γ' Φ → twistedFunctionsCompatible a Γ₀ Γ Φ

def CoverFamilyLocallyConstant : Prop := ∀ n a : ℕ, forallBases fun B _ _ _ => ∀ (O : Set B) (Z : B → KahlerManifold n) (s : O)
  (Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M) (Γ : ∀ t, (Z t).M → ℂ), Φ s = Homeomorph.refl _ → (∀ t ∈ O, IsCoverDatum a (Z t) (Γ t)) →
  (∀ x, ∃ (D : Set (E n × B)) (c₀ : ComplexChart n (Z s).M) (c : ∀ t : O, ComplexChart n (Z t).M) (φ : E n × B → E n) (F : E n × B → ℂ),
    IsOpen D ∧ D ⊆ c₀.target ×ˢ O ∧ IsHolomorphicChart c₀ ∧ (∀ t, IsHolomorphicChart (c t)) ∧ ContDiffOn ℝ ∞ φ D ∧ ContinuousOn F D ∧
    x ∈ c₀.source ∧ (c₀ x, s.1) ∈ D ∧ ∀ (t : O) y, (y, t.1) ∈ D → Φ t (c₀.symm y) ∈ (c t).source ∧
      c t (Φ t (c₀.symm y)) = φ (y, t) ∧ valid4 a (Γ t) (c t) (φ (y, t)) = F (y, t)) →
    ∀ᶠ t in 𝓝 s.1, ∀ ht : t ∈ O, twistedFunctionsCompatible a (Γ s) (Γ t) (Φ ⟨t, ht⟩)

def familyLiftsToCovers : Prop := ∀ (n : ℕ) (Z₀ : KahlerManifold n), forallBases fun B _ _ _ => ∀ (O : Set B) (Z : B → KahlerManifold n) Φ μ,
  IsHolomorphicFamily2 O Z Z₀ Φ μ ∅ → (∀ (O' : Set B) (h : O' ⊆ O), IsOpen O' → IsHolomorphicFamily2 O' Z Z₀ (fun t => Φ ⟨t.1, h t.2⟩) μ ∅) ∧
    ∀ (a : ℕ) Γ₀ (Y₀ : KahlerManifold n) (π₀ : Y₀.M → Z₀.M) Ω₀
    (Γ : ∀ t, (Z t).M → ℂ) (Y : B → KahlerManifold n) (π : ∀ t, (Y t).M → (Z t).M) (Ω : ∀ t, (Y t).M → ℂ)
      (Ψ : ∀ t : O, Y₀.M ≃ₜ (Y t).M), IsCyclicCover a Z₀ Γ₀ Y₀ π₀ Ω₀ → (∀ t ∈ O, IsCyclicCover a (Z t) (Γ t) (Y t) (π t) (Ω t)) →
      (∀ (t : O) y, π t (Ψ t y) = Φ t (π₀ y)) → IsHolomorphicFamily2 O Y Y₀ Ψ (fun t v => μ t v ∘ π t) ∅

def trivialityDescendsFromCover : Prop := forAllCovers fun _ _ Z _ Y π _ => ∀ μ, HasLocalPotential Y (μ ∘ π) → HasLocalPotential Z μ

variable {N : ℕ} {J : Type}

def twistedFormMatchesMinors (a e : ℕ) (G : J → ComplexPolynomial N) (γ : Fin N → (Fin a → Fin (n + 1) → Fin N) → ComplexPolynomial N) {Z : KahlerManifold n} (ε : Z.M → SquareMatrix N)
    (Γ : Z.M → ℂ) : Prop := ∀ (c : ComplexChart n Z.M) p x, IsHolomorphicChart c → IsRegularProjectiveLiftAt G ε c p x →
  (∃ l S, eval (p (c x)) (γ l S) ≠ 0) ∧ ∀ l S, valid4 a Γ c (c x) * eval (p (c x)) (γ l S) = p (c x) l ^ e *
    ∏ t, (Matrix.of fun i j => (Fin.cons (p (c x)) (partialDeriv3 p (c x)) : Fin (n + 1) → E N) i (S t j)).det

def canonicalTwistedFormExists : Prop := ∀ (n N d a e : ℕ) (J : Type) (G : J → ComplexPolynomial N) (Z : KahlerManifold n) (ε : Z.M → SquareMatrix N) γ, 0 < a → IsProjectiveEmbedding d G Z ε →
  DeterminantChartData n a 0 e (Ideal.span (Set.range G)) γ → ∃ Γ : Z.M → ℂ, IsCoverDatum a Z Γ ∧ twistedFormMatchesMinors a e G γ ε Γ

def localFamilyTrivializationExists : Prop := forAllEmbeddedFamilies fun _ _ k _ _ _ _ _ U G Z ε => ∀ s ∈ U, ∃ (O : Set (E k)) (hs : s ∈ O), IsOpen O ∧ O ⊆ U ∧
  ∃ Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M, Φ ⟨s, hs⟩ = Homeomorph.refl _ ∧
    ∀ x, ∀ t ∈ O, ∃ D c₀ c φ P, FamilyTrivialization G O Z ε s Φ D c₀ c φ P ∧ x ∈ c₀.source ∧ (c₀ x, t) ∈ D
def familyDeformationFieldExists : Prop := forAllEmbeddedFamilies fun n _ k d _ _ _ _ U G Z ε => ∀ (s : E k) (O : Set (E k)) Φ, IsOpen O → s ∈ O → O ⊆ U →
  (∀ x, ∀ t ∈ O, ∃ D c₀ c φ P, FamilyTrivialization G O Z ε s Φ D c₀ c φ P ∧ x ∈ c₀.source ∧ (c₀ x, t) ∈ D) →
    ∃ μ', IsHolomorphicFamily2 O Z (Z s) Φ μ' ∅ ∧ ∀ t ∈ O, ∀ v μ, IsDeformationClass (n := n) d (G t) (isVector_sum_elim d G t v) (ε t) μ → IsGloballyDbarExact (μ' t v - μ)

def localDeformationCompatible : Prop := forAllEmbeddedFamilies fun n _ k d a b _ _ U G Z ε => b = 0 → ∀ Γ : ∀ t, (Z t).M → ℂ,
  (∀ t ∈ U, IsCoverDatum a (Z t) (Γ t)) → ∀ s ∈ U, ∃ O : Set (E k), s ∈ O ∧ O ⊆ U ∧ ∃ Φ μ', IsHolomorphicFamily2 O Z (Z s) Φ μ' ∅ ∧
    (∀ t ∈ O, ∀ v μ, IsDeformationClass (n := n) d (G t) (isVector_sum_elim d G t v) (ε t) μ → IsGloballyDbarExact (μ' t v - μ)) ∧
      ∀ t : O, twistedFunctionsCompatible a (Γ s) (Γ t) (Φ t)

def thetaRepresentableByModels (n d a : ℕ) (θ : MultiplicationOperatorModel N J) : Prop := ∃ (m : ℕ) (𝒢 : FormFiberModel n (Fin m → ℂ)) (Z Y : (J → ComplexPolynomial N) → KahlerManifold n)
  (ε : ∀ G, (Z G).M → SquareMatrix N) (Γ : ∀ G, (Z G).M → ℂ) (π : ∀ G, (Y G).M → (Z G).M) (Ω : ∀ G, (Y G).M → ℂ)
  (K : ∀ G, SectionHilbertModel 𝒢 (Y G)), ∀ G, (∃ (Z' : KahlerManifold n) (ε' : Z'.M → SquareMatrix N) (Γ' : Z'.M → ℂ), IsProjectiveEmbedding d G Z' ε' ∧ IsCoverDatum a Z' Γ') →
    IsProjectiveEmbedding d G (Z G) (ε G) ∧ IsCyclicCover a (Z G) (Γ G) (Y G) (π G) (Ω G) ∧ ∀ r, (K G).subspaceRank = r →
      ∃ (b : Fin r → Completion (K G).S) (ι : EuclideanSpace ℂ (Fin r × Fin r) →ₗᵢ[ℂ] EllTwo), (K G).P.IsAdaptedBasis2 b ∧
        ∀ ξ μ, IsDeformationClass d G ξ (ε G) μ → θ G ξ = ((√(r : ℝ) : ℝ) : ℂ)⁻¹ • ι (exists_bounded_bezout_coefficients (selfOpMatrix b ((K G).endoAction (μ ∘ π G))))

def forRepresentableTheta (q : ∀ (_n N _d _a : ℕ) (J : Type) [Fintype J] (coordSum : MultiplicationOperatorModel N J), Prop) : Prop :=
  ∀ (n N d a : ℕ) (J : Type) [Fintype J] (θ : MultiplicationOperatorModel N J), 0 < a → thetaRepresentableByModels n d a θ → q n N d a J θ

def representableThetaExists : Prop := ∀ (n N d a : ℕ) (J : Type), ∃ θ : MultiplicationOperatorModel N J, thetaRepresentableByModels n d a θ
def thetaInnerProductLocalForm : Prop := forRepresentableTheta fun n _ d a _ _ θ => ∀ (k : ℕ) (U : Set (E k)) G, ProjectiveVarieties2.HolomorphicSmoothFamily n d a 0 U G → ∀ s ∈ U,
  ∃ (r : ℕ) (O : Set (E k)) (θ' : E k → E k →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (𝓗 : _), s ∈ O ∧ FormMatrixRepresentation n r O θ' 𝓗 ∧
    ∀ t ∈ O, ∀ v w, ⟪directionalPairing d θ G t v, directionalPairing d θ G t w⟫_ℂ = (r : ℂ)⁻¹ * ⟪exists_bounded_bezout_coefficients (θ' t v), exists_bounded_bezout_coefficients (θ' t w)⟫_ℂ
def thetaBoundExists : Prop := forRepresentableTheta fun n _ d a _ _ θ => ∃ c, ProjectiveVarieties2.CurvedFormMetric n d a 0 c θ
def thetaSatisfiesTargetProperty : Prop := forRepresentableTheta fun n _ d a _ _ θ => KernelGivesVectorField n d a 0 θ

structure CoreAnalyticInputs : Prop extends CurvatureLaws where
  (twistOp : pullbackMetricFacts) (commutatorTerm2 : liftChartCompatibility) (modelExists2 : localGraphParamExists) (commutatorTerm : graphGivesCharts) (holomorphicCharts : varietyModelExists) (chartUnitDifference : PotentialUniqueness) (cellDecomposition : deformationClassProperties)
  (HolomorphicImplicitFunction : parametricImplicitFunction) (localMatchingHolds : localMatchingStability) (canonicalClassExists : EmbeddingRigidity) (ProjectiveTangentTransport : linearChangeTransportsDeformation) (ProjectiveCurvatureBounds : deformationNormBound) (analyticLiftExtension : DeformationLiftExistence) (operatorModel2 : holomorphicImpliesAnalytic)

structure CoverAndFamilyInputs : Prop extends CoreAnalyticInputs where
  (rootCoveringExists : CyclicCoversExist) (flatCharts : CyclicCoverIsCovering) (selectionChain : coverLiftsHomeomorphisms) (boundTransfer : liftedHomeomorphPreservesStructure) (selectionToBound : twistedCompatibilityTransfers) (selectionBoundImplies : familyLiftsToCovers) (selection3 : trivialityDescendsFromCover)
  (hOneLeY6 : canonicalTwistedFormExists) (combinedBound5 : localDeformationCompatible)

structure InputImplications : Prop where
  primeSelectionStep2 : ChartAnalysisLaws → powerFunctionLocalFacts
  rootCoveringExists : ChartAnalysisLaws → powerFunctionLocalFacts → CyclicCoversExist
  flatCharts : ChartAnalysisLaws → CyclicCoverIsCovering
  selectionChain : ChartAnalysisLaws → powerFunctionLocalFacts → CyclicCoverIsCovering → coverLiftsHomeomorphisms
  boundTransfer : ChartAnalysisLaws → CyclicCoverIsCovering → liftedHomeomorphPreservesStructure
  selectionToBound : ChartAnalysisLaws → powerFunctionLocalFacts → twistedCompatibilityTransfers
  selectionLocal : ChartAnalysisLaws → powerFunctionLocalFacts → CoverFamilyLocallyConstant
  selectionBoundImplies : ChartAnalysisLaws → CyclicCoverIsCovering → liftedHomeomorphPreservesStructure → familyLiftsToCovers
  selection3 : ChartAnalysisLaws → CyclicCoverIsCovering → trivialityDescendsFromCover
  hOneLeY6 : CoreAnalyticInputs → canonicalTwistedFormExists
  upperPart : CoreAnalyticInputs → localFamilyTrivializationExists
  preliminaryBound2 : CoreAnalyticInputs → familyDeformationFieldExists
  combinedBound5 : CoreAnalyticInputs → canonicalTwistedFormExists → localFamilyTrivializationExists → familyDeformationFieldExists → twistedCompatibilityTransfers → CoverFamilyLocallyConstant → familyLiftsToCovers → localDeformationCompatible
  initialImplication : CoverAndFamilyInputs → representableThetaExists
  baseImplication : CoverAndFamilyInputs → thetaInnerProductLocalForm
  chainedImplication : CoverAndFamilyInputs → thetaInnerProductLocalForm → thetaBoundExists
  derivedConsequence : CoverAndFamilyInputs → thetaSatisfiesTargetProperty

theorem ProjectiveDeformationReduction.to_core_analytic_inputs (R : ProjectiveDeformationReduction) (o : CurvatureLaws) : CoreAnalyticInputs :=
  have co := R.chartUnitDifference R.operatorModel2
  have hModel := R.cellDecomposition R.twistOp R.commutatorTerm2 R.modelExists2 R.commutatorTerm co
  have cl := R.canonicalClassExists R.twistOp R.commutatorTerm2
  ⟨o, R.twistOp, R.commutatorTerm2, R.modelExists2, R.commutatorTerm, R.holomorphicCharts R.operatorModel2 R.twistOp R.commutatorTerm2 R.modelExists2 R.commutatorTerm, co, hModel, R.HolomorphicImplicitFunction, R.localMatchingHolds, cl,
    R.ProjectiveTangentTransport R.twistOp R.commutatorTerm2 R.modelExists2 R.commutatorTerm co hModel (R.embeddingTransfer R.commutatorTerm2 cl), R.ProjectiveCurvatureBounds R.twistOp (R.tangentDeriv R.twistOp), R.analyticLiftExtension R.operatorModel2 R.twistOp R.commutatorTerm2 R.modelExists2 R.commutatorTerm, R.operatorModel2⟩

theorem InputImplications.smooth_hypersurfaces_result (R : InputImplications) (o : CoreAnalyticInputs) (a : ℕ) (ha : 0 < a) : ProjectiveVarieties2.ExistsInvariantFormMetric a 0 := by
  intro N n d J _
  have c : ChartAnalysisLaws := o.toCurvatureLaws.toExtendedLaws.toChartAnalysisLaws
  have hRProp := R.primeSelectionStep2 c
  have hRBound := R.flatCharts c
  have hRCombined := R.selectionBoundImplies c hRBound (R.boundTransfer c hRBound)
  have w : CoverAndFamilyInputs := ⟨o, R.rootCoveringExists c hRProp, hRBound, R.selectionChain c hRProp hRBound, R.boundTransfer c hRBound, R.selectionToBound c hRProp, hRCombined, R.selection3 c hRBound, R.hOneLeY6 o,
    R.combinedBound5 o (R.hOneLeY6 o) (R.upperPart o) (R.preliminaryBound2 o) (R.selectionToBound c hRProp) (R.selectionLocal c hRProp) hRCombined⟩
  obtain ⟨θ, hθ⟩ := R.initialImplication w n N d a J
  obtain ⟨κ, hκ⟩ := R.chainedImplication w (R.baseImplication w) n N d a J θ ha hθ
  exact ⟨κ, θ, hκ, R.derivedConsequence w n N d a J θ ha hθ⟩

end ProjectiveVarieties2.OperatorModel
