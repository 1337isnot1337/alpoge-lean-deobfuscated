/- Reading edition
Defines the propositions and quantifier wrappers for each local drop stage, their step
implications, and combines these component statements to produce a growth function
placement.
-/

import P.SurfaceInequalities.E.ExtensionDataAndLocalConditions

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

def ForAllValidExtensions (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] (_ : Ω)
    (ρ r : ℕ), Ext Ω F ρ r → (Fin ρ → F) → (Fin r → F →ₗ[Ω] Ω) → Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] (t : Ω), FunctionFieldBase L t →
    2 ≤ genus2 Ω F → ∀ (ρ r : ℕ) (E : Ext Ω F ρ r) η ξ, E.Is L t η ξ → p L Ω F t ρ r E η ξ

def forAllFreeSplitConfigs (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F]
    (_ : Frame Ω F) (_ : Valuation Ω ℝ≥0) (S : NodalConfiguration L), GaussianRayAgreement Ω F S → Finset S.ComponentPlace → Prop) : Prop :=
  forAllImportedModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ P, FreeSplitConfiguration X b M P → p L Ω F X b S M P

def forAllAdaptedBases (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] (_ : Ω)
    (ρ r : ℕ) (_ : Ext Ω F ρ r) (_ : Fin r → F →ₗ[Ω] Ω) (_ : Valuation Ω ℝ≥0) (S : NodalConfiguration L), GaussianRayAgreement Ω F S →
      Finset S.ComponentPlace → (S.ComponentPlace → Fin ρ) → Prop) : Prop :=
  ForAllValidExtensions fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : NormalizedPlace L t) (S : NodalConfiguration L) (M : GaussianRayAgreement Ω F S) P w io,
    FreeSplitConfiguration E.X b.1 M P → AdaptedQuadraticBasis E.X b.1 M P η w io → p L Ω F t ρ r E ξ b.1 S M P io

def SectionFamilyProperties : Prop := forAllFreeSplitConfigs fun L Ω F _ _ _ _ _ _ X b S M P => (∀ i, 0 ≤ S.d i) ∧
  (∃ n₀, ∀ n ≥ n₀, ∃ G, CanonicalGeneratorDegreeBounds X M n G) ∧ (S.nodeSupport2 = ∅ → ∀ n ≥ 3, ∃ G, CanonicalGeneratorDegreeBounds X M n G)

def DirectionalRigidity : Prop := forAllFreeSplitConfigs fun L Ω F _ _ _ _ _ _ X b S M P => ∀ f : F,
  (∀ β, ∃ f', M.v β.1 (f' / M.gen X β) ≤ 1 ∧ M.v (S.other4 β).1 (f' / M.gen X β) ≤ 1 ∧
    ∀ y, M.Over y β → y.OrderAtLeast3 0 ((f - f') / M.gen X β)) → ∀ β : S.ComponentPlace, M.v β.1 (f / M.gen X β) ≤ 1

def DerivationDivisorBalance : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] (t : Ω),
  FunctionFieldBase L t → 2 ≤ genus2 Ω F → ∀ (X : Frame Ω F) l k, IsDerivationDivisor L t X l k → ∀ (b : NormalizedPlace L t) (S : NodalConfiguration L) (M : GaussianRayAgreement Ω F S)
    P, FreeSplitConfiguration X b.1 M P → ∀ β (V : ValuationSubring F), (∀ a ∈ M.CoordPolynomial β, a ∈ V) →
      l.sup V.valuation * V.valuation (M.gen X β) ^ 3 = max 1 (V.valuation (algebraMap Ω F t)) ^ k

def BranchPlaceResidueFormula : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ β ∈ S.nodeSupport2, ∀ c : Ω,
  M.par β * M.par (S.other4 β) = algebraMap Ω F c → ∃ y y' : Place5 Ω F, y ≠ y' ∧ M.Over y β ∧ M.Over y' β ∧
    (∀ y'', M.Over y'' β → y''.order3 (M.par β - M.par (S.other4 β)) = if y'' = y ∨ y'' = y' then 1 else 0) ∧
    (∀ a ∈ M.CoordPolynomial β, (∃ a' ∈ M.CoordPolynomial β, ∃ a'' ∈ M.CoordPolynomial β, a = M.par β * a' + M.par (S.other4 β) * a'') ↔
      b (y.val a + y'.val a) ≤ b c) ∧
    ∀ y'' ∈ ({y, y'} : Set _), ∀ a, y''.OrderAtLeast3 0 a →
      2 * c * X.residue4 y'' (a / (M.gen X β * M.par β * (M.par β - M.par (S.other4 β)))) = y''.val a

def AdaptedBasisExistence : Prop := forAllFreeSplitConfigs fun L Ω F _ _ _ _ _ _ X b S M P => ∀ (ρ : ℕ) (η : Fin ρ → F),
  Submodule.span Ω (Set.range η) = X.R 2 0 → LinearIndependent Ω η →
    ∃ (m : Matrix (Fin ρ) (Fin ρ) Ω) (w : _) (io : _), m.det ≠ 0 ∧ AdaptedQuadraticBasis X b M P (fun i => ∑ j, m i j • η j) w io

def BoundedEvaluationRepresentation : Prop := forAllImportedModels fun L Ω F _ _ _ _ _ _ X b S M => ∃ D : Finset (Place5 Ω F),
  (∀ y ∈ D, M.sp y ∉ S.nodeSupport2) ∧ Set.InjOn M.sp D ∧ ∀ ψ : X.R 2 0 →ₗ[Ω] Ω, (∀ q, b (ψ q) ≤ gaussSupNorm X 2 b q.1) →
    ∃ c : Place5 Ω F → Ω, (∀ y, b (c y) ≤ 1) ∧ ∀ q, ψ q = ∑ y ∈ D, c y * y.val (q.1 * M.gen X (M.sp y) ^ 2)

def FramesExistence : Prop := forAllAdaptedBases fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∃ f lam, CompatibleLocalApproximations E M P io f lam

def DerivationCompatibility : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ (d : Derivation ℤ Ω Ω) (a : Derivation ℤ F F), ExtendsDerivation d a →
  (∀ c, b (d c) ≤ b c) → (∃ f, ∀ β, M.v β.1 ((a (M.par β) / X.D (M.par β) - f) / M.gen X β) ≤ 1 ∧
    M.v (S.other4 β).1 ((a (M.par β) / X.D (M.par β) - f) / M.gen X β) ≤ 1) ∧ ∀ β,
    (∀ y, M.Over y β → y.OrderAtLeast3 0 ((a y.uniformizer5 / X.D y.uniformizer5 - a (M.par β) / X.D (M.par β)) / M.gen X β)) ∧
    ∀ o ∈ M.CoordPolynomial β, a o - a (M.par β) / X.D (M.par β) * X.D o ∈ M.CoordPolynomial β ∧ M.gen X β * X.D o ∈ M.CoordPolynomial β

def DirectionalBoundExistence : Prop := forAllAdaptedBases fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam, CompatibleLocalApproximations E M P io f lam →
  ∃ c : L, IntegralDerivationLift E b M (t - algebraMap L Ω c) lam

def Span : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ G, CompatibleLocalGenerators M G → (∀ i, S.d i + 2 < componentDegree M G i) →
  ∃ s : Finset F, (∀ a ∈ s, a ∈ integralSections M G) ∧ ∀ β, ∃ a ∈ s, a ≠ 0 ∧ G β / a ∈ M.CoordPolynomial β ∧ (β ∉ S.nodeSupport2 → ∃ a' ∈ s,
    X.D (a' / a) ≠ 0 ∧ M.gen X β * X.D (a' / a) ∈ M.CoordPolynomial β ∧ (M.gen X β * X.D (a' / a))⁻¹ ∈ M.CoordPolynomial β)

def SignedParameterGeneratorBounds : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ P ⊆ S.nodeSupport2, ∀ ω : F, ω = 1 ∨ ω = -1 → ∀ q : S.ComponentPlace → F,
  (∀ β, q β = if β ∈ P ∨ S.other4 β ∈ P then M.par β + ω * M.par (S.other4 β) else 1) →
    CompatibleLocalGenerators M q ∧ ∀ i, -(S.val i : ℤ) ≤ componentDegree M q i

def ChartSolutionExistence : Prop := forAllAdaptedBases fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam, CompatibleLocalApproximations E M P io f lam →
  ∀ n G, CanonicalGeneratorDegreeBounds E.X M n G → ∀ (σ : F) (a a' : S.ComponentPlace → F), (∀ β, a β ∈ M.CoordPolynomial β ∧ a' β ∈ M.CoordPolynomial β ∧
    σ = G β * (a β * (selectedParameter M P β / M.gen E.X β) + a' β * (selectedParameter M P (S.other4 β) / M.gen E.X (S.other4 β)))) →
      ∃ w, ∀ β, HasBranchExpansion E.X M P lam G β (w, σ) (a β) (a' β)

def ExpressionBoundExistence : Prop := forAllAdaptedBases fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam, CompatibleLocalApproximations E M P io f lam →
  ∀ n G, CanonicalGeneratorDegreeBounds E.X M n G → ∀ τ, ∃ d, LocalGeneratorSystem E.X M P τ lam G d

def forAllExpressionBounds (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] (_ : Ω)
    (ρ r : ℕ) (_ : Ext Ω F ρ r) (_ : Fin r → F →ₗ[Ω] Ω) (_ : Valuation Ω ℝ≥0) (S : NodalConfiguration L), GaussianRayAgreement Ω F S →
      Finset S.ComponentPlace → ℕ → Finset (GeneratorDatum Ω F ρ) → Prop) : Prop :=
  forAllAdaptedBases fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam n G (c : L) d, CompatibleLocalApproximations E M P io f lam → CanonicalGeneratorDegreeBounds E.X M n G →
    IntegralDerivationLift E b M (t - algebraMap L Ω c) lam → LocalGeneratorSystem E.X M P (t - algebraMap L Ω c) lam G d →
      p L Ω F t ρ r E ξ b S M P n d

def AdmissibleExtensionBuild : Prop := forAllExpressionBounds fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P n d => PreservesConstantsAndValuation E n d

def VanishingWeightsAtExposed : Prop := forAllExpressionBounds fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P n d => ∀ V, IsUnitBounded b V → LocalSpanValuationCondition t E b d V

def PencilSpanProperty : Prop := forAllExpressionBounds fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P n d => ∀ V, IsUnitBounded b V → logFormSpanCondition E d V

def UniformDropBound : Prop := forAllExpressionBounds fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P n d =>
  (∃ c : L, ∀ v ∈ coefficientLattice b d, b (E.κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1) ∧
    ∀ y, localDropBound E.X b M P ξ ≤ y → determinantDropBound E b d (∑ β ∈ P, M.branchLength β) y

def OrderSumBound : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ P ⊆ S.nodeSupport2, ∀ (n : ℤ) (k : ℕ) (q : F) (G : S.ComponentPlace → F),
  q ∈ X.R n 0 → q ≠ 0 → (∀ β, β ∈ P ∨ S.other4 β ∈ P → G β ≠ 0 ∧ G (S.other4 β) / G β ∈ M.CoordPolynomial β ∧
    (∀ y, M.Over y β → y.order3 (G β) = -(n * X.K y)) ∧
    (componentPlaceValuationSubring M β).valuation q = (componentPlaceValuationSubring M β).valuation (G β * M.par β ^ k)) →
      weightedDivisorSum X (fun y => ∑ β ∈ P with M.Over y β, M.branchLength β / 2) n q ≤ k * ∑ β ∈ P, M.branchLength β

def CountExistence : Prop := forAllExpressionBounds fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P n d =>
  ∃ μ 𝒱, Count2 t E n b d μ 𝒱 (∑ β ∈ P, M.branchLength β)

def BasisChangeInvariance : Prop := ForAllValidExtensions fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ m : Matrix (Fin ρ) (Fin ρ) Ω, m.det ≠ 0 →
  (E.changeBasis m).Is L t (fun i => ∑ j, m i j • η j) ξ

def GrowthFunctionChangeOfBasis : Prop := ForAllValidExtensions fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ m : Matrix (Fin ρ) (Fin ρ) Ω, m.det ≠ 0 →
  ∀ n (b : NormalizedPlace L t) d y, Good L t (E.changeBasis m) n b.1 d y → Good L t E n b.1 (d.image (GeneratorDatum.changeBasis m)) y

def GrowthFunctionExistenceOfLocalData : Prop := ForAllValidExtensions fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : NormalizedPlace L t) (S : NodalConfiguration L) (M : GaussianRayAgreement Ω F S) P n G
  y, FreeSplitConfiguration E.X b.1 M P → CanonicalGeneratorDegreeBounds E.X M n G → localDropBound E.X b.1 M P ξ ≤ y → ∃ d, Good L t E n b.1 d y

def SectionFamilyReduction : Prop := GaloisBasis → ProjectiveLineToolkit → SectionFamilyProperties
def MainImplication2 : Prop := GaloisBasis → ProjectiveLineToolkit → SectionFamilyProperties → DirectionalRigidity
def DerivationDivisorStep : Prop := GaloisBasis → ProjectiveLineToolkit → DerivationDivisorBalance
def BranchPlaceFormulaOfInputs : Prop := GaloisBasis → ProjectiveLineToolkit → BranchPlaceResidueFormula
def AdaptedBasisStep : Prop := GaloisBasis → ProjectiveLineToolkit → BranchPlaceResidueFormula → AdaptedBasisExistence
def BoundedEvaluationRepresentationOfInputs : Prop := GaloisBasis → ProjectiveLineToolkit → BoundedEvaluationRepresentation
def FramesStep : Prop := GaloisBasis → ProjectiveLineToolkit → BranchPlaceResidueFormula → BoundedEvaluationRepresentation → FramesExistence
def SetupStep : Prop := GaloisBasis → ProjectiveLineToolkit → DerivationCompatibility
def DirectionalBoundStep : Prop := GaloisBasis → ProjectiveLineToolkit → DirectionalRigidity → DerivationCompatibility → DirectionalBoundExistence
def SpanOfSetupAndInputs : Prop := GaloisBasis → ProjectiveLineToolkit → DerivationCompatibility → Span
def SignedParameterBoundsOfInputs : Prop := GaloisBasis → ProjectiveLineToolkit → SignedParameterGeneratorBounds
def ChartSolutionStep : Prop := GaloisBasis → ProjectiveLineToolkit → ChartSolutionExistence
def ExpressionBoundStep : Prop := GaloisBasis → ProjectiveLineToolkit → SectionFamilyProperties → Span → SignedParameterGeneratorBounds → ChartSolutionExistence → ExpressionBoundExistence
def AdmissibleExtensionStep : Prop := GaloisBasis → ProjectiveLineToolkit → DerivationDivisorBalance → AdmissibleExtensionBuild
def VanishingWeightsStep : Prop := GaloisBasis → ProjectiveLineToolkit → DerivationDivisorBalance → VanishingWeightsAtExposed
def PencilSpanStep : Prop := GaloisBasis → ProjectiveLineToolkit → PencilSpanProperty
def UniformDropStep : Prop := GaloisBasis → UniformDropBound
def AuxiliaryConclusionReduction : Prop := GaloisBasis → ProjectiveLineToolkit → OrderSumBound
def CountStep : Prop := GaloisBasis → ProjectiveLineToolkit → DerivationDivisorBalance → OrderSumBound → CountExistence
def BasisChangeStep : Prop := GaloisBasis → BasisChangeInvariance
def ShiftCompatibleStep : Prop := GaloisBasis → GrowthFunctionChangeOfBasis

theorem zero_of_forall (h1 : AdaptedBasisExistence) (h2 : FramesExistence) (h3 : DirectionalBoundExistence) (h4 : ExpressionBoundExistence) (h5 : AdmissibleExtensionBuild)
    (exposedVanishing : VanishingWeightsAtExposed) (h7 : PencilSpanProperty) (dropBound : UniformDropBound) (packageCount : CountExistence) (basisInvariance : BasisChangeInvariance) (shiftCorrespondence : GrowthFunctionChangeOfBasis) :
    GrowthFunctionExistenceOfLocalData := by
  intro L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P n G y hP hG hy
  obtain ⟨m, w, io, hm, hA⟩ := h1 L Ω F t hB hg E.X b S M hP.model P hP ρ η hE.span hE.ind
  have hEta := basisInvariance L Ω F t hB hg ρ r E η ξ hE m hm
  obtain ⟨f, lam, hF⟩ := h2 L Ω F t hB hg ρ r _ _ ξ hEta b S M P w io hP hA
  obtain ⟨c, hc⟩ := h3 L Ω F t hB hg ρ r _ _ ξ hEta b S M P w io hP hA f lam hF
  obtain ⟨d, hd⟩ := h4 L Ω F t hB hg ρ r _ _ ξ hEta b S M P w io hP hA f lam hF n G hG (t - algebraMap L Ω c)
  have k : ∀ {p}, forAllExpressionBounds p → p L Ω F t ρ r (E.changeBasis m) ξ b.1 S M P n d :=
    fun h => h L Ω F t hB hg ρ r _ _ ξ hEta b S M P w io hP hA f lam n G c d hF hG hc hd
  obtain ⟨μ, 𝒱, hμ⟩ := k packageCount
  exact ⟨_, shiftCorrespondence L Ω F t hB hg ρ r E η ξ hE m hm n b d y
    ⟨⟨k h5, k exposedVanishing, k h7, (k dropBound).1⟩, _, μ, 𝒱, (k dropBound).2 y hy, hμ⟩⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
