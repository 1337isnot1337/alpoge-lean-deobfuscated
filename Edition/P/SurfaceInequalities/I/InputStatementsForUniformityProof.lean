/- Reading edition
Declares the propositional inputs of the uniformity argument, including norm doubling,
graded splitting, section existence, place domination, forward steps, frame data, monomial
moment identities and effective degree bounds, plus their implications.
-/

import P.SurfaceInequalities.V.ValuationDivisorHeightFramework

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

def CoefficientNormProperties : Prop := ForAllTranscendentalElements fun L Ω _ _ _ t => ∀ (Y : Type) [AddCommGroup Y] [Module Ω Y] (S : Finset Y),
  HasGaloisOrthonormalBasis (fun b : NormalizedPlace L t => spanGauge b.1 (S : Set Y)) (.span Ω (S : Set Y)) ∧
  ∀ (b : NormalizedPlace L t), ∀ φ ∈ Submodule.span Ω (S : Set Y), ∀ r, spanGauge b.1 (S : Set Y) φ ≤ r ↔
    ∃ c : Y → Ω, (∀ s ∈ S, b.1 (c s) ≤ r) ∧ φ = ∑ s ∈ S, c s • s

def NormExtensionProperty : Prop := ForAllTranscendentalElements fun L Ω _ _ _ t => ∀ (Y : Type) [AddCommGroup Y] [Module Ω Y] (ν : NormalizedPlace L t → Y → ℝ≥0)
  (U : Submodule Ω Y) (f : Y →ₗ[Ω] Y) (S : Finset Y), HasGaloisOrthonormalBasis ν U → ∃ (ν' : NormalizedPlace L t → Y → ℝ≥0) (U' : Submodule Ω Y),
    HasGaloisOrthonormalBasis ν' U' ∧ (∀ φ ∈ U, f φ ∈ U' ∧ ∀ b, ν' b (f φ) ≤ ν b φ) ∧ IsUnitBounded ν' U' (S : Set Y) ∧
    ∀ b, ∀ ψ ∈ U', ν' b ψ ≤ 1 → ∃ φ ∈ U, ν b φ ≤ 1 ∧ ∃ c : Y → Ω, (∀ s ∈ S, b.1 (c s) ≤ 1) ∧ ψ = f φ + ∑ s ∈ S, c s • s

def SupNormDegreeFormula : Prop := ForAllTranscendentalElements fun L Ω _ _ _ t => ∀ (J : Type) [Fintype J] (l : J → NormalizedPlace L t → ℝ≥0), (∀ j, IsRealizedWeight (l j)) →
  HasGaloisOrthonormalBasis (weightedSupNorm2 l) (⊤ : Submodule Ω (J → Ω)) ∧ avgLogCovolume (weightedSupNorm2 l) (⊤ : Submodule Ω (J → Ω)) = -∑ j, mean2 fun b => size2 (l j b)

def ShiftDoublingSplit : Prop := ForAllTranscendentalElements fun L Ω _ _ _ t => ∀ (Y : Type) [AddCommGroup Y] [Module Ω Y] (ν : NormalizedPlace L t → Y → ℝ≥0)
  (U : Submodule Ω Y) (u : Y →ₗ[Ω] Y), HasGaloisOrthonormalBasis ν U → ∃ (nuStart ν₂ : NormalizedPlace L t → Y → ℝ≥0) (U₀ U₂ : Submodule Ω Y),
    HasGaloisOrthonormalBasis nuStart U₀ ∧ HasGaloisOrthonormalBasis ν₂ U₂ ∧ finrank Ω U₀ + finrank Ω U₂ = 2 * finrank Ω U ∧
    avgLogCovolume nuStart U₀ + avgLogCovolume ν₂ U₂ = 2 * avgLogCovolume ν U ∧
    (∀ b, ∀ φ ∈ U₀, nuStart b φ ≤ 1 → φ ∈ U ∧ ν b φ ≤ 1 ∧ u φ ∈ U ∧ ν b (u φ) ≤ 1) ∧
    ∀ b, ∀ φ ∈ U₂, ν₂ b φ ≤ 1 → ∃ ψ ∈ U, ∃ χ ∈ U, ν b ψ ≤ 1 ∧ ν b χ ≤ 1 ∧ φ = ψ + u χ

def GradedProjectionSplit : Prop := ForAllTranscendentalElements fun L Ω _ _ _ t => ∀ (Y Y' ι : Type) [AddCommGroup Y] [Module Ω Y] [AddCommGroup Y']
  [Module Ω Y'] [Fintype ι] [LinearOrder ι] (ν : NormalizedPlace L t → Y → ℝ≥0) (U : Submodule Ω Y) (p : ι → Y →ₗ[Ω] Y'),
  HasGaloisOrthonormalBasis ν U → (∀ φ ∈ U, (∀ i, p i φ = 0) → φ = 0) → ∃ (ν' : ι → NormalizedPlace L t → Y' → ℝ≥0) (U' : ι → Submodule Ω Y'),
    finrank Ω U = ∑ i, finrank Ω (U' i) ∧ avgLogCovolume ν U = ∑ i, avgLogCovolume (ν' i) (U' i) ∧ ∀ i, HasGaloisOrthonormalBasis (ν' i) (U' i) ∧
    (∀ φ ∈ U, (∀ j, i < j → p j φ = 0) → p i φ ∈ U' i ∧ ∀ b, ν' i b (p i φ) ≤ ν b φ) ∧
    ∀ b, ∀ a ∈ U' i, ∃ φ ∈ U, (∀ j, i < j → p j φ = 0) ∧ p i φ = a ∧ ν b φ = ν' i b a

def PositiveMeanSection : Prop := ForAllTranscendentalElements fun L Ω _ _ _ t => ∀ φ : NormalizedPlace L t → ℝ, IsAdmissiblePlaceFunction φ → 0 < mean2 φ →
  ∃ a : Ω, a ≠ 0 ∧ ∀ b, 0 ≤ size2 (b.1 a) + φ b

def PlaceDominatesSubring : Prop := ForAllTranscendentalElements fun L Ω _ _ _ t => ∀ V : ValuationSubring Ω, (∀ c : L, algebraMap L Ω c ∈ V) →
  ∃ b : NormalizedPlace L t, ∀ a, b.1 a ≤ 1 → a ∈ V

def FiniteHyperplaneAvoidance2 : Prop := ForAllTranscendentalElements fun L Ω _ _ _ t => ∀ (ι : Type) [Fintype ι],
  (∀ Q : Finset (ι → L), 0 ∉ Q → ∃ l : ι → L, ∀ z ∈ Q, l ⬝ᵥ z ≠ 0) ∧
  (∀ (Y : Type) [AddCommGroup Y] [Module Ω Y] (a : ι → Y), a ≠ 0 → ∃ z : ι → L, z ≠ 0 ∧ ∀ l : ι → L, l ⬝ᵥ z ≠ 0 →
    ∑ i, algebraMap L Ω (l i) • a i ≠ 0) ∧ ∀ (a : ι → Ω) (l₀ : ι → L), ∑ i, algebraMap L Ω (l₀ i) * a i ≠ 0 →
    AlmostEverywhereOnPlaces (fun b : NormalizedPlace L t => b.1 (∑ i, algebraMap L Ω (l₀ i) * a i) = Finset.univ.sup fun i => b.1 (a i)) ∧
    ∃ Q : Finset (ι → L), 0 ∉ Q ∧ ∀ l₁ : ι → L, (∀ z ∈ Q, l₁ ⬝ᵥ z ≠ 0) → ∀ p : NormalizedPlace L t → Prop, AlmostEverywhereOnPlaces p →
      {c : L | ∃ b, ¬p b ∧
        b.1 (∑ i, algebraMap L Ω (l₀ i + c * l₁ i) * a i) ≠ Finset.univ.sup fun i => b.1 (a i)}.Finite

def NonzeroLatticePoint : Prop := ForAllFieldTowers fun L Ω K _ _ _ _ _ t _ => ∀ (Y : Type) [AddCommGroup Y] [Module Ω Y]
  (Λ : ValuationSubring K → Set Y) (ν : NormalizedPlace L t → Y → ℝ≥0) (U : Submodule Ω Y), NormBallContained Λ ν U → 0 < avgLogCovolume ν U →
    ∃ φ : Y, φ ≠ 0 ∧ ∀ V, Over L Ω V → φ ∈ Λ V

def NonconstantRepresentation : Prop := ForAllFieldTowers fun L Ω K _ _ _ _ _ _ x => ∀ (F : Type) [Field F] [Algebra Ω F] [Algebra F K]
  [IsScalarTower Ω F K] (y : F), algebraMap F K y = x → ∀ T : Finset F, HasNonzero2 T → ∃ (l : List F) (R : Finset F),
    AllNonconstant Ω l ∧ HasNonzero2 R ∧ MutuallyComparable L Ω (listPoleDivisor K l) (finsetDivisor K T + finsetDivisor K R)

def UniformRepresentability : Prop := ForAllFieldTowers fun L Ω K _ _ _ _ _ _ _ => ∀ D : RationalDivisor K, IsPrincipalDifference L Ω K D

def Sub : Prop := ForAllFieldTowers fun _ _ K _ _ _ _ _ _ _ => ∀ (W : Type) [AddCommGroup W] [Module K W]
  [Module.Finite K W] (G : Finset W) (A : Submodule K W), ∃ (G' : Finset W) (S : Finset K), HasNonzero2 S ∧ ∀ V γ w,
    w ∈ boundedSpan V γ (G' : Set W) ↔ w ∈ A ∧ w ∈ boundedSpan V (γ * divisorValue (finsetDivisor K S) V) (G : Set W)

def ForwardStepUnique : Prop := ForAllFieldTowers fun L Ω K _ _ _ _ _ _ _ => ∀ (W : Type) [AddCommGroup W] [Module K W]
  [Module.Finite K W] (G : Finset W) (A : Submodule K W) (w : W),
  (Submodule.span K (G : Set W) = ⊤ → w ∉ A → ∃ M, IsLeadingDivisor L Ω G A w M) ∧
    ∀ M w' M', IsLeadingDivisor L Ω G A w M → IsLeadingDivisor L Ω G A w' M' → A ⊔ K ∙ w = A ⊔ K ∙ w' → LinearlyEquivalent L Ω M M'

def ForAllImportedChains (L Ω K : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] (p : ∀ (W σ : Type)
    [AddCommGroup W] [Module K W] [Fintype σ], MonomialOrd σ → Finset W → Basis σ K W → (σ → RationalDivisor K) → Prop) : Prop :=
  ∀ (W σ : Type) [AddCommGroup W] [Module K W] [Fintype σ] (o : MonomialOrd σ) (G : Finset W) (e : Basis σ K W)
    (M : σ → RationalDivisor K), IsLeadingDivisorBasis L Ω o G e M → p W σ o G e M

def ExistsAdaptedLatticeBasis : Prop := ForAllFieldTowers fun L Ω K _ _ _ _ _ _ _ => ForAllImportedChains L Ω K fun W σ _ _ _ o G e M => ∀ V,
  Over L Ω V → ∃ w : σ → W, (∀ i, w i ∈ boundedSpan V 1 (G : Set W) ∧ (∀ j, varPrecedes o i j → e.repr (w i) j = 0) ∧
    V.valuation (e.repr (w i) i) = divisorValue (M i) V) ∧ ∀ g ∈ boundedSpan V 1 (G : Set W), ∃ c : σ → K, (∀ i, c i ∈ V) ∧
      g = ∑ i, c i • w i

def CoefficientValuationBound : Prop := ForAllFieldTowers fun L Ω K _ _ _ _ _ _ _ => ForAllImportedChains L Ω K fun _ _ _ _ _ o G e M => ∀ V,
  Over L Ω V → ∀ m D φ, AdmissibleAction G e m D V φ → ∀ α, (∀ β, α ≺[o] β → φ.coeff β = 0) →
    V.valuation (φ.coeff α) ≤ divisorValue (mono M α + D) V

def LeadingDivisorSumInvariance : Prop := ForAllFieldTowers fun L Ω K _ _ _ _ _ _ _ => ForAllImportedChains L Ω K fun _ _ _ _ _ _ G e M => ∀ o' M',
  IsLeadingDivisorBasis L Ω o' G e M' → MutuallyComparable L Ω (∑ i, M i) (∑ i, M' i)

def MonomialMomentIdentity : Prop := ∀ (σ : Type) [Fintype σ] (m : ℕ) (I : Finset (σ →₀ ℕ)), (∀ α, α ∈ I ↔ ∑ i, α i = m) →
  ∀ (b : σ → σ → ℝ) (ρ : ℝ), ρ = Fintype.card σ → ρ * (ρ + 1) * ∑ α ∈ I, ∑ i, ∑ j, α i * α j * b i j =
    I.card * (m * (m + ρ) * ∑ i, b i i + m * (m - 1) * ∑ i, ∑ j, b i j)

def EffectiveDegreeBound : Prop := ForAllFieldTowers fun L Ω K _ _ _ _ _ _ _ => ∀ (W : Type) [AddCommGroup W] [Module K W]
  [Module.Finite K W] (G : Finset W), ∃ R : RationalDivisor K, ∀ (σ : Type) [Fintype σ] (e : Basis σ K W) m D φ, φ ≠ 0 →
    (∀ V, Over L Ω V → AdmissibleAction G e m D V φ) → Vojta L Ω (D + (m : ℚ) • R)

def BranchFactorization : Prop := ForAllFieldTowers fun L Ω K _ _ _ _ _ _ _ => ∀ (W : Type) [AddCommGroup W] [Module K W]
  (o : MonomialOrd (Fin 2)) (G : Finset W) (e : Basis (Fin 2) K W) M, IsLeadingDivisorBasis L Ω o G e M → ∀ m D φ, φ ≠ 0 →
    (∀ V, Over L Ω V → AdmissibleAction G e m D V φ) → ∃ (w : Fin m → W) (N : Fin m → RationalDivisor K),
      (∀ i, IsLeadingDivisor L Ω G ⊥ (w i) (N i)) ∧ Vojta L Ω (∑ i, N i + D)

def ExistLexOrders : Prop := ∀ ρ : ℕ, (∃ o : MonomialOrd (Fin ρ), ∀ i j, varPrecedes o i j ↔ i < j) ∧
  ∃ o : MonomialOrd (Fin ρ), ∀ i j, varPrecedes o i j ↔ j < i

def ExistenceOfCompatibleCover : Prop := ForAllFieldTowers fun _ Ω K _ _ _ _ _ _ x => ∀ S : Finset K, ∃ F : IntermediateField Ω K,
  IsCurveFunctionField Ω F ∧ x ∈ F ∧ ∀ s ∈ S, s ∈ F

def GaugeFromMassInput : Prop := Base → SupNormDegreeFormula → CoefficientNormProperties
def NormExtensionReduction : Prop := Base → CoefficientNormProperties → NormExtensionProperty
def AffineShiftFromBase : Prop := Base → SupNormDegreeFormula
def DoublingFromBase : Prop := Base → ShiftDoublingSplit
def GradedSplitFromBase : Prop := Base → GradedProjectionSplit
def SectionFromBase : Prop := Base → PositiveMeanSection
def PlaceFromBase : Prop := Base → PlaceDominatesSubring
def DiagonalFunctionalStep : Prop := Base → FiniteHyperplaneAvoidance2
def LatticePointFromInputs : Prop := Base → PositiveMeanSection → PlaceDominatesSubring → NonzeroLatticePoint
def HeightDecompositionStatement : Prop := NonconstantRepresentation
def SplitStatement : Prop := UniformRepresentability
def SubspaceCondition : Prop := Sub
def ForwardStepFromSub : Prop := Sub → ForwardStepUnique
def AdaptedBasisStatement2 : Prop := ExistsAdaptedLatticeBasis
def AdaptedBasisImpliesCoeffBound : Prop := ExistsAdaptedLatticeBasis → CoefficientValuationBound
def DeterminismFromFrames : Prop := ExistsAdaptedLatticeBasis → LeadingDivisorSumInvariance
def MonomialMomentStatement : Prop := MonomialMomentIdentity
def EffectiveDegreeStatement : Prop := EffectiveDegreeBound
def BoundedFactorOfInputs : Prop := ForwardStepUnique → ExistsAdaptedLatticeBasis → BranchFactorization
def LexOrdersStatement : Prop := ExistLexOrders
def AtlasFinitenessInput : Prop := Base → ExistenceOfCompatibleCover

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
