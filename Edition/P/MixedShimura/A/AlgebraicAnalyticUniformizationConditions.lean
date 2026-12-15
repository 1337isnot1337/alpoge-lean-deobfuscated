/- Reading edition
Defines algebraic analytic germs, local matrix parametrizations, and conditions linking
derivations, constant rank, connected lifts, and dimension bounds for evaluated Lie
algebras.
-/

import Mathlib
import P.MixedShimura.A.AnalyticUniformizationFramework
import P.MixedShimura.O.OptimalSubvarietyFinitenessStatements
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.AnalyticUniformization
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {d : Type}
def coefficientsOver (K : Subfield ℂ) (P : Polynomial (MvPolynomial d ℂ)) : Prop := ∀ n, Over K (P.coeff n)
def hasPolynomialRelation (K : Subfield ℂ) (a : d → ℂ) (y : ℂ) : Prop := ∃ P, P ≠ 0 ∧ coefficientsOver K P ∧ polyEvalAt P a y = 0
def isAlgebraicAnalyticAt [Fintype d] (K : Subfield ℂ) (a : d → ℂ) (ψ : (d → ℂ) → ℂ) : Prop :=
  AnalyticAt ℂ ψ a ∧ ∃ P, P ≠ 0 ∧ coefficientsOver K P ∧ ∀ᶠ w in 𝓝 a, polyEvalAt P w (ψ w) = 0
def TaggedMatrixRank {n : Type} [Fintype d] (ω : d → (d → ℂ) → Matrix n n ℂ) (a : d → ℂ) (s : Finset d) (μ : d → s → (d → ℂ) → ℂ) : Prop :=
  ∀ᶠ w in 𝓝 a, LinearIndependent ℂ (fun k : s => ω k.1 w) ∧ ∀ i, ω i w = ∑ k, μ i k w • ω k.1 w
structure LocalMatrixParametrization {G : ℕ} {m : Type} [Fintype m] [Fintype d] (U : Uniform2 G m) (baseForm : Point3 G → MatrixFamily G ℂ)
    (Q : DefiningMatrices d (m ⊕ hNLeMul3 G × hNLeMul3 G)) (D : Set (d → ℂ)) (a : d → ℂ) (s : (d → ℂ) → Point3 G) (hgZero2 : (d → ℂ) → MatrixFamily G ℂ)
    (A : MatrixFamily G ℂ) : Prop where
  dom : IsOpen D ∧ Convex ℝ D ∧ a ∈ D
  hAnalytic2 : AnalyticOnNhd ℂ s D ∧ matrixAnalyticOn ℂ hgZero2 D
  presentedSubmodule : ∀ w ∈ D, MatchedBasic U Q w (s w, fun x : hNLeMul3 G × hNLeMul3 G => hgZero2 w x.1 x.2) ∧ (hgZero2 w).det ≠ 0
  one : A * hgZero2 a = baseForm (s a)
end

def LinearFiberChangeCondition : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair G d e)) Γ
  (L : (e → ℂ) ≃L[ℂ] (e → ℂ)), IsEquivariantSheetCover h S Γ → IsEquivariantSheetCover h ((fun p : ParameterFiberPair G d e => (p.1, p.2.1, L p.2.2)) '' S) Γ
def LieEnvelopeDimensionCondition : Prop := ∀ (g r : ℕ) (m d : Type) [Fintype m] [Fintype d] [DecidableEq d] (U : Uniform2 (g + r) m) v1
  (C : LocalChartModel U v1) Q (D : Set (d → ℂ)) a s hgZero2 A, IsAdmissibleUniformization U → IsGaloisCompatible2 U C → LocalMatrixParametrization U C.baseForm Q D a s hgZero2 A →
    let c := fun w => A * hgZero2 w * (C.baseForm (s w))⁻¹
    let H := Submodule.span ℂ (Set.range fun i => logDeriv2 c i a)
    IsLocallyConstantAlongKernel c a → isLieSubalgebra H → (∀ w ∈ D, ∀ j, logDeriv2 c j w ∈ H) →
    ∃ (S : Set (ParameterFiberPair (g + r) d (hNLeMul3 (g + r) × hNLeMul3 (g + r)))) (Γ : Subgroup (SubFamily (g + r))) (𝔩 : Lie (g + r)) (𝔫 : Lie g),
      AdmissibleMixedFamily Q.h S Γ ∧ MinimalLieData ((fun p => sym p.2.1) '' S) Γ 𝔩 𝔫 ∧
      (∀ w ∈ D, (w, s w, fun x : hNLeMul3 (g + r) × hNLeMul3 (g + r) => (A * hgZero2 w) x.1 x.2) ∈ S) ∧
      ∀ E : Submodule ℂ (CoordinateFamily (g + r)), (∀ x ∈ H, ev (sym (s a)) x ∈ E) → MixedShimura2.hFinMod 𝔩 (sym (s a)) ≤ Module.finrank ℂ E
def LieEnvelopeReduction : Prop := hNeg → Siegel2.AnalyticUniformization.PointMorphisms → Siegel2.AnalyticUniformization.LevelFourPeriodicVectorsFixed → hMonoParams → Siegel2.AnalyticUniformization.HeightSizeComparisons → LinearFiberChangeCondition → TranscendenceStatement → MinimalLieDataExists → CommutationCriterion → ConstantParametersFromGrowth → CompatibleFromConstantParams → LogDerivativesAreUpper → uniformFromCore → LieEnvelopeDimensionCondition
def AtlasEnvelopeReduction : Prop := hNPos4 → NormalizedEvaluationBound → ImplicitDataFromFrame → SectionDataFromImplicit → SectionDataProperties → BlockDerivativeFormula → Siegel2.AnalyticUniformization.hBOne → truncationTailBound → normSliceDecomposition → WeaklySpecialLatticeStatement → GermExistenceStatement → FiniteChartCover2 → LieEnvelopeDimensionCondition → DiscTranscendenceStatement
def ConnectedPrimeLocusLift : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : Uniform2 G m) (P : Ideal (MvPolynomial m ℂ)), P.IsPrime →
  MvPolynomial.zeroLocus ℂ P ⊆ U.x '' U.Ω → ∃ (n : ℕ) (i : Fin n → m) (Q : DefiningMatrices (Fin n) (m ⊕ Empty))
    (S : Set (ParameterFiberPair G (Fin n) Empty)) (Γ : Subgroup (SubFamily G)), Γ ≤ U.Γ ∧ IsEquivariantSheetCover Q.h S Γ ∧ IsConnected S ∧
      (∀ p ∈ S, MatchedBasic U Q p.1 p.2 ∧ U.x p.2.1 ∈ MvPolynomial.zeroLocus ℂ P ∧ U.x p.2.1 ∘ i = p.1) ∧
      ∀ z ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval (z ∘ i) Q.h ≠ 0 → ∃ p ∈ S, U.x p.2.1 = z
def PrimeLocusLiftReduction : Prop := existsTranscendenceBasis → existsSeparableSystem → Siegel2.AnalyticUniformization.PointMorphisms → Siegel2.AnalyticUniformization.LevelFourPeriodicVectorsFixed → IdentityPrincipleOnCover → pairedRowProduct → IntegralScalingHeightBound → ZeroLocusRealization → ConnectedPrimeLocusLift
def ReductionViaPrimeLocusLift : Prop := unipotentGrowth → MumfordTateAlgebraStatement → isBoundedMeasurable2 → uniformThetaSelfBound → ActionCocycleIdentities → ThetaRatioClosureStatement → ThetaChartExistence → TranscendenceStatement → ConnectedPrimeLocusLift → MinimalLieDataExists → MinimalLieAlgebraLeast → ExceptionalLocusStatement

def ReductionViaAnalyticAlgebra : Prop := isBoundedMeasurable2 → hPos13 → AnalyticityAndNormalSums → ThetaRatioClosureStatement → CompatibilityData → ThetaChartExistence → AlgebraicDependenceStatement2 → LocalizedChartExtension → DefiningPrimeExistence → ClosedZeroLocusOfGrowthBound

def PolynomialBezoutPreparation : Prop := ∀ (d ι : Type) [Fintype ι] (K : Subfield ℂ) (P : ι → Polynomial (MvPolynomial d ℂ)),
  (∀ j, P j ≠ 0 ∧ coefficientsOver K (P j)) → ∃ Q : DefiningMatrices d ι, Over K Q.h ∧ ∀ j, coefficientsOver K (Q.P j) ∧ (∃ n, 0 < n ∧ P j ∣ Q.P j ^ n) ∧
    ∃ u v, coefficientsOver K u ∧ coefficientsOver K v ∧ u * Q.P j + v * Polynomial.derivative (Q.P j) = Polynomial.C Q.h
def AlgebraicAnalyticRingCondition : Prop := ∀ (d : Type) [Fintype d] [DecidableEq d] (K : Subfield ℂ) (a : d → ℂ), AlgebraicIndependent K a →
  ∃ 𝒩 : Subring ((d → ℂ) → ℂ), (∀ ψ, ψ ∈ 𝒩 ↔ isAlgebraicAnalyticAt K a ψ) ∧ (∀ t ∈ K, (fun _ => t) ∈ 𝒩) ∧ (∀ i, (fun w => w i) ∈ 𝒩) ∧
    ∀ ψ ∈ 𝒩, (∀ i, (fun w => fderiv ℂ ψ w (Pi.single i 1)) ∈ 𝒩) ∧ (ψ a ≠ 0 → (fun w => (ψ w)⁻¹) ∈ 𝒩) ∧
      (ψ a = 0 → ∀ᶠ w in 𝓝 a, ψ w = 0) ∧
      ∀ D : Derivation ℚ ℂ ℂ, (∀ t ∈ K, D t = 0) → D (ψ a) = fderiv ℂ ψ a fun i => D (a i)
def AnalyticRingFromPreparation : Prop := PolynomialBezoutPreparation → AlgebraicAnalyticRingCondition
def SplitTranscendenceBasisCondition : Prop := ∀ (ι₁ ι₂ κ : Type) [Fintype ι₁] [Fintype ι₂] [Fintype κ] (K : Subfield ℂ) (x₁ : ι₁ → ℂ) (x₂ : ι₂ → ℂ)
  (y : κ → ℂ), ∃ (n₁ n₂ : ℕ) (a : Fin n₁ ⊕ Fin n₂ → ℂ), AlgebraicIndependent K a ∧ n₁ ≤ transcendenceDegreeOver K x₁ + transcendenceDegreeOver K x₂ ∧
    (∀ t, IsAlgebraic ↥(K ⊔ Subfield.closure (Set.range x₁ ∪ Set.range x₂)) t → hasPolynomialRelation K (a ∘ .inl) t) ∧ ∀ k, hasPolynomialRelation K a (y k)
def AlgebraicityUnderLocalCoordinates : Prop := ∀ (κ : Type) [Fintype κ] (K : Subfield ℂ) (x : (κ → ℂ) → κ → ℂ) (φ : (κ → ℂ) → ℂ) (v : κ → ℂ)
  (P : Polynomial (MvPolynomial κ ℂ)), AnalyticAt ℂ x v → Function.Injective (fderiv ℂ x v) → ContinuousAt φ v → P ≠ 0 →
    coefficientsOver K P → (∀ᶠ y in 𝓝 v, polyEvalAt P (x y) (φ y) = 0) → IsAlgebraic ↥(K ⊔ Subfield.closure (Set.range (x v))) (φ v)
def LocalAlgebraicityReduction : Prop := InverseFunctionTheorem2 → AlgebraicityUnderLocalCoordinates
def LocalCoordinateInverseCondition : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : Uniform2 G m) (f : archimedeanSum G → m), SeparatedByPoints U → ∀ v ∈ U.Ω,
  Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v) → ∃ ψ : Point3 G → Point3 G, AnalyticAt ℂ ψ (U.x v ∘ f) ∧
    ψ (U.x v ∘ f) = v ∧ ∀ᶠ z in 𝓝 (U.x v), z ∈ U.x '' U.Ω → U.x (ψ (z ∘ f)) = z
def CoordinateInverseReduction : Prop := ActionCocycleIdentities → InverseFunctionTheorem2 → LocalCoordinateInverseCondition
def AlgebraicMatrixBasisCondition : Prop := ∀ (d n : Type) [Fintype d] [Fintype n] (K : Subfield ℂ) (a : d → ℂ) (ω : d → (d → ℂ) → Matrix n n ℂ),
  AlgebraicIndependent K a → (∀ i p q, isAlgebraicAnalyticAt K a fun w => ω i w p q) → ∃ s μ, TaggedMatrixRank ω a s μ ∧ ∀ i k, isAlgebraicAnalyticAt K a (μ i k)
def MatrixBasisFromAnalyticRing : Prop := AlgebraicAnalyticRingCondition → AlgebraicMatrixBasisCondition
def AnalyticFirstIntegralConstancy : Prop := ∀ (d ι : Type) [Fintype d] (K : Subfield ℂ) (a : d → ℂ) (ξ : ι → (d → ℂ) → d → ℂ),
  AlgebraicIndependent K a → (∀ l i, isAlgebraicAnalyticAt K a fun w => ξ l w i) →
    (∀ ψ, isAlgebraicAnalyticAt K a ψ → (∀ l, fderiv ℂ ψ a (ξ l a) = 0) → ψ a ∈ K) → ∀ ψ, AnalyticAt ℂ ψ a → (∃ D ∈ 𝓝 a, isAlgebraicFunction D ψ) →
      (∀ l, ∀ᶠ w in 𝓝 a, fderiv ℂ ψ w (ξ l w) = 0) → ∀ᶠ w in 𝓝 a, ψ w = ψ a
def LocalConstancyFromAnalyticRing : Prop := AlgebraicAnalyticRingCondition → AnalyticFirstIntegralConstancy
def DerivationKernelCondition : Prop := ∀ (d n ι : Type) [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n] (K : Subfield ℂ) (a : d → ℂ)
  (c : (d → ℂ) → Matrix n n ℂ) (D : ι → Derivation ℚ ℂ ℂ) s μ, AlgebraicIndependent K a → (∀ t, t ∈ K ↔ ∀ j, D j t = 0) →
    matrixAnalyticOn ℂ c {a} → (c a).det ≠ 0 → TaggedMatrixRank (logDeriv2 c) a s μ → (∀ i k, isAlgebraicAnalyticAt K a (μ i k)) →
    (∀ j, hNoPrimeFactor ℂ c a (fun i => D j (a i)) = 0) → IsLocallyConstantAlongKernel c a
def DerivationKernelReduction : Prop := hNeg → AlgebraicAnalyticRingCondition → AnalyticFirstIntegralConstancy → DerivationKernelCondition
def BlockVectorSpanPropagation : Prop := ∀ (d n : Type) [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
  (c : (d → ℂ) → Matrix n n ℂ) (D : Set (d → ℂ)) a s μ, IsOpen D → IsPreconnected D → a ∈ D → matrixAnalyticOn ℂ c D →
    (∀ w ∈ D, (c w).det ≠ 0) → (∀ i p q, ∃ D' ∈ 𝓝 a, isAlgebraicFunction D' fun w => logDeriv2 c i w p q) → TaggedMatrixRank (logDeriv2 c) a s μ →
    (∀ i k, AnalyticAt ℂ (μ i k) a) → IsLocallyConstantAlongKernel c a → isLieSubalgebra (Submodule.span ℂ (Set.range fun i => logDeriv2 c i a)) ∧
      ∀ w ∈ D, ∀ j, logDeriv2 c j w ∈ Submodule.span ℂ (Set.range fun i => logDeriv2 c i a)
def SpanPropagationReduction : Prop := hNeg → MatrixInvDetDerivative → hPos13 → normSeminormProps → BlockVectorSpanPropagation
def EvaluationRankAndConjugation : Prop := ∀ G : ℕ, (∀ (d1 d2 : Type) [Fintype d1] [Fintype d2] (z : ℕ) (τ : CoordinateFamily G) (ω : d1 ⊕ d2 → MatrixFamily G ℂ)
    (t : Fin z → d1 ⊕ d2 → ℂ), (∀ i, ev τ (ω (.inr i)) = 0) → (∀ j, ∑ i, t j i • ω i = 0) →
    LinearIndependent ℂ (fun j => t j ∘ Sum.inl) → ∃ E : Submodule ℂ (CoordinateFamily G), Module.finrank ℂ E + z ≤ Fintype.card d1 ∧
      ∀ b ∈ Submodule.span ℂ (Set.range ω), ev τ b ∈ E) ∧
  ∀ (σ τ : CoordinateFamily G) (A y x : MatrixFamily G ℂ), (A * y).det ≠ 0 → y.toBlocks₁₂ = σ * y.toBlocks₂₂ →
    (A * y).toBlocks₁₂ = τ * (A * y).toBlocks₂₂ → ev σ x = 0 → ev τ (A * x * A⁻¹) = 0
def LocalParametrizationCondition : Prop := ∀ (G : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] [DecidableEq d1] [DecidableEq d2]
  (U : Uniform2 G m) v1 (C : LocalChartModel U v1) (K : Subfield ℂ) (𝒢 : Set (MvPolynomial m ℂ)) (a : d1 ⊕ d2 → ℂ) (σ : Point3 G)
  (y : MatrixFamily G ℂ), ∀ v ∈ U.Ω, SeparatedByPoints U → IsGaloisCompatible2 U C → 𝒢.Finite → (∀ P ∈ 𝒢, Over K P) → IsDefiningPrime U (Ideal.span 𝒢) →
    AlgebraicIndependent K a → (∀ p, hasPolynomialRelation K (a ∘ .inl) (σ p)) → (∀ j, hasPolynomialRelation K (a ∘ .inl) (U.x v j)) →
    (∀ i j, hasPolynomialRelation K a (y i j)) → y.det ≠ 0 → y.toBlocks₁₂ = sym σ * y.toBlocks₂₂ →
    ∃ Q D s hgZero2, LocalMatrixParametrization U C.baseForm Q D a s hgZero2 (C.baseForm v * y⁻¹) ∧ s a = v ∧ hgZero2 a = y ∧ (∀ j, coefficientsOver K (Q.P j)) ∧
      (∀ j, isAlgebraicAnalyticAt K a fun w => U.x (s w) j) ∧ (∀ z, (∀ i, z (.inl i) = 0) → fderiv ℂ s a z = 0) ∧
      (∀ i p q, isAlgebraicAnalyticAt K a fun w => logDeriv2 (fun w => hgZero2 w * (C.baseForm (s w))⁻¹) i w p q) ∧
      (∀ i, ev (sym σ) (logDeriv2 (fun w => hgZero2 w * (C.baseForm (s w))⁻¹) (.inr i) a) = 0) ∧
      ∀ δ : Derivation ℚ ℂ ℂ, (∀ t ∈ K, δ t = 0) → y.map δ = y * ∑ k, δ (U.x v (C.f k)) • C.B k v →
        hNoPrimeFactor ℂ (fun w => hgZero2 w * (C.baseForm (s w))⁻¹) a (fun i => δ (a i)) = 0
def LocalParametrizationReduction : Prop := hNeg → MatrixInvDetDerivative → Siegel2.AnalyticUniformization.ArithmeticComputability → hSmulUnit → truncationTailBound → PolynomialBezoutPreparation → AlgebraicAnalyticRingCondition → LocalCoordinateInverseCondition → LocalParametrizationCondition
def AnalyticDimensionReduction : Prop := GramDeterminantBounds → LieDomainTransportByIsomorphism → JacobiGroupLiftStatement → MumfordTateAlgebraStatement → ConjugationTransportStatement → WeaklySpecialLatticeStatement → AnalyticCoveringStatement → DerivationFromBoundedRelations → unipotentGrowth → isBoundedMeasurable2 → hPos13 → GermExistenceStatement → GaloisEquivarianceOfCharpoly → MinimalLieAlgebraLeast → FiniteChartCover2 → LieEnvelopeDimensionCondition →
  AlgebraicAnalyticRingCondition → SplitTranscendenceBasisCondition → AlgebraicityUnderLocalCoordinates → AlgebraicMatrixBasisCondition → DerivationKernelCondition → BlockVectorSpanPropagation → EvaluationRankAndConjugation → LocalParametrizationCondition → AnalyticChartCoverStatement

end MixedShimura2.AnalyticUniformization
