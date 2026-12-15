/- Reading edition
States zero-product, fibre-lifting, local-section and prime-ideal realization properties
for covering families and theta coordinates, and combines these inputs to derive the final
prime filtration statement.
-/

import Mathlib
import P.Siegel.T.ThetaUniformizationAssembly
set_option autoImplicit false
noncomputable section
namespace Siegel2.AnalyticUniformization
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def ZeroProductOnConnectedCover : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (ParameterFiberPair g d e)) (Γ : Subgroup (SubFamily g)), IsEquivariantSheetCover h S Γ → IsPreconnected S → ∀ F F' : ParameterFiberPair g d e → ℂ,
    (∀ p ∈ S, AnalyticAt ℂ F p ∧ AnalyticAt ℂ F' p ∧ F p * F' p = 0) → (∀ p ∈ S, F p = 0) ∨ ∀ p ∈ S, F' p = 0
def ZeroProductFromIdentityPrinciple : Prop := IdentityPrincipleOnCover → ZeroProductOnConnectedCover
def pairedRowProduct : Prop := ∀ (m d : Type) [Fintype m] [Fintype d] (Z : Set (m → ℂ)) (i : d → m) (Q : DefiningMatrices d m),
  isZariskiDenseOn Z (fun z => z ∘ i) → (∀ z ∈ Z, ∀ j, polyEvalAt (Q.P j) (z ∘ i) (z j) = 0) →
    ∀ w, MvPolynomial.eval w Q.h ≠ 0 →
      ∃ z ∈ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ Z), z ∘ i = w
def BinaryField : Prop := ∀ (m : Type) [Fintype m] (n : ℕ) (P : Ideal (MvPolynomial m ℂ)) (i : Fin n → m), P.IsPrime →
  isZariskiDenseOn (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) →
    (∀ j, isAlgebraicOver (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j) →
    (∀ f, f ∉ P → ∃ R : MvPolynomial (Fin n) ℂ, R ≠ 0 ∧ ∀ z ∈ MvPolynomial.zeroLocus ℂ P,
      MvPolynomial.eval z f = 0 → MvPolynomial.eval (z ∘ i) R = 0) ∧
    ∀ q : Fin (n + 1) → MvPolynomial m ℂ, ∃ R : MvPolynomial (Fin (n + 1)) ℂ, R ≠ 0 ∧ MvPolynomial.aeval q R ∈ P
def IntegralScalingHeightBound : Prop := ∀ (g : ℕ) (m d : Type) [Fintype m] [Fintype d] (U : Uniform2 g m) (Q : DefiningMatrices d (m ⊕ Empty))
  (Z : Set (m → ℂ)) (i : d → m), IsClosed Z → Z ⊆ U.x '' U.Ω →
    (∀ z ∈ Z, ∀ j, polyEvalAt (Q.P (.inl j)) (z ∘ i) (z j) = 0) →
    (∀ w, MvPolynomial.eval w Q.h ≠ 0 → ∃ z ∈ Z, z ∘ i = w) →
    ∃ (w0 : d → ℂ) (σ : (d → ℂ) → StepFiber g Empty), AnalyticAt ℂ σ w0 ∧
      ∀ᶠ w in 𝓝 w0, MatchedBasic U Q w (σ w) ∧ U.x (σ w).1 ∈ Z ∧ U.x (σ w).1 ∘ i = w
def LocalSectionFromInputs : Prop := PolynomialComplementConnected → FiniteLocalSectionCover → IntegralScalingHeightBound
def ZeroLocusRealization : Prop := ∀ (g : ℕ) (m : Type) [Fintype m] (U : Uniform2 g m) (n : ℕ) (P : Ideal (MvPolynomial m ℂ))
  (i : Fin n → m) (h : MvPolynomial (Fin n) ℂ) (S : Set (ParameterFiberPair g (Fin n) Empty)) (Γ : Subgroup (SubFamily g)), P.IsPrime →
    isZariskiDenseOn (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) →
    (∀ j, isAlgebraicOver (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j) → Γ ≤ U.Γ → IsEquivariantSheetCover h S Γ → S.Nonempty →
    (∀ p ∈ S, p.2.1 ∈ U.Ω ∧ U.x p.2.1 ∈ MvPolynomial.zeroLocus ℂ P ∧ U.x p.2.1 ∘ i = p.1) →
    ∀ z ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval (z ∘ i) h ≠ 0 → ∃ p ∈ S, U.x p.2.1 = z
def FiberSurjectivityFromInputs : Prop := AlgebraicLocusFromLocalCharts → BinaryField → ZeroLocusRealization
def UniformizationStatement2 : Prop := ∀ (g : ℕ) (m : Type) [Fintype m] (U : Uniform2 g m) (P : Ideal (MvPolynomial m ℂ)), P.IsPrime →
  MvPolynomial.zeroLocus ℂ P ⊆ U.x '' U.Ω → ∃ (n : ℕ) (i : Fin n → m) (h : MvPolynomial (Fin n) ℂ)
    (S : Set (ParameterFiberPair g (Fin n) Empty)) (Γ : Subgroup (SubFamily g)), Γ ≤ U.Γ ∧ IsEquivariantSheetCover h S Γ ∧ IsConnected S ∧
      (∀ p ∈ S, p.2.1 ∈ U.Ω ∧ U.x p.2.1 ∈ MvPolynomial.zeroLocus ℂ P ∧ U.x p.2.1 ∘ i = p.1) ∧
      ∀ z ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval (z ∘ i) h ≠ 0 → ∃ p ∈ S, U.x p.2.1 = z
def UniformizationReduction2 : Prop := existsTranscendenceBasis → existsSeparableSystem → PointMorphisms → LevelFourPeriodicVectorsFixed → IdentityPrincipleOnCover → pairedRowProduct → IntegralScalingHeightBound → ZeroLocusRealization → UniformizationStatement2
def ThetaPolynomialCorrespondence : Prop := ∀ (g M : ℕ) (c₀ : LayeredIndex g M) (T : Finset (LayeredIndex g M)), T.card = 4 ^ g →
  (∀ f : MvPolynomial (Option (LayeredIndex g M)) ℂ, ∃ F ∈ thetaForms M, ∀ v ∈ heightSubmodule g,
    (F (sym v) ≠ 0 ↔ v ∈ SampleDomain M c₀ T ∧ MvPolynomial.eval (thetaCoordinates3 M c₀ T v) f ≠ 0)) ∧
  ∀ F ∈ thetaForms M, ∃ f : MvPolynomial (Option (LayeredIndex g M)) ℂ, ∀ v ∈ SampleDomain M c₀ T,
    (F (sym v) = 0 ↔ MvPolynomial.eval (thetaCoordinates3 M c₀ T v) f = 0)
def ExistsPrimeIdealModel : Prop := ∀ g M 𝒯, GradingRep g M 𝒯 → ∀ c₀, ∀ T ∈ 𝒯, ∀ W : Set (CoordinateFamily g), Subvariety2 (thetaForms M) W →
  (∃ v ∈ SampleDomain M c₀ T, sym v ∈ W) → ∃ P : Ideal (MvPolynomial (Option (LayeredIndex g M)) ℂ), P.IsPrime ∧
    MvPolynomial.zeroLocus ℂ P ⊆ thetaCoordinates3 M c₀ T '' SampleDomain M c₀ T ∧
    ∀ v ∈ SampleDomain M c₀ T, (thetaCoordinates3 M c₀ T v ∈ MvPolynomial.zeroLocus ℂ P ↔ sym v ∈ W)
def PrimeIdealRealizationFromInputs : Prop := hLambdaBounds → ThetaPolynomialCorrespondence → ExistsPrimeIdealModel
def FinalBranchFromInputs : Prop := FrobeniusGradingExists → hLambdaBounds → ActionCocycleIdentities → ThetaModerateGrowth → ExistsLocalChart → ThetaPolynomialCorrespondence → ExistsPrimeIdealModel → UniformizationStatement2 → ZeroProductOnConnectedCover → CanonicalHeightBoundForInducedHom → MinimalLieSubalgebraCriterion → Siegel2.PrimeFiltrationFamily

theorem prime_filtration_family_of_inputs (grading_rep : FrobeniusGradingExists) (fill : AlgebraicLocusFromLocalCharts) (hSum8 : hLambdaBounds) (action_identities_hold : ActionCocycleIdentities) (hCommonInput : ThetaModerateGrowth) (rho_inv_mul_rho : ExistsLocalChart) (mon : CanonicalHeightBoundForInducedHom) (hConv2 : MinimalLieSubalgebraCriterion)
    (hUniformization2 : existsTranscendenceBasis) (hAnalyticInput3 : existsSeparableSystem) (c1 : PointMorphisms) (hEntropyAux : FiniteLocalSectionCover) (hUniformization : PolynomialComplementConnected) (hAnalyticInput2 : LevelFourPeriodicVectorsFixed) (hModelInput : IdentityPrincipleOnCover) (hModelAux3 : ZeroProductFromIdentityPrinciple) (f1 : pairedRowProduct)
    (f2 : BinaryField) (hCombined3 : LocalSectionFromInputs) (hConstraint : FiberSurjectivityFromInputs) (hConnectedCover : UniformizationReduction2) (hSpec12 : ThetaPolynomialCorrespondence) (hWeight4 : PrimeIdealRealizationFromInputs) (hInput30 : FinalBranchFromInputs) : Siegel2.PrimeFiltrationFamily :=
  hInput30 grading_rep hSum8 action_identities_hold hCommonInput rho_inv_mul_rho hSpec12 (hWeight4 hSum8 hSpec12) (hConnectedCover hUniformization2 hAnalyticInput3 c1 hAnalyticInput2 hModelInput f1 (hCombined3 hUniformization hEntropyAux) (hConstraint fill f2)) (hModelAux3 hModelInput) mon hConv2
end Siegel2.AnalyticUniformization
