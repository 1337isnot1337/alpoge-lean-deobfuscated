/- Reading edition
Formulates reductions linking Witt duality, translated filtrations, plane models and frame
invariance to comparison estimates for scaled lattice expressions.
-/

import P.NumberFields.S.ScaledWittComparisonStatementsPart3
import P.Arithmetic.S.ScaleEvaluationCompatibilitySpec

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2.ScaledWittComparison
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels AuxiliaryTheory.CoordinateModels AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure ResidueClosureModel)

def scaledComparisonOfFrameComparison : Prop := frameComparisonOfOrthogonalData → scaledWittComparisonBound E.UniformDimensionBounds.importedComparisonConstantDiagonal

def frameComparisonOfStandard : Prop := stageFrameInvariance → standardComparisonOfOrthogonalData → frameComparisonOfOrthogonalData

def StandardFrameEvaluation : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : ResidueClosureModel p) (n : ℕ) (ζ : PrimePowerCombination W n) (ξ : WittFrameCombination W n) (κ : ℝ) (l : ℝ≥0) (E : G.IsPlaneNorm dep → SampleDomain → ZMod (p ^ n)),
  AuxiliaryEstimates ζ ξ κ l → Uniform2 (fun ω α => E α ω) → ∀ (σ : ℝ) (s : InfiniteDepthScaling),
    (G.InfiniteDepthScaling.M dep s (V := ι → ResidueClosureWittVectors p)).eval (stageSubmodule2 ξ E (standardFrame dep p) σ) =
      (G.InfiniteDepthScaling.M dep s (V := ι → ZMod (p ^ n))).eval (G.stageSubspace ζ E σ) ∧
    (G.InfiniteDepthScaling.CoordPolynomial dep s (V := ι → ResidueClosureWittVectors p)).eval (stageSubmodule2 ξ E (standardFrame dep p) σ) =
      (G.InfiniteDepthScaling.CoordPolynomial dep s (V := ι → ZMod (p ^ n))).eval (G.stageSubspace ζ E σ) ∧
    scaledRelativeMass ξ E (standardFrame dep p) σ s = G.stageRelativeDimension s ζ E σ ∧
    ∀ (ω : ι → ℝ≥0) (γ : ℝ), (G.InfiniteDepthScaling.S dep s (V := ι → ResidueClosureWittVectors p) (.c ω γ)).eval (stageSubmodule2 ξ E (standardFrame dep p) σ) =
      (G.InfiniteDepthScaling.S dep s (V := ι → ZMod (p ^ n)) (.c ω γ)).eval (G.stageSubspace ζ E σ)

def translatedConstraintEvaluation : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : ResidueClosureModel p) (n : ℕ) (ζ : PrimePowerCombination W n) (ξ : WittFrameCombination W n) (κ : ℝ) (l : ℝ≥0) (E : G.IsPlaneNorm dep → SampleDomain → ZMod (p ^ n))
  (d : GaussianFiltrationData ζ κ (coordLevel dep) E) (P : StripData) (s : InfiniteDepthScaling) (σ : ℝ), AuxiliaryEstimates ζ ξ κ l → Nonempty (G.SignedDigitExpansion dep) →
  P.A = s.A * σ → P.N = s.N * σ → P.Δ = s.ε * P.N → ∀ (z : ι → ResidueClosureWittVectors p) (T : Finset ι) (θ : ℝ),
    (G.InfiniteDepthScaling.S dep s (.t z T θ)).eval (stageSubmodule2 ξ E (standardFrame dep p) σ) =
      d.toGeometricPoint.M P ⊓ translatedStage ξ E z T ((coordinatesOverSlots dep T).card * P.A - θ * P.N) ⊔ d.toGeometricPoint.exceptionalCell P

def translatedDualityLiftExistence : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime]
  (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : GeometricPoint2 p Ω (coordLevel dep) κ) (P : StripData) (D : ℕ) (m : GeometricRepresentationLift X P D), wittDualityLiftingStatement →
  P.withinBounds (coordLevel dep) κ → P.R + P.Δ + 3 ≤ p →
  ∃ (h : WittLiftWithBasis p (dep := dep) m.a.T D P.N) (χ : (ι → ResidueClosureWittVectors p) → CoordPolynomial (PrimeFieldClosure p) dep),
    (∀ y, IsTranslatedDualityElement h.π (χ y) y) ∧ ∀ x y, IsCompatibleOver D x y → HasGradedWittApproximation D m.a.T h.ϱ (χ y) x

def curveImageInTranslatedStage : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : ResidueClosureModel p) (n : ℕ) (ζ : PrimePowerCombination W n) (ξ : WittFrameCombination W n) (κ : ℝ) (l : ℝ≥0) (E : G.IsPlaneNorm dep → SampleDomain → ZMod (p ^ n))
  (P : StripData) (s : Finset (ι → ResidueClosureWittVectors p)), asymptoticWittTransportStatement → gaussianWittActionApproximation → p ≠ 2 → (∀ i, dep i ≤ n) →
  AuxiliaryEstimates ζ ξ κ l → Uniform2 (fun ω α => E α ω) → P.withinBounds (coordLevel dep) κ →
  ∃ (d : GaussianFiltrationData ζ κ (coordLevel dep) E) (D : ℕ) (m : GeometricRepresentationLift d.toGeometricPoint P D), ∀ y ∈ s, ∀ x, IsCompatibleOver D x y → ∀ T : Finset ι,
    (coordinatesOverSlots dep T).Nonempty → ∀ d' (a : ℝ), a ≤ ∑ β ∈ coordinatesOverSlots dep T, (P.A + P.Δ - 3 - AuxiliaryEstimate.rescaledCoord p (coordLevel dep) D d' β) →
      (m.a.G.sub2 {d'}).mapEnd (evaluate2 m.a.T x) ≤
        m.lift (translatedStage ξ E (fun i => (WittVector.frobenius)^[dep i - 1] (y i)) T a)

def translatedStageDimensionEquality : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : ResidueClosureModel p) (n : ℕ) (ζ : PrimePowerCombination W n) (ξ : WittFrameCombination W n) (κ : ℝ) (l : ℝ≥0) (E : G.IsPlaneNorm dep → SampleDomain → ZMod (p ^ n))
  (d : GaussianFiltrationData ζ κ (coordLevel dep) E) (P : StripData), stageFrameInvariance → AuxiliaryEstimates ζ ξ κ l → P.withinBounds (coordLevel dep) κ →
  ∀ (z : ι → ResidueClosureWittVectors p) (T : Finset ι) (a : ℝ), (coordinatesOverSlots dep T).Nonempty →
    FiniteRankModel.relativeDimension (d.toGeometricPoint.M P ⊓ translatedStage ξ E z T a ⊔ d.toGeometricPoint.exceptionalCell P) =
      FiniteRankModel.relativeDimension (d.toGeometricPoint.M P ⊓ d.toGeometricPoint.Y 0 (finsetIndicator (coordinatesOverSlots dep T)) 0 a ⊔ d.toGeometricPoint.exceptionalCell P)

def LiesOverExistence : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] (D : ℕ)
  (y : ι → ResidueClosureWittVectors p), ∃ x : CoordIndex dep → ResidueClosureWittVectors p, IsCompatibleOver D x y

def finiteTranslatedFiltrationExistence : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : ResidueClosureModel p) (n : ℕ) (ζ : PrimePowerCombination W n) (ξ : WittFrameCombination W n) (κ : ℝ) (l : ℝ≥0) (E : G.IsPlaneNorm dep → SampleDomain → ZMod (p ^ n))
  (P : StripData) (ok : P.withinBounds (coordLevel dep) κ) (hCut3 : P.R + P.Δ + 3 ≤ p) (s : Finset (ι → ResidueClosureWittVectors p)), p ≠ 2 →
  (∀ i, dep i ≤ n) → AuxiliaryEstimates ζ ξ κ l → Uniform2 (fun ω α => E α ω) →
  ∃ (d : GaussianFiltrationData ζ κ (coordLevel dep) E) (D : ℕ) (m : GeometricRepresentationLift d.toGeometricPoint P D) (h : WittLiftWithBasis p (dep := dep) m.a.T D P.N), ∀ y ∈ s,
    ∀ T : Finset ι, (coordinatesOverSlots dep T).Nonempty →
      TranslatedFiltrationData (G.comparisonData d ok hCut3 h) y T (translatedStage ξ E (fun i => (WittVector.frobenius)^[dep i - 1] (y i)) T)

def translatedFiltrationReduction : Prop := wittDualityLiftingStatement → asymptoticWittTransportStatement → stageFrameInvariance → gaussianWittActionApproximation → translatedDualityLiftExistence →
  curveImageInTranslatedStage → translatedStageDimensionEquality → LiesOverExistence → finiteTranslatedFiltrationExistence

def constraintPlaneModelReduction : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : ResidueClosureModel p) (n : ℕ) (ζ : PrimePowerCombination W n) (ξ : WittFrameCombination W n) (κ : ℝ) (l : ℝ≥0) (E : G.IsPlaneNorm dep → SampleDomain → ZMod (p ^ n))
  (d : GaussianFiltrationData ζ κ (coordLevel dep) E) (P : StripData) (ok : P.withinBounds (coordLevel dep) κ) (hCut3 : P.R + P.Δ + 3 ≤ p) (D : ℕ) (m : GeometricRepresentationLift d.toGeometricPoint P D)
  (h : WittLiftWithBasis p (dep := dep) m.a.T D P.N) (s : InfiniteDepthScaling) (σ : ℝ) (k : ℕ) {V : Type} (y : V → ι → ResidueClosureWittVectors p) (a : Constraint ι V),
  StandardFrameEvaluation → translatedConstraintEvaluation → AuxiliaryEstimates ζ ξ κ l → (∀ i, 0 < dep i ∧ dep i ≤ n) →
  P.A = s.A * σ → P.N = s.N * σ → P.Δ = s.ε * P.N → a.withinBounds k →
  (∀ v T θ, a = .t v T θ → (coordinatesOverSlots dep T).Nonempty → TranslatedFiltrationData (G.comparisonData d ok hCut3 h) (y v) T
      (translatedStage ξ E (fun i => (WittVector.frobenius)^[dep i - 1] (y v i)) T)) →
  IsTranslatedOrOriginalPair (G.comparisonData d ok hCut3 h)
    ((G.InfiniteDepthScaling.S dep s (G.mapConstraint (fun v i => (WittVector.frobenius)^[dep i - 1] (y v i)) a)).eval
      (stageSubmodule2 ξ E (standardFrame dep p) σ)) (constraintAnnihilator p dep P.N y a)

def standardFrameComparisonReduction : Prop := finiteTranslatedFiltrationExistence → StandardFrameEvaluation → translatedConstraintEvaluation → constraintPlaneModelReduction → latticeExpressionComparisonBound → standardComparisonOfOrthogonalData

end ArithmeticCore.NumberFields.CMFieldProperties2.ScaledWittComparison
