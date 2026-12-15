/- Reading edition
States the propositions behind the height theory of curves. These include a degree formula
for section lattices, spread gain versus node thickness, node count criteria, local
invariant identities, node-sum height bounds, and the final assembled conclusions.
-/

import P.SurfaceInequalities.A.ArithmeticHeightBoundStatements
import P.SurfaceInequalities.S.SpreadGainModelsAndFiniteness

noncomputable section
namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain SmoothCurveData IsLocalRing
open scoped NNReal

def DegreeFormula : Prop := ForAllCurveBaseChanges fun {F E} _ _ _ _ _ C C' _ f i => IsAdaptedModel C' f i → ∀ (m n : ℕ)
  (ξ : Fin n → integralDifferentialLattice C' f i m) (s : Fin n → C'.field) (t : C'.field) (a : ℝ≥0), 0 < m → IsFrame2 C' f i m ξ s t → 0 < a →
    degree3 C m = detDegree2 C' a ξ s t / finrank F E + finrank ℚ F * (n * m / 2 * Real.log a)

def SpreadGainIffThickness : Prop := ∀ (F : Type) [Field F] (O : ValuationSubring F) [IsDiscreteValuationRing O] (𝒳 : Scheme.{0})
  [IsIntegral 𝒳] (f : 𝒳 ⟶ Spec (.of O)) U θ (y : 𝒳) (m k : ℕ), θ ≠ 0 → IsNodalChart2 f U θ → y ∈ U →
    IsThick2 f (maximalIdeal O) y m → (DifferentialDivisibilityBound f U θ y k ↔ k ≤ m)

def NodeCountModelCriterion : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurveData F) (l : HeightOneSpectrum (𝓞 F))
  (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (LocalData l))) (i : C.X ⟶ 𝒳) (ν : ℕ),
    (∃ _ : IsIntegral 𝒳, IsBoundedNodalModel C _ ν f i) ↔ IsAdaptedModel C f i ∧ ENat.card (Node2 f (maximalIdeal _)) ≤ ν

def LocalInvariantIdentities : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurveData F) (l : HeightOneSpectrum (𝓞 F)),
  nodeSupport2 C l = minNodeCount C l ∧ (2 ≤ C.genus2 → localSpreadWeight C l = localNodeContribution C l) ∧
    (∀ m, HasSpreadGainModel C (l.valuation F).valuationSubring m ↔ HasModelWithThickNodes C l m) ∧
    ∀ n, HasAmpleSingularMass C (l.valuation F).valuationSubring n ↔ ∃ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (LocalData l)))
      (i : C.X ⟶ 𝒳), IsStable2 C f i ∧ n ≤ ∑ᶠ q : Node2 f (maximalIdeal _), q.1.2

def NodeSumHeightBound : Prop := ForAllCurveBaseChanges fun {F E} _ _ _ _ _ C C' _ f i => IsStable2 C' f i →
  ∀ h, AmpleSingularMassSumBound C h → nodeSum2 f / finrank F E ≤ h

def LocalTauHeightBounds (g d : ℕ) (ε A : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurveData F) (Δ : ℝ)
  (N : HeightOneSpectrum (𝓞 F) → ℝ), finrank ℚ F ≤ d → C.genus2 = g → Δ = Real.log |(discr F : ℝ)| →
  (∀ l, N l = Real.log (Ideal.absNorm l.asIdeal)) →
    degree3 C 2 - degree3 C 1 ≤ (2 * g - 2 + ε) * Δ + (1 + ε) * ∑ᶠ l, cappedLocalBound C l * N l + A ∧
    AmpleSingularMassSumBound C ((4 * g + 2 + ε) * (Δ + ∑ᶠ (l) (_ : nodeSupport2 C l ≠ 0), N l) + A) ∧
    degree3 C 2 - degree3 C 1 ≤ (2 * g - 2 + ε) * Δ + ∑ᶠ (l) (_ : nodeSupport2 C l ≠ 0), (localSpreadWeight C l + ε) * N l + A ∧
    AmpleSingularMassSumBound C ((4 * g + 2 + ε) * Δ + ∑ᶠ (l) (_ : nodeSupport2 C l ≠ 0), ((2 * g + 1) / (g - 1) * localSpreadWeight C l + ε) * N l + A)

def HeightBoundTransfer : Prop := ReductionIndexSupportAndVanishing → ∀ (g d : ℕ) (ε A : ℝ), 2 ≤ g → LocalTauHeightBounds g d ε A → BoundsWith2 g d ε A

def MainConclusions2 : Prop := ReductionIndexSupportAndVanishing → IsAdmissibleZeta → DegreeGapLocalWeightBound → AmpleSzpiroBound → HeightBoundFromConductor → FinitelyManyCurvesWithGain → SpreadGainExamplesExist →
  AdmissibleBounds ∧ FinitelyManyCurvesWithThickNodes ∧ PointedCurveExistence

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
