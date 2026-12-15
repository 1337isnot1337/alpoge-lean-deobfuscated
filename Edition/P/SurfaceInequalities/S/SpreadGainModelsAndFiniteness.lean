/- Reading edition
Defines when a curve admits an integral model with nodal log charts and spread gain at
non-smooth points, and states height bounds, finiteness of such curves of genus g ≥ 2, and
existence of examples.
-/

import P.SurfaceInequalities.A.AmpleSingularMassVariants

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory

open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential IsDedekindDomain SmoothCurveData IsLocalRing

def HasSpreadGainModel {F : Type} [Field F] (C : SmoothCurveData F) (O : ValuationSubring F) (m : ℕ) : Prop := ∃ (ν : ℕ)
  (𝒳 : Scheme.{0}) (_ : IsIntegral 𝒳) (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳) (U : 𝒳 → 𝒳.Opens)
  (ω : Ω[𝒳.functionField⁄Base t]) (c : 𝒳 → 𝒳.functionField), IsBoundedNodalModel C O ν t i ∧ LocallyPrincipalDivisor c ∧
    ∀ y, y ∈ U y ∧ IsNodalChart2 t (U y) (c y • ω) ∧ ∀ z ∈ U y, IsUnitAt2 z (c y / c z) ∧
      (¬(t.stalkMap z).hom.FormallySmooth → DifferentialDivisibilityBound t (U y) (c y • ω) z m)

def HeightBoundFromDegrees : Prop := UniformConductorStatement2 fun g _ _ _ C _ e => AmpleSingularMassSumBound C ((2 * g + 1) / (g - 1) * (degree3 C 2 - degree3 C 1) + e)

def HeightBoundFromConductor : Prop := UniformConductorStatement2 fun g F _ _ C _ e => AmpleSingularMassSumBound C ((4 * g + 2) * Real.log |(discr F : ℝ)| +
  (2 * g + 1) / (g - 1) * ∑ᶠ (l) (_ : nodeSupport2 C l ≠ 0), localSpreadWeight C l * Real.log (Ideal.absNorm l.asIdeal) + e)

def FinitelyManyCurvesWithGain : Prop := ∀ (F : Type) [Field F] [NumberField F] (g m : ℕ), 2 ≤ g → 3 * (2 * g + 1) < m ^ 2 * (g - 1) →
  ∃ (n : ℕ) (T : Fin n → SmoothCurveData F), ∀ C : SmoothCurveData F, C.genus2 = g →
    (∀ l, nodeSupport2 C l ≠ 0 → HasSpreadGainModel C (l.valuation F).valuationSubring m) → ∃ i, C.IsIsomorphic (T i)

def SpreadGainExamplesExist : Prop := ∀ m : ℕ, 0 < m → ∃ (C : SmoothCurveData ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.genus2 ∧
  nodeSupport2 C l ≠ 0 ∧ HasSpreadGainModel C (l.valuation ℚ).valuationSubring m ∧ HasAmpleSingularMass C (l.valuation ℚ).valuationSubring m

end ArithmeticCore.BogomolovMiyaokaYauTheory
