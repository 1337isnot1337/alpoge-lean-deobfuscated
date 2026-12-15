/- Reading edition
Defines models whose nonsmooth fiber points carry reciprocal multiplicity mass at most s,
and states volume and degree-gap bounds for curves whose local weights are controlled by
the spread penalty.
-/

import P.SurfaceInequalities.B.BaseChangeDegreeAndLocalErrorBounds

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory

open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential IsDedekindDomain SmoothCurveData

variable {F : Type} [Field F] (C : SmoothCurveData F)

def DifferentialDivisibilityBound {O : ValuationSubring F} {𝒳 : Scheme.{0}} [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) (U : 𝒳.Opens)
    (θ : Ω[𝒳.functionField⁄Base t]) (y : 𝒳) (m : ℕ) : Prop := m = 1 ∨ ∀ a : O,
  constants2 t a ∈ Submodule.span (localRing2 y) {c | ∃ f ∈ regularFunctions U, D (Base t) _ f = c • θ} →
    a ∈ IsLocalRing.maximalIdeal O ^ m

def HasModelWithSingularMass (O : ValuationSubring F) (s : ℝ) : Prop := ∃ (ν : ℕ) (𝒳 : Scheme.{0}) (_ : IsIntegral 𝒳)
  (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳) (m : 𝒳 → ℕ), IsBoundedNodalModel C O ν t i ∧ (∀ y, 0 < m y) ∧
    (∀ y, ∃ U θ, y ∈ U ∧ IsNodalChart2 t U θ ∧ ∀ z ∈ U, DifferentialDivisibilityBound t U θ z (m z)) ∧
    ∀ (k : Type) [Field k] (o : Spec (.of k) ⟶ Spec (.of O)) (T : Finset (Spec (.of k) ⟶ 𝒳)),
      (∀ p ∈ T, p ≫ t = o ∧ ¬(t.stalkMap (p (IsLocalRing.closedPoint k))).hom.FormallySmooth) →
        ∑ p ∈ T, (1 / m (p (IsLocalRing.closedPoint k)) : ℝ) ≤ s

def rescalingBound (g : ℕ) (s : ℝ) : ℝ := if 6 * s ≤ 2 * g - 2 then 3 * s else 2 * g - 2 - (2 * g - 2) ^ 2 / (12 * s)

def BaseChangeVolumeBound : Prop := ∀ (g d : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ A : ℝ, ∀ (F E : Type)
  [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (C : SmoothCurveData F) (C' : SmoothCurveData E)
  (p : C'.X ⟶ C.X) (S : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℝ), finrank ℚ F ≤ d →
  C.genus2 = g → IsBaseChange2 p → C.IsGoodOutside2 S →
  (∀ l ∈ S, 2 * g - 2 ≤ r l ∨ ∃ s, HasModelWithSingularMass C (l.valuation F).valuationSubring s ∧ rescalingBound g s ≤ r l) →
    DeterminantHeightBound C' m (finrank F E * (m ^ 2 / 2 * (∑ l ∈ S, (r l + ε) * Real.log (Ideal.absNorm l.asIdeal) +
      (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) + A))

def DegreeGapBoundOfLocalWeights : Prop := ∀ (g d m : ℕ) (ε : ℝ), 2 ≤ g → 2 ≤ m → 0 < ε → ∃ A : ℝ, ∀ (F : Type) [Field F]
  [NumberField F] (C : SmoothCurveData F) (S : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℝ),
  finrank ℚ F ≤ d → C.genus2 = g → C.IsGoodOutside2 S →
  (∀ l ∈ S, 2 * g - 2 ≤ r l ∨ ∃ s, HasModelWithSingularMass C (l.valuation F).valuationSubring s ∧ rescalingBound g s ≤ r l) →
    degree3 C m - degree3 C 1 ≤ m * (m - 1) / 2 * (∑ l ∈ S, (r l + ε) * Real.log (Ideal.absNorm l.asIdeal) +
      (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) + A

end ArithmeticCore.BogomolovMiyaokaYauTheory
