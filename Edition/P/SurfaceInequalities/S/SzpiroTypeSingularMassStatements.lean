/- Reading edition
Defines singular mass via independent sections at nonsmooth fiber points and formulates
Szpiro-type, degree, and finiteness statements uniform in degree, along with existence
statements for genus at least three examples over ℚ.
-/

import P.SurfaceInequalities.L.LocalSpreadWeightDegreeBounds

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory

open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential IsDedekindDomain SmoothCurveData IsLocalRing

variable {F : Type} [Field F] (C : SmoothCurveData F)

def HasIndependentSingularMass (O : ValuationSubring F) (n : ℕ) : Prop := ∃ (ν : ℕ) (𝒳 : Scheme.{0}) (_ : IsIntegral 𝒳)
  (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳) (m : 𝒳 → ℕ) (U : 𝒳 → 𝒳.Opens) (ω : Ω[𝒳.functionField⁄Base t])
  (c : 𝒳 → 𝒳.functionField), IsBoundedNodalModel C O ν t i ∧
    (∀ y, y ∈ U y ∧ IsNodalChart2 t (U y) (c y • ω) ∧ DifferentialDivisibilityBound t (U y) (c y • ω) y (m y)) ∧
    ∃ (k : Type) (_ : Field k) (o : Spec (.of k) ⟶ Spec (.of O)) (r N : ℕ) (p : Fin r → (Spec (.of k) ⟶ 𝒳))
      (s : Fin N → 𝒳.functionField) (a : Fin r → Fin N → k),
      (∀ i, p i ≫ t = o ∧ ¬(t.stalkMap (p i (closedPoint k))).hom.FormallySmooth) ∧
      (∀ j y, s j / c y ^ 2 ∈ regularFunctions (U y)) ∧ (∀ i j, HasValueAt (p i) (s j / c (p i (closedPoint k)) ^ 2) (a i j)) ∧
      LinearIndependent k a ∧ n ≤ ∑ i, m (p i (closedPoint k))

def SingularMassSumBound [NumberField F] (h : ℝ) : Prop := ∀ (E : Type) [Field E] [NumberField E] [Algebra F E]
  (C' : SmoothCurveData E) (p : C'.X ⟶ C.X) (S : Finset (HeightOneSpectrum (𝓞 E))) (n : HeightOneSpectrum (𝓞 E) → ℕ),
  IsBaseChange2 p → (∀ l ∈ S, HasIndependentSingularMass C' (l.valuation E).valuationSubring (n l)) →
    ∑ l ∈ S, n l * Real.log (Ideal.absNorm l.asIdeal) ≤ finrank F E * h

def UniformConductorStatement2 (p : ℕ → ∀ (F : Type) [Field F] [NumberField F], SmoothCurveData F → ℝ → ℝ → Prop) : Prop :=
  ∀ (g d : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurveData F)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (N : ℝ), finrank ℚ F ≤ d → C.genus2 = g → C.IsGoodOutside2 S →
    N = ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)| → p g F C N (ε * N + A)

def VolumeUpperBound : Prop := UniformConductorStatement2 fun g _ _ _ C _ e =>
  SingularMassSumBound C ((2 * g + 1) / (g - 1) * (degree3 C 2 - degree3 C 1) + e)

def SlopeInequality : Prop := UniformConductorStatement2 fun g _ _ _ C _ e => 4 * (g - 1) * degree3 C 1 ≤ g * (degree3 C 2 - degree3 C 1) + e

def ExplicitDegreeBound : Prop := UniformConductorStatement2 fun g _ _ _ C N e => SingularMassSumBound C ((4 * g + 2) * N + e)

def RefinedSzpiroBound : Prop := UniformConductorStatement2 fun g F _ _ C _ e => SingularMassSumBound C ((4 * g + 2) * Real.log |(discr F : ℝ)| +
  (2 * g + 1) / (g - 1) * ∑ᶠ (l) (_ : nodeSupport2 C l ≠ 0), localSpreadWeight C l * Real.log (Ideal.absNorm l.asIdeal) + e)

def DegreeOneConductorBound : Prop := UniformConductorStatement2 fun g _ _ _ C N e => degree3 C 1 ≤ g / 2 * N + e

def RefinedDegreeOneBound : Prop := UniformConductorStatement2 fun g F _ _ C _ e => degree3 C 1 ≤ g / 2 * Real.log |(discr F : ℝ)| +
  g / (4 * (g - 1)) * ∑ᶠ (l) (_ : nodeSupport2 C l ≠ 0), localSpreadWeight C l * Real.log (Ideal.absNorm l.asIdeal) + e

def FinitenessOfLocallyBoundedCurves : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (η : ℝ), 2 ≤ g → 0 < η →
  ∃ (n : ℕ) (T : Fin n → SmoothCurveData F), ∀ C : SmoothCurveData F, C.genus2 = g → (∀ l, nodeSupport2 C l ≠ 0 → ∃ k : ℕ,
    HasIndependentSingularMass C (l.valuation F).valuationSubring k ∧ (2 * g + 1) * localSpreadWeight C l + η ≤ (g - 1) * k) →
      ∃ i, C.IsIsomorphic (T i)

def FinitenessOfScaledMultiplicityCurves : Prop := ∀ (F : Type) [Field F] [NumberField F] (g m : ℕ), 2 ≤ g → 3 * (2 * g + 1) < m ^ 2 * (g - 1) →
  ∃ (n : ℕ) (T : Fin n → SmoothCurveData F), ∀ C : SmoothCurveData F, C.genus2 = g → (∀ l, nodeSupport2 C l ≠ 0 → ∃ ν : ℕ,
    HasModelWithSingularMass C (l.valuation F).valuationSubring (ν / m) ∧
      HasIndependentSingularMass C (l.valuation F).valuationSubring (ν * m)) → ∃ i, C.IsIsomorphic (T i)

def ExistsGenusThreeMassTwo : Prop := ∃ (C : SmoothCurveData ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.genus2 ∧
  HasIndependentSingularMass C (l.valuation ℚ).valuationSubring 2

def ExistsCurvesForEachMultiplicity : Prop := ∀ m : ℕ, 0 < m → ∃ (C : SmoothCurveData ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.genus2 ∧
  nodeSupport2 C l ≠ 0 ∧ HasModelWithSingularMass C (l.valuation ℚ).valuationSubring (1 / m) ∧
    HasIndependentSingularMass C (l.valuation ℚ).valuationSubring m

end ArithmeticCore.BogomolovMiyaokaYauTheory
