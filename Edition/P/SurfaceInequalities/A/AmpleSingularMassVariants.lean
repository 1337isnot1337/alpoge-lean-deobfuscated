/- Reading edition
Defines a variant of singular mass using ample compatible local generators, states that it
implies the independent version, and formulates the corresponding sum bound, Szpiro-type
statement and a genus three example.
-/

import P.SurfaceInequalities.S.SzpiroTypeSingularMassStatements

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory

open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential IsDedekindDomain SmoothCurveData IsLocalRing

def LocallyPrincipalDivisor {𝒳 : Scheme.{0}} [IsIntegral 𝒳] (c : 𝒳 → 𝒳.functionField) : Prop := ∀ y, ∃ n > 0,
  ∃ (s : 𝒳.functionField) (W : 𝒳.Opens), y ∈ W ∧ IsAffineOpen W ∧ ∀ z, s / c z ^ n ∈ localRing2 z ∧
    (z ∈ W ↔ IsUnitAt2 z (s / c z ^ n))

variable {F : Type} [Field F] (C : SmoothCurveData F)

def HasAmpleSingularMass (O : ValuationSubring F) (n : ℕ) : Prop := ∃ (ν : ℕ) (𝒳 : Scheme.{0}) (_ : IsIntegral 𝒳)
  (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳) (m : 𝒳 → ℕ) (U : 𝒳 → 𝒳.Opens) (ω : Ω[𝒳.functionField⁄Base t])
  (c : 𝒳 → 𝒳.functionField), IsBoundedNodalModel C O ν t i ∧
    (∀ y, y ∈ U y ∧ IsNodalChart2 t (U y) (c y • ω) ∧ DifferentialDivisibilityBound t (U y) (c y • ω) y (m y) ∧
      ∀ z ∈ U y, IsUnitAt2 z (c y / c z)) ∧ LocallyPrincipalDivisor c ∧
    ∃ (k : Type) (_ : Field k) (o : Spec (.of k) ⟶ Spec (.of O)) (T : Finset (Spec (.of k) ⟶ 𝒳)),
      (∀ p ∈ T, p ≫ t = o ∧ ¬(t.stalkMap (p (closedPoint k))).hom.FormallySmooth) ∧
        n ≤ ∑ p ∈ T, m (p (closedPoint k))

def AmpleSingularMassSumBound [NumberField F] (h : ℝ) : Prop := ∀ (E : Type) [Field E] [NumberField E] [Algebra F E]
  (C' : SmoothCurveData E) (p : C'.X ⟶ C.X) (S : Finset (HeightOneSpectrum (𝓞 E))) (n : HeightOneSpectrum (𝓞 E) → ℕ),
  IsBaseChange2 p → (∀ l ∈ S, HasAmpleSingularMass C' (l.valuation E).valuationSubring (n l)) →
    ∑ l ∈ S, n l * Real.log (Ideal.absNorm l.asIdeal) ≤ finrank F E * h

def AmpleMassImpliesIndependentMass : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurveData F) (O : ValuationSubring F) (n : ℕ),
  O ≠ ⊤ → HasAmpleSingularMass C O n → HasIndependentSingularMass C O n

def AmpleSzpiroBound : Prop := UniformConductorStatement2 fun g _ _ _ C N e => AmpleSingularMassSumBound C ((4 * g + 2) * N + e)

def ExistsGenusThreeAmpleMassTwo : Prop := ∃ (C : SmoothCurveData ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.genus2 ∧
  HasAmpleSingularMass C (l.valuation ℚ).valuationSubring 2

end ArithmeticCore.BogomolovMiyaokaYauTheory
