/- Reading edition
Defines degree as the infimum of normalized bounds over base changes and states
boundedness and a degree difference estimate involving local weights and the field
discriminant.
-/

import P.SurfaceInequalities.N.NodalModelsAndVolumeInequality

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory

open CategoryTheory Module NumberField IsDedekindDomain SmoothCurveData

variable {F : Type} [Field F] [NumberField F] (C : SmoothCurveData F)

def uniformCurveBounds (m : ℕ) : Set ℝ := {h | ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] (C' : SmoothCurveData E)
  (p : C'.X ⟶ C.X), IsBaseChange2 p → DeterminantHeightBound C' m (finrank F E * h)}

def degree3 (m : ℕ) : ℝ := sInf (uniformCurveBounds C m)

def DegreeBoundsNonemptyAndBoundedBelow : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurveData F) (m : ℕ), 2 ≤ C.genus2 → 0 < m →
  (uniformCurveBounds C m).Nonempty ∧ BddBelow (uniformCurveBounds C m)

def DegreeDifferenceLocalWeightBound : Prop := ∀ (g d m : ℕ) (ε : ℝ), 2 ≤ g → 2 ≤ m → 0 < ε → ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F]
  (C : SmoothCurveData F) (S : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℕ), finrank ℚ F ≤ d →
  C.genus2 = g → C.IsGoodOutside2 S →
  (∀ l ∈ S, 2 * g - 2 ≤ r l ∨ ∃ ν, HasBoundedNodalModel C (l.valuation F).valuationSubring ν ∧ 3 * ν ≤ r l) →
    degree3 C m - degree3 C 1 ≤ m * (m - 1) / 2 * (∑ l ∈ S, (r l + ε) * Real.log (Ideal.absNorm l.asIdeal) +
      (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) + A

end ArithmeticCore.BogomolovMiyaokaYauTheory
