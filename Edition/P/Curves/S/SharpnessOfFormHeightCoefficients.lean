/- Reading edition
Defines uniform form bounds involving bad prime norms and the field discriminant, then
formulates obstructions to lowering either coefficient below one in specified ranges.
-/

import P.Curves.C.CurveFunctionFieldDictionary

noncomputable section
namespace ArithmeticCore.SmoothCurveData
open MilnorWood2 Module NumberField IsDedekindDomain
open scoped LaurentSeries

def HeightWith2 (g r : ℕ) (a b B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (C : SmoothCurveData F) (x : C.RationalPoint2) (j : C.field →ₐ[F] F⸨X⸩) (S : Finset (HeightOneSpectrum (𝓞 F))),
  finrank ℚ F ≤ r → C.genus2 = g → IsExpansion2 x j → C.IsGoodOutside2 S → ∀ m : ℕ, 0 < m →
    FormsLe2 m (extend2 (regularOff2 j) E) (m * finrank F E *
      (a * ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + b * Real.log |(discr F : ℝ)| + B))

def AbcCriteria : Prop := (∀ n : ℕ, 0 < n → ∀ a < (1 : ℝ), ∀ b B, ¬ HeightWith2 (2 * n + 1 - n.gcd 4) 1 a b B) ∧
  ∀ g r : ℕ, 2 ≤ g → 2 ≤ r → ∀ b < (1 : ℝ), ∀ a B, ¬ HeightWith2 g r a b B

end ArithmeticCore.SmoothCurveData
