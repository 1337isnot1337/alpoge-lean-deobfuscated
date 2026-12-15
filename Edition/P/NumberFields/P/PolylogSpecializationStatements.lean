/- Reading edition
States that specializations of finitely many logarithmic forms admit height bounds
polylogarithmic in the degree, and a stronger linear variant, as propositions over pairs
of fields.
-/

import P.AdditionalResults.G.GeneralizedAbcAndLogarithmicPairBounds

namespace ArithmeticCore.NumberFields
open StatementData

def polylogSpecializationBound : Prop := ∀ (P : StatementData.Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.IsLogForm2 m k (f i)) →
  ∀ ε > 0, ∃ (U : P.SpecializationModel f) (B : ℕ), ∀ d : ℕ,
    P.SpecializationHeightBound m k U d ε fun L => B * ((1 + Real.log d) ^ B + L / d)

def MainPeriodBound : Prop := ∀ (P : StatementData.Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.IsLogForm2 m k (f i)) →
  ∀ ε > 0, ∃ (U : P.SpecializationModel f) (C : ℝ), ∀ d : ℕ, P.SpecializationHeightBound m k U d ε fun L => C * (1 + L)

end ArithmeticCore.NumberFields
