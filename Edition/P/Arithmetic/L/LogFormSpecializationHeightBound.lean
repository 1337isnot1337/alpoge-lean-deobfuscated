/- Reading edition
Defines a uniform specialization height statement for finite families of logarithmic forms
with a linear term in the degree-normalized parameter and a degree-dependent constant.
-/

import P.AdditionalResults.G.GeneralizedAbcAndLogarithmicPairBounds

namespace ArithmeticCore.GridBoundary
open StatementData

def LogFormSpecializationHeightBound2 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.IsLogForm2 m k (f i)) →
  ∀ ε > 0, ∃ (U : P.SpecializationModel f) (B : ℝ), ∀ d, ∃ C : ℝ, P.SpecializationHeightBound m k U d ε fun L => B * (L / d) + C

end ArithmeticCore.GridBoundary
