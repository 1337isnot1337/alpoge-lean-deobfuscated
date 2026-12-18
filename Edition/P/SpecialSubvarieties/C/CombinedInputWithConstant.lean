/- Reading edition
Keep the uniform zero-free region and use 24 as the witness
for the exponent in the polynomial Frobenius prime bound.
-/

import P.SpecialSubvarieties.U.UniformZetaAndFrobeniusHypotheses
import P.SpecialSubvarieties.Z.ZeroFreeRegionFrobeniusInputs

theorem AnalyticNumberTheoryHypotheses.ExplicitZetaAndFrobeniusBounds.to_combined_input (h :
    AnalyticNumberTheoryHypotheses.ExplicitZetaAndFrobeniusBounds) : AnalyticNumberTheoryInputs.ZetaAndFrobeniusBounds :=
    ⟨h.zeroFreeRegion, 24, h.ch⟩
