/- Reading edition
Combines bounds for cleared numerators and auxiliary polynomial expressions to bound both
families of section polynomials by (g + 2)²⁰.
-/

import P.Arithmetic.S.StagePolynomialBoundsAndClearingStatements

noncomputable section
namespace ArithmeticCore.FixedDegree2
open ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta Indices2

theorem section_polynomial_bounds : ClearedStageNumeratorBounds := by
  intro s r D W T θ e t g φ _ _ P 𝓛 hF hu hs hRank hra hl hi hInd hcol hRow
  refine ⟨fun j f i => ?_, fun o f => ?_⟩
  · rcases i with ((((_ | l) | l) | ⟨_ | l, i⟩) | _ | q)
    · exact hF _ _ (hu _)
    · exact hF _ _ (hl f l)
    · exact hF _ _ (hi f l)
    · exact hF _ _ (hra j f i)
    · exact hF _ _ (hcol j f l i)
    · exact hF _ _ (hs _)
    · exact hF _ _ (hRank j f q)
  · rcases o with _ | j
    · exact hF _ _ (hInd f)
    · exact hF _ _ (hRow j f)

end ArithmeticCore.FixedDegree2
