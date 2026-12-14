import Statements.UniformMordellCountDefinitions
import P.M25770

/-!
The explicit degree bound agrees definitionally with the imported bound obtained by
sixteen iterations of the jump operation. The equivalence for uniform point counts then
transfers the bound on rational points of smooth curves of genus at least two over
number fields.

Source · project-08 · Statements.UniformMordellCountProved · lines 1–23
-/

namespace ReadingEdition.UniformMordellCountAdapter

open w439130.w839823 renaming
  w565234 → importedDegreeBound
open w439130.w285463 renaming
  w137155 → importedUniformMordellCount
open w282237 renaming
  points → uniformCurvePointsIff

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace UniformMordellCountProof

-- Reflexivity verifies that the public and imported degree bounds use the same
-- function.
theorem bound : @UniformMordellCount.Arithmetic.CurveBounds.degreeBound = @importedDegreeBound := rfl

theorem uniformMordellCountStatementIff : UniformMordellCount.Statement ↔ (type_of% @importedUniformMordellCount) := by
  unfold UniformMordellCount.Statement
  -- Rewriting the degree bound puts both point-count assertions over the same numerical
  -- function.
  rw [bound]
  -- The point-count equivalence identifies the remaining formulations of the uniform
  -- curve bound.
  exact uniformCurvePointsIff _

-- The reverse implication transfers the imported theorem to the public statement.
theorem uniformMordellCount : UniformMordellCount.Statement := uniformMordellCountStatementIff.mpr importedUniformMordellCount

end UniformMordellCountProof

end

end ReadingEdition.UniformMordellCountAdapter
