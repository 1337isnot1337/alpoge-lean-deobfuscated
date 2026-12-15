/- Reading edition
Applies the implication from the field criterion to the established number field result to
verify the stage hypotheses.
-/

import P.SpecialSubvarieties.S.StageHypothesesFromFieldCriterion
import P.AuxiliaryBounds.Q.QuantitativeFieldCriterionAssembly

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

namespace Deduction2.Compatibility

theorem stage_hypotheses_hold : Deduction2.satisfiesStageHypotheses := Deduction2.stage_hypotheses_of_field_criterion ZeroEstimates.main_statement_proof

end Deduction2.Compatibility
