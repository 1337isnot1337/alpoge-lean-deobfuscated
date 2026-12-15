/- Reading edition
Uses the assumed effective bounds to verify the required search property for a procedure
returning a specified finite set of candidates.
-/

import P.AdditionalResults.A.AbelianVarietyEnumerationTransfer
import P.Periods.P.PeriodEnumerationSoundComplete

namespace AbelianVarietyEnumeration

open PeriodLatticeRealization.PeriodEncodingEnumeration

theorem candidate_search_of_effective_bounds {e C} (h : HeightFunctions.EliminationBound e C) : EnumerationSpecification fun T δ b => .some (periodEncodings T e C δ b) :=
  enumeration_of_explicit_quotient_data fun K _ n β T t δ b o i => ⟨_, Part.mem_some _, period_enumeration_correct e C h K n β T t δ b o i⟩

end AbelianVarietyEnumeration
