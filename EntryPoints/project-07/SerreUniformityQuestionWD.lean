import Statements.SerreUniformityQuestion
import P.AdditionalResults.R.RationalUniformityExplicitThreshold

/-!
The proof identifies the public and imported rational uniformity predicates by
definitional equality. Evaluating this equality at 2 ^ 2 ^ 161 transfers the imported
full-image theorem for non-CM elliptic curves over the rationals.

Source · project-07 · Statements.SerreUniformityQuestionProvedWD · lines 1–13
-/

namespace ReadingEdition.SerreUniformityQuestionWDAdapter

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

-- Identify the two rational uniformity predicates before fixing the prime threshold.
theorem SerreRationalUniformityProof.serreUniformityRatAbove_eq_imported : @SerreUniformityQuestion.SerreUniformityRatAbove = @_root_.serreUniformityOverRat := rfl

theorem SerreRationalUniformityProof.rationalUniformityAtExplicitBound_eq_imported : SerreUniformityQuestion.SerreUniformityRatAbove (2 ^ 2 ^ 161) = (type_of% @serre_uniformity_over_rat) :=
  -- Function congruence specializes the predicate equality to the threshold used by the
  -- imported theorem.
  congrFun SerreRationalUniformityProof.serreUniformityRatAbove_eq_imported (2 ^ 2 ^ 161)

-- Transport the imported proof to the public rational uniformity statement at this
-- threshold.
theorem SerreRationalUniformityProof.serreUniformityOverRationals : SerreUniformityQuestion.SerreUniformityRatAbove (2 ^ 2 ^ 161) := SerreRationalUniformityProof.rationalUniformityAtExplicitBound_eq_imported.mpr @serre_uniformity_over_rat

end ReadingEdition.SerreUniformityQuestionWDAdapter
