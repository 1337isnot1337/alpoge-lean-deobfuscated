/- Reading edition
The proof identifies the public and imported rational uniformity predicates by
definitional equality. Evaluating this equality at 2 ^ 2 ^ 161 transfers the imported
full-image theorem for non-CM elliptic curves over the rationals.
-/

import Statements.SerreUniformityQuestion
import P.AdditionalResults.R.RationalUniformityExplicitThreshold

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

theorem SerreRationalUniformityProof.definitions_eq : @SerreUniformityQuestion.SerreUniformityRatAbove = @_root_.serreUniformityOverRat := rfl

theorem SerreRationalUniformityProof.target_matches : SerreUniformityQuestion.SerreUniformityRatAbove (2 ^ 2 ^ 161) = (type_of% @serre_uniformity_over_rat) :=
  congrFun SerreRationalUniformityProof.definitions_eq (2 ^ 2 ^ 161)

theorem SerreRationalUniformityProof.published_result : SerreUniformityQuestion.SerreUniformityRatAbove (2 ^ 2 ^ 161) := SerreRationalUniformityProof.target_matches.mpr @serre_uniformity_over_rat
