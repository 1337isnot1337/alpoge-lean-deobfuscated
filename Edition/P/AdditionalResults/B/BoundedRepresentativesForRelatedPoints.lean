/- Reading edition
Applies a reduction to find a bounded representative related in either direction to each
point when every tuple of length t + 1 contains a related pair.
-/

import P.Heights.P.ProjectiveClosureAndHeightDescent
import P.Heights.C.CommonEvaluationBasesForFunctionFamilies
set_option autoImplicit false

open CanonicalHeights2.P.CommonEvaluationBases in
theorem CanonicalHeights2.P.exists_bounded_related_representative : CanonicalHeights2.CommonEvaluationBasisExists := by
  unfold CanonicalHeights2.CommonEvaluationBasisExists
  intro Z J _ f A B h
  exact exists_common_evaluation_basis f A B h
