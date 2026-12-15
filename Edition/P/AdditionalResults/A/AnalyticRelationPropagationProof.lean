/- Reading edition
Establishes the propagation of analytic relations, namely uniqueness of truncated
expansions, vanishing for analytic functions, and coefficient compatibility, by packaging
previously proven extension and encoding lemmas.
-/

import P.AdditionalResults.T.TaylorPowerSeriesEmbedding

set_option autoImplicit false
namespace UniformBounds2.AnalyticRelationPropagationProof
theorem binomialMatrix : UniformBounds2.TaylorExpansionProperties :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ h => ⟨ext h, fun _ h => apply_coordinate h⟩, fun _ _ _ _ _ _ _ _ _ _ _ _ g _ _ _ _ _ h _ _ u c => filteredWindow_eq_zero_iff_tmul g h u c⟩
end UniformBounds2.AnalyticRelationPropagationProof
