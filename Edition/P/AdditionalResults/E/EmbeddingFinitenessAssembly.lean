/- Reading edition
Combines finite generation, general type, and embedding finiteness inputs to prove the
stated implication about finitely many embeddings of a field of general type.
-/

import P.AdditionalResults.S.SubfieldDescentAndFinitenessPipeline
import P.AdditionalResults.F.FiniteAlgebraEmbeddingCounts
set_option autoImplicit false

namespace UniformBounds2.FiniteEmbeddings
theorem map : UniformBounds2.GeneralTypeHomFiniteStep := by
  intro sub fg_field_bound_holds finite_automorphisms_statement k K W _ _ _ _ _ _ _ f g
  have := finite_automorphisms_statement k W inferInstance g
  refine fin ((fg_field_bound_holds k K f).subset ?_)
  rintro _ ⟨φ, rfl⟩
  exact sub k k φ.fieldRange W φ.equivFieldRange.toAlgHom g (fg_top_of_algEquiv φ.equivFieldRange g.1) (isAlgebraic_adjoin_range_algEquiv φ.equivFieldRange)
end UniformBounds2.FiniteEmbeddings
