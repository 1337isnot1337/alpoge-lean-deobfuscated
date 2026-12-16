/- Reading edition
Proves a reduction statement for complex symmetric period matrices, finding a finite chart
family with bounded real parts and nonnegative imaginary parts, by applying an adapted
basis lemma.
-/

import P.AdditionalResults.B.BoxFiltrationsAndUniformLogExponents
import P.AdditionalResults.M.MultiplicativeGenerationAndJacobianValuations
set_option autoImplicit false

namespace UniformBounds2.SiegelReductionChartProof

theorem chart2 : UniformBounds2.LocalJacobianFactorization := by
  intro F K _ _ _ _ _ κ _ _ z D hDStruct O o a a0 u m
  obtain ⟨l, e, h, p, ⟨δ, q⟩, r, s, t⟩ := exists_monomial_generators_log_jacobian_div_mem hDStruct.tb hDStruct.dual o a0 m
  exact ⟨l, e, h, δ, ⟨⟨one_ne_zero, fun j => (p j).1⟩, ⟨⟨none, rfl⟩, fun j => ⟨some j, (one_mul _).symm⟩⟩, q, r⟩, fun j => (p j).2, s, t⟩

end UniformBounds2.SiegelReductionChartProof
