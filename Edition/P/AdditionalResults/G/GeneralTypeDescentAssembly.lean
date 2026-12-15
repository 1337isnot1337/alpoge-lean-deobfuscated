/- Reading edition
Assembles earlier descent lemmas into the stated general-type transfer results, deducing
them from valuation, subspace and lifting hypotheses supplied as assumptions.
-/

import P.AdditionalResults.U.UniformBoundsDeductionPipeline
import P.AdditionalResults.G.GeneralTypeDescentAlongValuations
set_option autoImplicit false

namespace UniformBounds2.AlgebraicExtensionComparison

theorem general_type_descent_statement : UniformBounds2.BasisSpecializationStep := fun subFormula sub down lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ _ fg hCoordWeight hIntegralAt2 sj lo c r gt =>
  generalType_of_specialization φ sj c subFormula sub down lift fg hCoordWeight hIntegralAt2 lo r gt
theorem general_type_transfer_statement : UniformBounds2.SpecialFiberFromBasisSpec := by
  intro sub generalType_of_specialization k Ω R _ _ _ _ _ _ _ _ fg tr O S _ _ φ sj lo c ⟨t, ht⟩ hTr gt
  obtain ⟨-, n, w, -, -, -, hW, -⟩ := id gt
  obtain ⟨u, y, bu, hIntegralAt2⟩ := exists_distinguished_basis_of_trdeg_one φ sj c lo tr ht hTr hW
  exact generalType_of_specialization k Ω R S Unit (Fin n) u y () O φ (fun j => (j.2 rfl).elim) fg bu hIntegralAt2 sj lo c (fun j => (j.2 rfl).elim) (ext sub _ gt)

end UniformBounds2.AlgebraicExtensionComparison
