/- Reading edition
Combines dense subspace, rational image and twisted tensor statements to prove that
derivation matrices acting on suitable generating families are scalar.
-/

import P.AdditionalResults.G.GeneralizedEigenspaceGradingOfDerivations
import P.AdditionalResults.G.GeneralTypeExcludesSimpleTranscendental

set_option autoImplicit false
namespace UniformBounds2.AssemblyBounds

theorem mul_vec_eq_of_cm_fixed_torsion (sub : UniformBounds2.GeneralTypeStableUnderBaseChange) (rat : UniformBounds2.RationalCurveNotGeneralType) (toTensor2 : UniformBounds2.BaseChangeProperties2) : UniformBounds2.derivationMatrixRigidity := by
  intro F K _ _ _ _ r ψ B μ δ gt interp li top hδ
  obtain ⟨L, _, _, _, _, j, fr⟩ := toTensor2.2 F K gt.1 (AlgebraicClosure F)
  obtain ⟨d, hd⟩ := exists_derivation_lift2 j fr.1 δ
  exact matrix_scalar_of_not_rational j fr.1 ((toTensor2.1 F (AlgebraicClosure F) L K j gt.1 interp fr).2.1 _ ψ li) top hδ hd fun ⟨K₀, t, tr, hTSpec⟩ => adjoin_transcendental_ne_top j sub rat gt fr.1 K₀ t tr hTSpec

end UniformBounds2.AssemblyBounds
