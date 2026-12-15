/- Reading edition
Defines a specialized auxiliary hypothesis and combines it with five further assumptions
to establish the conjunction of two orthogonality conditions.
-/

import P.MixedShimura.M.MixedTransferStatementDef

set_option autoImplicit false
namespace JointOrthogonality
open MixedShimura2

def specializedOrthogonalityInput : Prop := LargeGaloisOrbitStatement everyAtom
def OrthogonalToBoth : Prop := MixedOptimalityStatement ∧ JacobiOptimalityStatement
theorem eq_top_of_base_and_generator_mem (s : BoundedProjectorRealization) (finiteness_proof : optFiniteOfCoreAndLift) (ind : InducedHomFamilyExists) (pure_case_transfer_of_inputs : FullFinitenessImpliesMixedStatement) (mixed_transfer_via_descent : ProjectiveTransfer.MixedTransferStatement) (a : specializedOrthogonalityInput) : OrthogonalToBoth :=
  have z := finiteness_proof _ s (ind _ s a)
  ⟨pure_case_transfer_of_inputs z, mixed_transfer_via_descent z⟩
end JointOrthogonality
