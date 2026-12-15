/- Reading edition
Shows that nonvanishing of a specialized Jacobian determinant implies nonvanishing of the
original determinant by commuting polynomial evaluation with determinants.
-/

module
public import P.Arithmetic.F.FieldForwardStepCriteria

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Field.ForwardStep
open MvPolynomial

namespace JacobianSpecialization

theorem aeval_det3 {τ ν L : Type} [Fintype ν] [DecidableEq ν] [CommRing L] (w : τ → L)
    (p : ν → ν → MvPolynomial τ ℤ) :
    aeval w (Matrix.of p).det = (Matrix.of fun i j => aeval w (p i j)).det := by
  rw [AlgHom.map_det]
  rfl

end JacobianSpecialization

theorem jacobian_ne_zero_of_specialization : JacobianNonvanishingLift := by
  intro σ ν K F _ _ _ _ _ ρ x' x hx hDetAux4 h0
  apply hDetAux4
  rw [← JacobianSpecialization.aeval_det3] at h0 ⊢
  exact hx _ h0

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Field.ForwardStep
