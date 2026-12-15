import RationalAbc.Certificates.Derivative
import Mathlib.RingTheory.MvPolynomial.Tower

/-!
# Naturality of Witt coefficient derivatives

Project 11, P.M44118:91–106, 142–155, 233–240.
Original mathematics: Alpöge–Anonymous–Claude.
Changing coefficients along any ring homomorphism commutes with Witt
differentiation. Evaluate the derivative on the universal Witt family
over the target ring, then compare coefficients after base change.
The evaluation identities of P.M44118:91–106,142–155 are in
RationalAbc.Certificates.Derivative.
-/

open MvPolynomial
open RationalAbcReading.WeightedCount.Support RationalAbcReading.Auxiliary
open RationalAbcReading.Certificates
noncomputable section
namespace RationalAbcReading.Elimination

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

-- Project 11 · P.M44118 · lines 233–240
theorem derivative_map_ringHom {A : Type} [CommRing A] (f : K →+* A)
    (I : WittMultiIndex dep) (Q : WittCoordinatePolynomial K dep) :
    wittDerivative p A I (MvPolynomial.map f Q) = MvPolynomial.map f (wittDerivative p K I Q) := by
  let _ : Algebra K A := f.toAlgebra
  have h := evalWitt_derivative (wittVariables p dep A) I Q
  rw [evalWitt_variables_extend] at h
  refine Eq.trans ?_ h
  rw [wittDerivative_eq_coeff, expandAtSum, evalWitt, evalWitt]
  exact congrArg (fun G : WittCoordinatePolynomial (WittCoordinatePolynomial A dep) dep => G.coeff I)
    (aeval_map_algebraMap A _ Q)

end RationalAbcReading.Elimination
