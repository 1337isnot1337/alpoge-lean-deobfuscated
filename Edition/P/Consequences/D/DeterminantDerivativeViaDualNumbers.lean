/- Reading edition
Uses the first-order dual number extension of a derivation to prove that D(Z) = YZ implies
D(det Z) = tr(Y) det Z.
-/

module
public import P.AdditionalResults.F.FourModulePublicInterface

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2

namespace DeterminantDerivativeFormula

variable {R : Type} [CommRing R] [Algebra ℚ R] (D : Derivation ℚ R R)

def dualNumberHom2 : R →+* DualNumber R where
  toFun r := TrivSqZeroExt.inl r + TrivSqZeroExt.inr (D r)
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [Derivation.leibniz, smul_eq_mul]
      ring
  map_zero' := by ext <;> simp
  map_add' a b := by
    ext <;> simp

end DeterminantDerivativeFormula

theorem deriv_det_eq_trace_mul_det : DeterminantDerivativeFormula := by
  intro R _ _ D ι _ _ Y Z h
  set incl := algebraMap R (DualNumber R)
  have hDataZ : (DeterminantDerivativeFormula.dualNumberHom2 D).mapMatrix Z =
      (1 + (DualNumber.eps : DualNumber R) • Y.map incl) * Z.map incl := by
    rw [add_mul, one_mul, Matrix.smul_mul, ← Matrix.map_mul, ← h]
    ext i j <;> simp [incl, TrivSqZeroExt.algebraMap_eq_inl, DeterminantDerivativeFormula.dualNumberHom2]
  have hMapEq12 := (DeterminantDerivativeFormula.dualNumberHom2 D).map_det Z
  have hDetAux4 : (Z.map incl).det = incl Z.det := (incl.map_det Z).symm
  have htrace : (Y.map incl).trace = incl Y.trace := (AddMonoidHom.map_trace incl.toAddMonoidHom Y).symm
  rw [hDataZ, Matrix.det_mul, Matrix.det_one_add_smul, pow_two, DualNumber.eps_mul_eps, mul_zero, add_zero,
    hDetAux4, htrace] at hMapEq12
  have hsnd := congrArg TrivSqZeroExt.snd hMapEq12
  simp [incl, TrivSqZeroExt.algebraMap_eq_inl, DeterminantDerivativeFormula.dualNumberHom2] at hsnd
  exact hsnd

end ArithmeticResults.Curves2
