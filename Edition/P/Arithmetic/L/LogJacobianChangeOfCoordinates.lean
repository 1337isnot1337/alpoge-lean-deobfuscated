/- Reading edition
Defines derivations using the inverse logarithmic derivative matrix and proves determinant
formulas for changing all coordinates or replacing a single coordinate.
-/

module
public import P.AdditionalResults.G.GeneralizedAbcAndLogarithmicPairBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveDerivationBounds.IsGaussianRank
open StatementData

def logDerivativeMatrix (P : Pair) (v : Fin P.n → P.K) : Matrix (Fin P.n) (Fin P.n) P.K :=
  Matrix.of fun l j => P.shiftDerivation j (v l) / v l

def dualLogDerivation (P : Pair) (v : Fin P.n → P.K) (i : Fin P.n) : Derivation ℚ P.K P.K :=
  ∑ j, (logDerivativeMatrix P v)⁻¹ j i • P.shiftDerivation j

theorem dual_log_derivation_apply (P : Pair) (v : Fin P.n → P.K) (i : Fin P.n) (w : P.K) :
    dualLogDerivation P v i w = ∑ j, (logDerivativeMatrix P v)⁻¹ j i * P.shiftDerivation j w := by
  rw [dualLogDerivation, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  simp

theorem dual_log_matrix_eq_mul_inv (P : Pair) (v : Fin P.n → P.K) (w : Fin P.n → P.K) :
    (Matrix.of fun l i => dualLogDerivation P v i (w l) / w l) = logDerivativeMatrix P w * (logDerivativeMatrix P v)⁻¹ := by
  ext l i
  simp only [Matrix.of_apply, Matrix.mul_apply, dual_log_derivation_apply, logDerivativeMatrix, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem log_jacobian_eq_det_mul (P : Pair) (v : Fin P.n → P.K) (hWitness : P.logJacobian2 v ≠ 0)
    (w : Fin P.n → P.K) :
    P.logJacobian2 w = (Matrix.of fun l i => dualLogDerivation P v i (w l) / w l).det * P.logJacobian2 v := by
  have hu : IsUnit (logDerivativeMatrix P v).det := isUnit_iff_ne_zero.2 hWitness
  change (logDerivativeMatrix P w).det = _ * (logDerivativeMatrix P v).det
  rw [dual_log_matrix_eq_mul_inv, ← Matrix.det_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu,
    Matrix.mul_one]

theorem log_jacobian_update (P : Pair) (v : Fin P.n → P.K) (hWitness : P.logJacobian2 v ≠ 0) (i : Fin P.n)
    (w : P.K) :
    P.logJacobian2 (Function.update v i w) = dualLogDerivation P v i w / w * P.logJacobian2 v := by
  have hu : IsUnit (logDerivativeMatrix P v).det := isUnit_iff_ne_zero.2 hWitness
  set c : Fin P.n → P.K := fun l => dualLogDerivation P v l w / w
  have hc : c = Matrix.vecMul (fun j => P.shiftDerivation j w / w) (logDerivativeMatrix P v)⁻¹ := by
    funext l
    simp only [c, Matrix.vecMul, dotProduct, dual_log_derivation_apply, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hAction4 : (fun j => P.shiftDerivation j w / w) = ∑ l, c l • logDerivativeMatrix P v l := by
    have h : ∑ l, c l • logDerivativeMatrix P v l = Matrix.vecMul c (logDerivativeMatrix P v) := by
      funext j
      simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
    rw [h, hc, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hu, Matrix.vecMul_one]
  have hM : logDerivativeMatrix P (Function.update v i w) =
      (logDerivativeMatrix P v).updateRow i (∑ l, c l • logDerivativeMatrix P v l) := by
    rw [← hAction4]
    ext l j
    by_cases hl : l = i
    · subst hl
      simp [logDerivativeMatrix]
    · simp [logDerivativeMatrix, hl]
  change (logDerivativeMatrix P (Function.update v i w)).det = _
  rw [hM, Matrix.det_updateRow_sum, smul_eq_mul]
  rfl

end ArithmeticCore.EffectiveDerivationBounds.IsGaussianRank
