/- Reading edition
Combines Frobenius norm identities, Gram determinant inequalities and a commutator
correction to bound an exponentially weighted squared pairing determinant.
-/

import P.Hypersurfaces.H.HypersurfaceMetricProofFramework

open Matrix
open scoped InnerProductSpace

namespace SmoothHypersurfaces2.OperatorModel

theorem weighted_pairing_det_bound : FrobeniusMatrixProperties → GramDeterminantProperties → CommutatorNormCorrection → WeightedPairingDeterminantBound := by
  intro evalCoeffs gp hGenAux r p T U V N x ε du hN e0 e1 t1
  obtain ⟨-, hgSpec, -, -, g1, -⟩ := gp _ p fun b => exists_bounded_bezout_coefficients (x b)
  have a := g1 fun a => exists_bounded_bezout_coefficients (V * N a * Uᴴ)
  have e : (of fun a b => ⟪exists_bounded_bezout_coefficients (V * N a * Uᴴ), exists_bounded_bezout_coefficients (x b)⟫_ℂ) = of fun a b => ⟪exists_bounded_bezout_coefficients (N a), exists_bounded_bezout_coefficients (Vᴴ * x b * U)⟫_ℂ := by
    ext a b
    rw [of_apply, of_apply, ((evalCoeffs r).2 _ _).1, ((evalCoeffs r).2 _ _).1, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc U, trace_mul_comm U]
    simp only [Matrix.mul_assoc]
  have b : ∏ a, ‖exists_bounded_bezout_coefficients (V * N a * Uᴴ)‖ ^ 2 ≤ Real.exp (∑ a, (6 * ε + 2 * ‖exists_bounded_bezout_coefficients T‖ ^ 4 - ‖exists_bounded_bezout_coefficients (Tᴴ * N a - N a * Tᴴ)‖ ^ 2)) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun a _ => le_trans ?_ (Real.add_one_le_exp _)
    have := hGenAux r T (N a) U V ε du (hN a).1 e0 e1 t1
    rw [(hN a).2] at this
    linarith
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← neg_sub, Real.exp_neg] at b
  rw [← e, ← le_mul_inv_iff₀ (Real.exp_pos _)]
  exact a.trans (mul_le_mul_of_nonneg_left b hgSpec)

end SmoothHypersurfaces2.OperatorModel
