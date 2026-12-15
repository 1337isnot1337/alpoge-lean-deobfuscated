/- Reading edition
Builds the universal curve polynomial over integer coefficients and uses the resultant
with its derivative, which is nonzero exactly for separable monic polynomials, to give a
separability polynomial.
-/

import P.GeometricBounds.P.PresentationStepStatements

noncomputable section

open Polynomial

namespace ArithmeticCore.MilnorWood2.StepBounds.AuxiliaryEstimates6

private def universalCurvePoly (k : ℕ) : (MvPolynomial (Option (BelowDiagonalPairs k)) ℤ)[X] :=
  X ^ k - C (MvPolynomial.X none ^ (k + 1)) +
    ∑ p : BelowDiagonalPairs k, C (MvPolynomial.X (some p) * MvPolynomial.X none ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)

private theorem map_universalCurvePoly {k d : ℕ} (u : WeightedPlaneAndMonicCoefficients k d) (T : ℂ) :
    (universalCurvePoly k).map
      (MvPolynomial.aeval (R := ℤ) (fun o : Option (BelowDiagonalPairs k) => o.elim T u.1)).toRingHom = u.F T := by
  simp [universalCurvePoly, WeightedPlaneAndMonicCoefficients.F, Polynomial.map_sum]

private theorem curve_monic_natDegree {k d : ℕ} (hk : 0 < k) (u : WeightedPlaneAndMonicCoefficients k d) (T : ℂ) :
    (u.F T).Monic ∧ (u.F T).natDegree = k := by
  have hq : (-C (T ^ (k + 1)) + ∑ p : BelowDiagonalPairs k, C (u.1 p * T ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)).degree <
      (X ^ k : ℂ[X]).degree := by
    rw [degree_X_pow]
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [degree_neg]
      exact degree_C_le.trans_lt (by exact_mod_cast hk)
    · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe k)).2 fun p _ => ?_)
      exact (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.2 p.1.2.isLt)
  have hF : u.F T = X ^ k + (-C (T ^ (k + 1)) +
      ∑ p : BelowDiagonalPairs k, C (u.1 p * T ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)) := by
    rw [WeightedPlaneAndMonicCoefficients.F]; ring
  rw [hF]
  exact ⟨(monic_X_pow k).add_of_left hq, by rw [natDegree_add_eq_left_of_degree_lt hq, natDegree_X_pow]⟩

private theorem resultant_ne_zero_iff_separable {f : ℂ[X]} {k : ℕ} (hf : f.Monic)
    (hk : f.natDegree = k) : resultant f (derivative f) k (k - 1) ≠ 0 ↔ f.Separable := by
  subst hk
  rw [← natDegree_derivative f, Ne, resultant_eq_zero_iff, separable_def]
  have := hf.ne_zero
  tauto

theorem separability_polynomial_exists : SeparabilityPolynomialExists := by
  intro k hk
  refine ⟨resultant (universalCurvePoly k) (derivative (universalCurvePoly k)) k (k - 1),
    fun d u T => ?_⟩
  obtain ⟨hm, hMapEq⟩ := curve_monic_natDegree hk u T
  rw [← resultant_ne_zero_iff_separable hm hMapEq, ← map_universalCurvePoly u T, derivative_map,
    resultant_map_map]
  rfl

end ArithmeticCore.MilnorWood2.StepBounds.AuxiliaryEstimates6
