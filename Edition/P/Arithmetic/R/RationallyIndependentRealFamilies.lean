/- Reading edition
Uses the rank of the real numbers over the rationals to obtain linearly independent real
families of any prescribed finite size.
-/

import P.Arithmetic.B.BoundedFunctionSpacesAndDimensionLemmas

noncomputable section

namespace ArithmeticCore.CurveModuli.ResidueCriterionForApproximation

open ValuedFunctionFields IntermediateField Module Set
open scoped NNReal Classical

theorem exists_rat_independent_reals : IndependentWeightsStep := by
  intro m
  obtain ⟨c, hc⟩ := exists_linearIndependent_of_le_rank (R := ℚ) (M := ℝ) (n := m)
    (Real.rank_rat_real ▸ (Cardinal.nat_lt_continuum m).le)
  refine ⟨fun i => NNReal.mk (Real.exp (c i)) (Real.exp_pos _).le,
    fun i => NNReal.coe_ne_zero.1 (Real.exp_pos _).ne', fun β h => ?_⟩
  have h1 := congrArg (fun x : ℝ≥0 => Real.log x) h
  simp only [NNReal.coe_prod, NNReal.coe_zpow, NNReal.coe_mk, NNReal.coe_one, Real.log_one] at h1
  rw [Real.log_prod fun i _ => zpow_ne_zero _ (Real.exp_pos _).ne'] at h1
  funext i
  exact_mod_cast Fintype.linearIndependent_iff.1 hc (fun i => β i) (by simpa [Rat.smul_def] using h1) i

end ArithmeticCore.CurveModuli.ResidueCriterionForApproximation
