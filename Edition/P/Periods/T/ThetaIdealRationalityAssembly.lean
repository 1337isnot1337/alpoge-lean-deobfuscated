/- Reading edition
Assembles the divisibility facts on the level M to prove the combined statement that the
theta ideal and the theta constants are rational for every suitable level.
-/

import P.Periods.T.ThetaIdealDescentAndConjugation
import P.Periods.A.AlgebraicConstantsInThetaRatioFields

namespace PeriodLatticeRealization

theorem theta_ideal_constant_rationality : ThetaIdealAndConstantRationality := by
  intro g M hM hd
  have hL : reductionConstant g ∣ M := (dvd_mul_right _ _).trans hd
  have h₄ : 4 ∣ M := (Dvd.dvd.mul_right (pow_dvd_pow 2 (show 2 ≤ g + 4 by omega)) _).trans hL
  obtain ⟨δ, hδ⟩ := exists_uniform_degree_bound hM (Nat.le_of_dvd hM hL) h₄
  refine ⟨theta_ideal_descent_and_conjugation hM.ne' hd, fun τ h L _ _ i y hy hζ _ F _ _ ρ hρ s τ' σ ε h' hε ker k ⟨c, hc⟩ => ?_⟩
  exact mem_range_of_isAlgebraic2 hM h hρ (theta_ideal_descent_and_conjugation hM.ne' hd τ h L i y hy hζ).1 (is_algebraic_of_ae_constant_ratio hM
    (even_iff_two_dvd.2 (.trans (by decide) h₄)) (hδ τ h L i y hy F ρ hρ) h' hε ker hc)

end PeriodLatticeRealization
