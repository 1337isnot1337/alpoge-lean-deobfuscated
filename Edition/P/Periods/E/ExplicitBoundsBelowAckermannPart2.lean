/- Reading edition
Packages the explicit bound functions as satisfying the required predicates, proves they
are computable, and bounds each by the Ackermann function at every level of at least five.
-/

import P.Periods.A.AckermannBoundsForThetaConstantsPart2
import P.Periods.L.LevelTwoDegreeSeparationPart2
import P.Periods.T.ThetaFibreDeterminantSeparationPart2
import P.Periods.T.ThetaTorsionVanishingLevelPart2

namespace PeriodLatticeRealization

open ArithmeticCore.AbelianHeights2.FaltingsHeightBounds

theorem explicit_bounds_computable_ackermann : (HomogeneousDegreeSeparates thetaDimensionLevelTwo ∧ TorsionVanishingLevel productLevel ∧
      JacobianIntegralityLevel thetaLevelBound separationFactorialBound) ∧
    (Computable thetaDimensionLevelTwo ∧ (Computable fun x : ℕ × ℕ × ℕ => productLevel x.1 x.2.1 x.2.2) ∧
      Computable thetaLevelBound ∧ Computable₂ separationFactorialBound) ∧
    ∀ r, 5 ≤ r → (∀ g, thetaDimensionLevelTwo g ≤ ack r (g + 5)) ∧ (∀ g N k, productLevel g N k ≤ ack r (g + N + k + 5)) ∧
      (∀ g, thetaLevelBound g ≤ ack r (g + 5)) ∧ ∀ g M, separationFactorialBound g M ≤ ack r (g + M + 5) :=
  ⟨⟨homogeneous_degree_separates_level_two, torsion_vanishing_level_product, theta_separation_factorial_bound⟩, computable_theta_level_constants,
    fun _ => theta_constants_le_ackermann⟩

end PeriodLatticeRealization
