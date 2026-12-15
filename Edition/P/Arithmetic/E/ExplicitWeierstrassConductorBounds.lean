/- Reading edition
Combines estimates to bound the invariants, Faltings height and Tamagawa product of a
nonsingular globally minimal integral Weierstrass curve using its conductor.
-/

import P.Consequences.D.DivisibilityAndJointCorollaries
import P.Consequences.C.CombinedAndSecondaryBoundAssembly
import P.Arithmetic.E.ExplicitTowerConstantsPrimitiveRecursive

namespace ArithmeticCore.EllipticCurves.ConductorBounds

open StatementData ArithmeticResults ArithmeticResults.ConductorCount2  Real

theorem combined_bounds : AbcCurveSizeBounds :=
  combined_bounds_of_divisibility divisibility_of_paired_result combined_input_of_joint_results

theorem secondary_bound : ModularParametrizationBound :=
  secondary_bound_of_divisibility divisibility_of_paired_result secondary_input_of_paired_result

theorem importedRationalSzpiroBounds (n : ℕ) (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hW : ImportedIsGloballyMinimal W)
    (B : ℝ) (hB : B = importedSizeRoot (1 / ((n + 5 : ℕ) + 1)) (ArithmeticCore.ExplicitConstantsForm2.importedIntegerConstant (n + 5))
      (importedConductor (W.baseChange ℚ))) :
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤ B ^ 12 ∧ importedFaltingsHeightInt W ≤ log B ∧
      ∀ k : ℕ, 1 ≤ k → (importedTamagawaProduct W : ℝ) ≤ (2 * k) ^ 2 ^ k * B ^ (12 / k : ℝ) := by
  subst hB
  refine combined_bounds _ _ (by positivity) ?_ ?_ (ArithmeticCore.ExplicitConstantsForm2.natural_inequality_holds (n + 5)) W hΔ hW _ rfl
  · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  · exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ expTower 2 (12 * (n + 5) + 90))

end ArithmeticCore.EllipticCurves.ConductorBounds
