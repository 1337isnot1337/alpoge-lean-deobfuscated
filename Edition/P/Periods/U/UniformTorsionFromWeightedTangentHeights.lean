/- Reading edition
Combines fiber separation and weighted tangent height bounds to bound rational and
Galois-fixed torsion uniformly by dimension and field degree.
-/

import P.Periods.A.ArithmeticThetaSystemIndexReduction
import P.Periods.U.UniformTorsionByDimensionReduction
import P.Periods.E.ExplicitThetaTangentHeightComparison
import P.Periods.A.ArithmeticThetaSystemFromTorsion
import P.Periods.C.CompatibleProjectionFromNonSeparation
import P.Periods.S.SymplecticProjectionDimensionReduction

namespace PeriodLatticeRealization

open Finset

open private fixed_classes_le_iterated_bound rational_torsion_le_fixed_torsion from P.Periods.U.UniformTorsionByDimensionReduction

private theorem le_double_sum_of_add_le (f : ℕ → ℕ → ℕ) {g k t : ℕ} (h : g + k ≤ t) :
    f g k ≤ ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1), f g k :=
  (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))).trans
    (single_le_sum (f := fun g => ∑ k ∈ range (t + 1), f g k) (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega)))

theorem ArithmeticThetaSystem.VanishingOnFixedImpliesZero.fixed_points_encard_le_of_separation {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (auxiliaryValue2 : HeightFunctions.EliminationBound e C)
    {g k t : ℕ} {X : ArithmeticThetaSystem g k ⊤} (ht : g + k ≤ t) (h : X.VanishingOnFixedImpliesZero (uniformSeparationMultiple e t)) :
    X.fix_target_keys.encard ≤ uniformFixedClassBound e C t := by
  have hEightDvd : 8 ∣ 2 * reductionConstant g := ((pow_dvd_pow 2 (show 3 ≤ g + 4 by omega)).mul_right _).mul_left 2
  refine (h.torsion_encard_le2 auxiliaryValue2 (theta_tangent_height_bound le_rfl ((by norm_num : 4 ∣ 8).trans hEightDvd))
    (by rw [reductionConstant]; positivity) hEightDvd (mul_ne_zero two_ne_zero (Nat.factorial_ne_zero _)) rfl rfl
    ((Nat.factorial_dvd_factorial ?_).mul_left 2)).trans (Nat.cast_le.2 ?_)
  · refine le_trans ?_ (le_double_sum_of_add_le _ ht)
    exact le_rfl
  · unfold uniformFixedClassBound
    refine le_trans ?_ (le_double_sum_of_add_le _ ht)
    exact le_rfl

theorem torsion_bound_of_tangent_height : TorsionBoundOfWeightedTangentHeights := by
  intro e C auxiliaryValue2 g d K _ A hK hA
  obtain ⟨Γ, X, i₀, i₁, hX⟩ := exists_thetaSystem_torsion_bound A (add_le_add hA hK)
  obtain ⟨Y, hY⟩ := arithmetic_theta_index_reduction _ Γ X i₀
  have hG : 8 * AbelianVarietyGalois.dim A * Γ.index ≤ 8 * g * levelEightFactorialBound (g + d) := by gcongr
  have bound := fixed_classes_le_iterated_bound projection_dimension_reduction (c := fun t => (relationSquareBound (t + uniformSeparationMultiple e t)).factorial)
    (B := uniformFixedClassBound e C) (fun _ => Nat.factorial_ne_zero _) (fun t g k X ht => (em _).imp
      (ArithmeticThetaSystem.VanishingOnFixedImpliesZero.fixed_points_encard_le_of_separation auxiliaryValue2 ht) (X.exists_projection_of_not_separates (Nat.add_le_add_right ht _)
        (mul_ne_zero two_ne_zero (Nat.factorial_ne_zero _)) (even_two_mul _))) _ _ 1 Y hG (Nat.lt_succ_of_le hG)
  rw [Nat.cast_one, one_mul] at bound
  have k := hX.trans (hY.trans bound)
  exact ⟨(rational_torsion_le_fixed_torsion A).trans k, k⟩

end PeriodLatticeRealization
