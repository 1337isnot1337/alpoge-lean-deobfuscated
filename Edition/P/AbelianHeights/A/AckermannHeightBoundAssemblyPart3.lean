/- Reading edition
Shows the Ackermann-based bound is monotone in its level, then combines discriminant,
growth and model inputs to give an explicit Ackermann height upper bound plus existence
and independence of regular model heights.
-/

import P.AbelianHeights.F.FinalHeightBoundConstantAssemblyPart2
import P.AbelianHeights.A.AckermannConstantBoundStatementsPart2
import P.AbelianHeights.A.AckermannGrowthHeightConstant
import P.AbelianHeights.A.AckermannLevelBoundsPart2
import P.AbelianHeights.T.ThetaLevelBoundViaAckermannPart2
import P.AbelianHeights.A.AckermannTowerGrowthBoundsPart2
import P.AbelianHeights.T.ThetaCountingBoundAckermannPart2

namespace ArithmeticCore.AbelianHeights2

open FaltingsHeightBounds in
private theorem ackBound_mono_level {r r' : ℕ} (h : r ≤ r') (x : ℕ) : shiftedAck r x ≤ shiftedAck r' x :=
  ack_mono_left (x + 5) h

open FaltingsHeightBounds in
theorem height_bounds_of_inputs (hD : productLevelAckBound) (hR : scaledGrowthAckBound)
    (hP : relationCountAckBound) :
    (HeightUpperBound2 fun g n d => ack 40 (g + n + d + 5)) ∧ existsRegularModelFiniteHeight ∧
      regularModelHeightIndependent := by
  have hN := explicit_tower_constant_bounds
  have hAckSpec := (PeriodLatticeRealization.explicit_bounds_computable_ackermann).2.2 5 le_rfl
  have hFourBound : ∀ g, 4 * PeriodLatticeRealization.reductionConstant g ≤ shiftedAck 4 g := hN.2.2.2.1
  have hTenBound : ∀ g, PeriodLatticeRealization.thetaLevelBound g ≤ shiftedAck 10 g := fun g =>
    (hFourBound g).trans (ackBound_mono_level (by norm_num) g)
  refine ⟨height_upper_bound_ack_forty height_constant_ack_bound_proof (r := 25)
    ArithmeticCore.Effective.EffectiveHeightBounds3.explicit_height_bound
    (quartic_ref_normalization_holds PeriodLatticeRealization.explicit_bounds_computable_ackermann.1.1 PeriodLatticeRealization.explicit_bounds_computable_ackermann.1.2.1
      (B := reductionLevelBound) level_bound_holds
      theta_bound_level_two_four
      (theta_bound_level_twelve theta_even_level_translate_holds ThetaNonvanishing3.theta_values_not_all_zero)
      PeriodLatticeRealization.explicit_bounds_computable_ackermann.1.2.2)
    theta_nondegeneracy_level_holds scaled_growth_parameter_pos (fun _ _ hM hd => constant_functions_rational hM hd)
    PeriodLatticeRealization.torsion_field_instance_holds PeriodLatticeRealization.exists_local_theta_linear_combination
    PeriodLatticeRealization.theta_ratio_representation PeriodLatticeRealization.exists_point_in_open_near (by norm_num)
    (fun g n => AckermannBounds3.explicit_depth_le_ack_of_six_le (by norm_num) g n)
    (fun g n M d => AckermannBounds3.explicit_height_error_le_ack_of_sixteen_le (by norm_num) g n M d)
    (fun g => hN.2.2.2.2.2 10 _ _ _ _ (by norm_num) hD hR hTenBound g)
    (fun g => (hFourBound g).trans (ackBound_mono_level (by norm_num) g))
    (fun g => (hR g).trans (ackBound_mono_level (by norm_num) g))
    (fun g M => (hAckSpec.2.2.2 g M).trans (ack_mono_left _ (by norm_num)))
    (fun g M => (hP g M).trans (ackBound_mono_level (by norm_num) _))
    (fun g M => (hN.2.2.2.2.1 g M).trans ?_), exists_regular_model_finite_height, regular_model_height_independent⟩
  gcongr
  exact_mod_cast ackBound_mono_level (by norm_num) _

theorem faltings_height_bounds_ackermann :
    (FaltingsHeightBounds.HeightUpperBound2 fun g n d => ack 40 (g + n + d + 5)) ∧ existsRegularModelFiniteHeight ∧
      regularModelHeightIndependent :=
  height_bounds_of_inputs theta_level_bound_le_ack scaled_growth_le_ackermann counting_bound_le_ack

end ArithmeticCore.AbelianHeights2
