/- Reading edition
Proves computability of arithmetic encoding bounds by combining bounded integer list
enumeration, factorial estimates, theta pigeonhole sums, and explicit presentation
formulas.
-/

import P.Periods.U.UniformArithmeticBoundDefinitions

namespace PeriodLatticeRealization.Witnesses

open FieldOfDefinitionBounds Independence4 WeilHeight
open private computable_combinedBound2 from P.Periods.C.ComputableEndomorphismIdempotentBound

attribute [local irreducible] Computable

attribute [local fun_prop] computable_selfPowerBound degree_discriminant_bound_computable computable_coordinate_bound
  computable_scaled_idempotent_bound computable_auxiliary_coordinate_bound computable_required_period_level computable_combinedBound2

@[fun_prop] theorem computable_logNumeratorSupport : Computable boundedListsTotalLength :=
  AbelianVarietyArithmetic.tailComplementSum.list_nat_sum (AbelianVarietyArithmetic.tailComplementSum.map computable_height_coefficient_lists (AbelianVarietyArithmetic.tailComplementSum.list_length2 .snd))

@[fun_prop] theorem computable_trace_generation_bound : Computable traceGenerationBound := by
  unfold traceGenerationBound
  fun_prop

@[fun_prop] theorem computable_level_32_degree_bound : Computable levelThirtyTwoDegreeBound := by
  unfold levelThirtyTwoDegreeBound
  fun_prop

@[fun_prop] theorem computable_torsionFieldDegreeBound : Computable torsionFieldDegreeBound := by
  unfold torsionFieldDegreeBound
  fun_prop

@[fun_prop] theorem computable_sum_of_factorial_bounds : Computable sumOfFactorialBounds := by
  unfold sumOfFactorialBounds
  fun_prop

@[fun_prop] theorem computable_factorialBound : Computable factorialBound3 := by
  unfold factorialBound3
  fun_prop

@[fun_prop] theorem computable_factorial_product_bound : Computable combinedFactorialProductBound := by
  unfold combinedFactorialProductBound
  fun_prop

@[fun_prop] theorem computable_curve_point_count_bound : Computable powerTowerBound := by
  unfold powerTowerBound
  fun_prop

@[fun_prop] theorem computable_cutoff_at : Computable heightBound15 := by
  unfold heightBound15
  fun_prop

@[fun_prop] theorem computable_thetaLocusComplexityBound : Computable thetaLocusComplexityBound := by
  unfold thetaLocusComplexityBound
  fun_prop

@[fun_prop] theorem computable_factorial_exp_parameter : Computable galoisDegreeBound := by
  unfold galoisDegreeBound
  fun_prop

@[fun_prop] theorem computable_factorial_exp_bound : Computable factorialExponentialBound := by
  unfold factorialExponentialBound
  fun_prop

@[fun_prop] theorem computable_support_power_count : Computable supportPowerCountBound := by
  unfold supportPowerCountBound
  fun_prop

variable {α : Type} [Primcodable α] {b n S k : α → ℕ} (hb : Computable b) (hS : Computable S)
include hb hS

@[fun_prop] theorem computable_degree_tower_height : Computable fun a => torsionLevelBound (b a) (S a) := by
  unfold torsionLevelBound
  fun_prop

@[fun_prop] theorem computable_torsion_level_factor : Computable fun a => relationDegree2 (b a) (S a) := by
  unfold relationDegree2
  fun_prop

@[fun_prop] theorem computable_presentation_power_bound : Computable fun a => nestedBound3 (b a) (S a) := by
  unfold nestedBound3
  fun_prop

@[fun_prop] theorem computable_presentation_torsion_level : Computable fun a => presentationTorsionLevel (b a) (S a) := by
  unfold presentationTorsionLevel
  fun_prop

@[fun_prop] theorem computable_dim_adjusted_factorial : Computable fun a => dimensionAdjustedFactorialBound (b a) (S a) := by
  unfold dimensionAdjustedFactorialBound levelSixteenFactorialBound
  fun_prop

@[fun_prop] theorem computable_discriminant_point_count (hk : Computable k) : Computable fun a => compositeThetaBound (b a) (S a) (k a) := by
  unfold compositeThetaBound adjustedCurvePointCountBound
  fun_prop

@[fun_prop] theorem computable_theta_height_pigeonhole (hk : Computable k) : Computable fun a => thetaHeightPigeonholeBound (b a) (S a) (k a) := by
  simp only [thetaHeightPigeonholeBound, ← boundedListsTotalLength.eq_1]
  fun_prop

@[fun_prop] theorem computable_theta_pigeonhole_sum (hk : Computable k) :
    Computable fun a => thetaPigeonholeSumBound (b a) (S a) (k a) := by
  have s : ∀ m (f : ℕ → ℕ), ∑ g ∈ .range m, f g = ((List.range m).map f).sum := fun _ _ => rfl
  simp only [thetaPigeonholeSumBound, s]
  fun_prop

variable (hn : Computable n)
include hn

@[fun_prop] theorem computable_height_support_encoding : Computable fun a => searchBound (b a) (n a) (S a) := by
  simp only [searchBound]
  fun_prop

@[fun_prop] theorem computable_bound5 (hk : Computable k) :
    Computable fun a => degreeHeightBound2 (b a) (n a) (k a) (S a) := by
  unfold degreeHeightBound2
  fun_prop

@[fun_prop] theorem computable_presentation_input_bound (hk : Computable k) :
    Computable fun a => enumerationBound2 (b a) (n a) (S a) (k a) := by
  have u : Computable fun B => B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + heightBound15 B := by fun_prop
  have v : Computable fun x : ℕ × ℕ => x.2 + 3 ^ (selfPowerBound x.2 * (x.1 * x.1.factorial + x.1 + 1)) := by fun_prop
  have d : Computable fun a => (((16 * k a) ^ 2) ^ (2 * b a)).factorial * b a + (16 * k a) ^ 2 := by fun_prop
  have w : Computable fun a => compositeThetaBound (b a) (S a) (k a) + (b a + b a + 1 + k a) := by fun_prop
  simpa only [enumerationBound2] using u.comp (AbelianVarietyArithmetic.tailComplementSum.add (AbelianVarietyArithmetic.tailComplementSum.add (v.comp (hn.pair d))
    (v.comp (hn.pair (computable_torsionFieldDegreeBound.comp (AbelianVarietyArithmetic.tailComplementSum.add hb hk))))) w)

theorem computable_projective_presentation : Computable fun a => projectivePresentationBound (b a) (n a) (S a) := by
  unfold projectivePresentationBound
  fun_prop

theorem computable_presentation_coeff_bound : Computable fun a => presentationCoefficientBound (b a) (n a) (S a) := by
  have k := AbelianVarietyArithmetic.tailComplementSum.factorial2 (computable_dim_adjusted_factorial hb hS)
  have l := computable_presentation_torsion_level hb k
  have B := computable_presentation_input_bound hb hS hn l
  have D := AbelianVarietyArithmetic.tailComplementSum.add (AbelianVarietyArithmetic.tailComplementSum.add (computable_bound5 hb B hn k)
    (AbelianVarietyArithmetic.tailComplementSum.mul (AbelianVarietyArithmetic.tailComplementSum.mul hn B) (AbelianVarietyArithmetic.tailComplementSum.mul (.const 2) (AbelianVarietyArithmetic.tailComplementSum.pow l (.const 2))))) B
  have u : Computable fun H => (H * H) ^ H * 2 ^ H * H ^ H + H := by fun_prop
  simpa only [presentationCoefficientBound] using
    AbelianVarietyArithmetic.tailComplementSum.add (u.comp (AbelianVarietyArithmetic.tailComplementSum.pow (.const 3) (AbelianVarietyArithmetic.tailComplementSum.mul D D))) (AbelianVarietyArithmetic.tailComplementSum.add (AbelianVarietyArithmetic.tailComplementSum.add k D) D)

theorem computable_combined_encoding_count : Computable fun a => combinedEncodingCountBound (b a) (n a) (S a) := by
  unfold combinedEncodingCountBound
  fun_prop

end PeriodLatticeRealization.Witnesses
