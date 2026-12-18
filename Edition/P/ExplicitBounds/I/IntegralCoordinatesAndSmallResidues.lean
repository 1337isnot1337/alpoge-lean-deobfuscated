/- Reading edition
Constructs integral coordinate data for number fields and finds representatives modulo
nonzero integers with logarithmic house bounded in terms of the modulus and discriminant.
-/

import P.ExplicitBounds.L.LogHouseAndIdealBounds
import P.ExplicitBounds.P.PowerBasisCoordinateHeight
import P.ExplicitBounds.B.BoundedPowerCoordinateDenominator
import P.ExplicitBounds.S.SmallIntegralPrimitiveElement
import P.ExplicitBounds.I.IntegralCoordinateDataExistence

noncomputable section

namespace ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds

open NumberField Module
open IntegralCoordinateTransfer (coordinateHeightFactor IntegralCoordinateData exists_integral_coordinate_data)

theorem exists_integral_coordinate_data2 (F : Type) [Field F] [NumberField F] (d : ℕ) (hd : finrank ℚ F = d) :
    ∃ (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)),
      IntegralCoordinateData F d θ f Δ co :=
  exists_integral_coordinate_data F d hd

theorem exists_small_residue_representative2 (d : ℕ) : ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F = d → ∀ (x : 𝓞 F) (m : ℤ), m ≠ 0 →
      ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ ArithmeticCore.HeightElimination.logHouse y ≤ ArithmeticCore.integerLogHeight m + C * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F := by
  refine ⟨2 * d * coordinateHeightFactor d + d, fun F _ _ hd x m hm => ?_⟩
  obtain ⟨θ, _, Δ, co, hT⟩ := exists_integral_coordinate_data2 F d hd
  have hθ : ArithmeticCore.HeightElimination.logHouse θ ≤ coordinateHeightFactor d * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F :=
      hT.generatorLogHouseBound
  have hNeZero : Δ * m ≠ 0 := mul_ne_zero hT.ne_zero hm
  set z : 𝓞 F := ∑ a : Fin d, (co x a / (Δ * m)) • θ ^ (a : ℕ)
  refine ⟨x - m * z, ⟨z, by ring⟩, ?_⟩
  have key : (x - m * z) * Δ = ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) := by
    simp_rw [Int.emod_def, sub_smul, Finset.sum_sub_distrib, ← hT.mul_eq_sum_proj_mul x]
    simp only [z, sub_mul, Finset.mul_sum, Finset.sum_mul, zsmul_eq_mul, Int.cast_mul]
    rw [mul_comm x]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => by ring)
  have hLogHouseBound : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      ArithmeticCore.HeightElimination.logHouse ((co x a % (Δ * m)) • θ ^ (a : ℕ)) ≤ ArithmeticCore.integerLogHeight Δ + ArithmeticCore.integerLogHeight m + d * ArithmeticCore.HeightElimination.logHouse θ := by
    intro a _
    have hr : ArithmeticCore.integerLogHeight (co x a % (Δ * m)) ≤ ArithmeticCore.integerLogHeight (Δ * m) := by
      refine integer_log_height_mono_of_abs_le ?_
      rw [abs_of_nonneg (by exact_mod_cast Int.emod_nonneg _ hNeZero)]
      exact_mod_cast (Int.emod_lt _ hNeZero).le
    have hMulLe : (a : ℝ) * ArithmeticCore.HeightElimination.logHouse θ ≤ d * ArithmeticCore.HeightElimination.logHouse θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (log_house_nonneg4 θ)
    linarith [log_house_int_smul_le (co x a % (Δ * m)) (θ ^ (a : ℕ)), integer_log_height_mul_le3 Δ m,
      ArithBounds.NumberFieldReduction2.logHouse_pow_le θ a]
  have hsum := log_house_sum_le_add_card _ _ (by positivity [integer_log_height_nonneg Δ, integer_log_height_nonneg m, log_house_nonneg4 θ]) hLogHouseBound
  rw [← key, Finset.card_univ, Fintype.card_fin] at hsum
  have hRem := ArithBounds.NumberFieldReduction2.logHouse_le_of_mul (x - (m : 𝓞 F) * z) (Δ : 𝓞 F)
    (Int.cast_ne_zero.mpr hT.ne_zero)
  rw [hd, ArithBounds.NumberFieldReduction2.logHouse_intCast] at hRem
  have hΔ : ArithmeticCore.integerLogHeight Δ ≤ coordinateHeightFactor d * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F :=
      hT.deltaHeight
  have hD : 1 ≤ ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F := one_le_log_discr_bound
  have hDNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith [integer_log_height_nonneg Δ, mul_le_mul_of_nonneg_left hΔ hDNonneg, mul_le_mul_of_nonneg_left hθ hDNonneg]

end ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds
