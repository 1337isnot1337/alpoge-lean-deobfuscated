/- Reading edition
Proves subadditivity of the logarithmic house under multiplication and bounds the
normalized logarithmic norm by the logarithmic house.
-/

import P.NumberFields.B.BinaryFormRadicalReductionStatementsPart2

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual
open NumberField ArithmeticCore.HeightElimination

variable {F : Type} [Field F] [NumberField F]

private theorem max_one_house_pos (x : F) : 0 < max 1 (house x) :=
  lt_max_of_lt_left one_pos

private theorem max_one_mul_le {u v : ℝ} (hWitness : 0 ≤ v) :
    max 1 (u * v) ≤ max 1 u * max 1 v :=
  max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) hWitness (zero_le_one.trans (le_max_left _ _)))

private theorem logHouse_mul_le (x y : 𝓞 F) : logHouse (x * y) ≤ logHouse x + logHouse y := by
  unfold logHouse
  rw [← Real.log_mul (max_one_house_pos _).ne' (max_one_house_pos _).ne']
  refine Real.log_le_log (max_one_house_pos _) ?_
  push_cast
  exact (max_le_max le_rfl (house_mul_le _ _)).trans
    (max_one_mul_le (house_nonneg _))

private theorem abs_norm_le_house_pow (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖Algebra.norm ℚ (x : F)‖ := by
    rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast]
  rw [hN]
  calc ‖Algebra.norm ℚ (x : F)‖ ≤ ‖σ x‖ * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        norm_norm_le_norm_mul_house_pow _ σ
    _ ≤ house (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        mul_le_mul_of_nonneg_right (norm_embedding_le_house _ σ) (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ Module.finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

private theorem logNorm_le_logHouse (x : 𝓞 F) : logNorm2 x ≤ logHouse x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold logNorm2 integerLogHeight logHouse
  rw [div_le_iff₀ hd]
  have hle : max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ max 1 (house (x : F)) ^ Module.finrank ℚ F :=
    max_le (one_le_pow₀ (le_max_left _ _))
      ((abs_norm_le_house_pow x).trans (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _))
  calc Real.log (max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)|)
      ≤ Real.log (max 1 (house (x : F)) ^ Module.finrank ℚ F) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) hle
    _ = Real.log (max 1 (house (x : F))) * Module.finrank ℚ F := by
        rw [Real.log_pow, mul_comm]

theorem log_house_product_and_norm_bounds : LogHouseProductAndNormBounds := fun _ _ _ x y => ⟨logHouse_mul_le x y, logNorm_le_logHouse x⟩

end ArithmeticCore.NumberFields.CoordDual
