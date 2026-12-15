/- Reading edition
Proves that the number field constant is at least one and that the height assigned to the
curve input data is nonnegative.
-/

import P.NumberFields.C.CurveHeightAndGoodReductionStatements
import P.NumberFields.N.NumberFieldHeightRecursionProperties

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Polynomial ArithmeticCore.D

variable {F : Type} [Field F] [NumberField F]

theorem one_le_field_constant2 : 1 ≤ fieldConstant2 F := by
  have hd : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hl := Real.log_nonneg hd
  have hr := log_root_discriminant_nonneg F
  unfold fieldConstant2
  nlinarith

theorem curve_data_height_nonneg (G : (BinaryPolynomial F)[X]) (α β : F) (lam : BinaryPolynomial F) : 0 ≤ inputHeight G α β lam := by
  have h₀ : ∀ x : F, 0 ≤ StatementData.ht x := fun x => by
    unfold StatementData.ht
    exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have h₁ : ∀ P : BinaryPolynomial F, 0 ≤ multivariateCoeffHeightSum P := fun P => by
    unfold multivariateCoeffHeightSum
    exact Finset.sum_nonneg fun _ _ => h₀ _
  have h₂ : 0 ≤ nestedCoeffHeightSum G := by
    unfold nestedCoeffHeightSum
    exact Finset.sum_nonneg fun _ _ => h₁ _
  unfold inputHeight
  linarith [h₀ α, h₀ β, h₁ lam]

end ArithmeticCore.NumberFields
