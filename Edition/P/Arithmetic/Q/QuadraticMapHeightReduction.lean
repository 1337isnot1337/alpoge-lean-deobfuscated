/- Reading edition
Derives the quadratic map height estimate from elementary height identities using an
intermediate bound for the transformation y ↦ 1 − 2/(y + 1).
-/

import P.Arithmetic.A.AbcHeightStatementsAndReductions

namespace ArithmeticCore.F
open NumberField

theorem ht_one_sub_two_div_add_one_le (hL : DegreeEstimates) (F : Type) [Field F] [NumberField F] (y : F) :
    StatementData.ht (-(-(2 * (y + 1)⁻¹) + 1)) ≤ StatementData.ht y + 3 * Real.log 2 := by
  have A := (hL F y).1
  have B := (hL F (y + 1)).2.2.1
  have C := (hL F (y + 1)⁻¹).2.1
  have D := (hL F (2 * (y + 1)⁻¹)).2.2.2.2
  have E := (hL F (-(2 * (y + 1)⁻¹))).1
  have G := (hL F (-(2 * (y + 1)⁻¹) + 1)).2.2.2.2
  linarith

theorem quad_height_reduction : QuadHeightReduction := by
  intro hL F _ _ X hX
  have hX1 : X + 1 ≠ 0 := fun h => hX (eq_neg_of_add_eq_zero_left h)
  have hXAux15 : 1 + X ≠ 0 := by rw [add_comm]; exact hX1
  have hlt : 7 * Real.log 2 < 5 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  obtain ⟨Y, hYBound7⟩ : ∃ Y : F, Y = -(-(2 * (X + 1)⁻¹) + 1) := ⟨_, rfl⟩
  have hY : StatementData.ht Y ≤ StatementData.ht X + 3 * Real.log 2 := hYBound7 ▸ ht_one_sub_two_div_add_one_le hL F X
  have hSectionsMap : energy X = -(Y ^ 2) + 1 := by
    rw [hYBound7]; simp only [energy]; field_simp; ring
  have hYAux : Y ^ 2 = -(energy X) + 1 := by rw [hSectionsMap]; ring
  have hYBound : Y + 1 = 2 * (X + 1)⁻¹ := by rw [hYBound7]; ring
  have hXY : -(-(2 * (Y + 1)⁻¹) + 1) = X := by
    rw [hYBound]; field_simp; ring
  have hSizeBound2 : StatementData.ht X ≤ StatementData.ht Y + 3 * Real.log 2 := hXY ▸ ht_one_sub_two_div_add_one_le hL F Y
  have S := (hL F Y).2.2.2.1
  have hNeg := (hL F (-(Y ^ 2))).1
  have hSq2 := (hL F (Y ^ 2)).2.2.2.2
  have halfSupportIntegral := (hL F (-(energy X))).1
  have hTransformEq := (hL F (energy X)).2.2.2.2
  rw [← hSectionsMap] at hNeg
  rw [← hYAux] at halfSupportIntegral
  constructor <;> linarith

end ArithmeticCore.F
