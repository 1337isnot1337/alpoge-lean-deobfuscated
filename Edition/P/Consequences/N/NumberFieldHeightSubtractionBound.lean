/- Reading edition
Derives the normalized height bound ht(x − y) ≤ ht(x) + ht(y) + log 2 from the logarithmic
height inequality over a number field.
-/

module
public import P.Consequences.H.HeightBoundsAndRationalDistanceReductions

@[expose] public section

namespace ArithmeticResults

open NumberField Height Module StatementData

theorem height_sub_le2 : HeightSubBound := by
  intro F _ _ x y
  have hd : (0 : ℝ) < finrank ℚ F := mod_cast Module.finrank_pos
  have hsub := logHeight₁_sub_le x y
  rw [totalWeight_eq_finrank] at hsub
  calc ht (x - y)
    _ ≤ (finrank ℚ F * Real.log 2 + logHeight₁ x + logHeight₁ y) / finrank ℚ F := by
        unfold ht; gcongr
    _ = ht x + ht y + Real.log 2 := by
        unfold ht; field_simp; ring

end ArithmeticResults
