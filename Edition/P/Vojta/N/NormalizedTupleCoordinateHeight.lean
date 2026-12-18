/- Reading edition
Bounds the logarithmic height of the pair formed by one coordinate and one by
the height of the full tuple, whose first coordinate is one, by selecting the
corresponding two entries.
-/

module
public import P.Vojta.P.PolynomialRelationsAndTowerHeights

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.SmallHeight
open NumberField Height

theorem coordinate_log_height_le_tuple : HeightProductStatement := by
  intro F _ _ M y hy i
  have e : (![y i, 1] : Fin 2 → F) = y ∘ ![i, 0] := by
    funext k
    fin_cases k <;> simp [hy]
  rw [logHeight₁_eq_logHeight, e]
  exact logHeight_comp_le _ y

end ArithmeticCore.V.SmallHeight
