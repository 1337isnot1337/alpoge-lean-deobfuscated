/- Reading edition
Proves that the determinant of patch coordinate rows indexed by targets equals the image
of the corresponding minor, for positive dimension.
-/

module
public import P.AbelianHeights.M.MinorRatioStatements
public import P.AbelianHeights.M.MinorAdjugateIdentities

public section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem

open Matrix ArithmeticCore.VarietyChartAndMorphismExistence LogChartPatching atlasDataExists

public theorem patch_minor_det_eq_image : MinorRatioDetIdentity := by
  intro R K _ _ _ g F B _ _ _ π hg I
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  obtain ⟨v, hBase⟩ := π.minorUnit
  have hX : (Matrix.of fun i a => minorRatio2 π id (I i) a) =
      (Matrix.of fun b i => π.polynomial2.minor (Function.update π.base b (I i))).transpose *
        Matrix.diagonal fun a => Ring.inverse (π.lossWeight a) := by
    ext i a
    simp [minorRatio2, Matrix.mul_diagonal, π.minorEq]
  have hInjective := (minorIdentities_holds _ _ _ _ _ _ π.polynomial2 π.injective).2.2.2 I π.base
  rw [← hBase] at hInjective
  have hw : ∏ a, Ring.inverse (π.lossWeight a) = (↑v⁻¹ : B) ^ n := by
    rw [Fin.prod_univ_succ]
    simp [PolynomialFrameModel.lossWeight, firstOrScalar, ← hBase, Ring.inverse_unit]
  rw [hX, det_mul, det_transpose, det_diagonal, hw, ← π.minorEq]
  have hC : (Matrix.of fun b i => π.polynomial2.minor (Function.update π.base b (I i))).det =
      (v : B) ^ n * π.polynomial2.minor I := by
    rw [← v.isUnit.mul_left_inj, hInjective]
    ring
  rw [hC, mul_right_comm, ← mul_pow, Units.mul_inv, one_pow, one_mul]

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
