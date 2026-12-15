/- Reading edition
Combines addition formulas for the Weierstrass function and its derivative to derive
coordinate addition when the two uniformizing parameters give distinct x-coordinates.
-/

module

public import P.Consequences.W.WeierstrassPeriodsAndTorsionProducts

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve

theorem coordinate_addition_of_wp_formulas : AdditionFormulasToCoordinateAddition := by
  intro hP hD W L z w hz hw hNonzero
  have hx : uniformizationX W L z ≠ uniformizationX W L w := by simpa [uniformizationX] using hNonzero
  have hsub : L.weierstrassP z - L.weierstrassP w ≠ 0 := sub_ne_zero.2 hNonzero
  have hFactor : W.toAffine.slope (uniformizationX W L z) (uniformizationX W L w) (uniformizationY W L z)
      (uniformizationY W L w) = (weierstrassSecantSlope L z w - W.a₁) / 2 := by
    have hdx : uniformizationX W L z - uniformizationX W L w = L.weierstrassP z - L.weierstrassP w := by
      simp only [uniformizationX]
      ring
    have hdy : uniformizationY W L z - uniformizationY W L w = (L.derivWeierstrassP z - L.derivWeierstrassP w -
        W.a₁ * (L.weierstrassP z - L.weierstrassP w)) / 2 := by
      simp only [uniformizationY, uniformizationX]
      ring
    rw [Affine.slope_of_X_ne hx, weierstrassSecantSlope, hdx, hdy]
    field_simp
  rw [hFactor]
  constructor
  · simp only [uniformizationX, Affine.addX, hP L z w hz hw hNonzero, b₂]
    ring
  · simp only [uniformizationX, uniformizationY, Affine.addY, Affine.negY, Affine.negAddY, Affine.addX,
      hD L z w hz hw hNonzero, hP L z w hz hw hNonzero, b₂]
    ring

end ArithmeticResults
