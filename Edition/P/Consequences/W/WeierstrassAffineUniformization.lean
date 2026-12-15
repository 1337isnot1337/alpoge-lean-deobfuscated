/- Reading edition
Combines the Weierstrass ℘ fiber description and lattice nonvanishing hypotheses to obtain
affine coordinates satisfying the curve equation and representing every affine point.
-/

module

public import P.Consequences.W.WeierstrassPeriodsAndTorsionProducts

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve

private theorem two_cubic_sub_b2_div_twelve (W : WeierstrassCurve ℂ) (X : ℂ) :
    importedTwoCubic W (X - W.b₂ / 12) = 4 * X ^ 3 - W.c₄ / 12 * X - W.c₆ / 216 := by
  simp only [importedTwoCubic, c₄, c₆]
  ring

private theorem affine_equation_iff_square_eq_cubic (W : WeierstrassCurve ℂ) (x y : ℂ) :
    W.toAffine.Equation x y ↔ (2 * y + W.a₁ * x + W.a₃) ^ 2 = importedTwoCubic W x := by
  rw [Affine.equation_iff]
  simp only [importedTwoCubic, b₂, b₄, b₆]
  constructor <;> intro h
  · linear_combination 4 * h
  · linear_combination h / 4

private theorem lattice_discriminant_eq_curve {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : IsCompatiblePeriodPair W L) : latticeDiscriminant2 L = W.Δ := by
  rw [latticeDiscriminant2, hL.1, hL.2]
  linear_combination -W.c_relation / 1728

private theorem deriv_p_sq_eq_two_cubic {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : IsCompatiblePeriodPair W L) {z : ℂ} (hz : z ∉ L.lattice) :
    L.derivWeierstrassP z ^ 2 = importedTwoCubic W (uniformizationX W L z) := by
  rw [L.derivWeierstrassP_sq z hz, uniformizationX, two_cubic_sub_b2_div_twelve, hL.1, hL.2]

private theorem uniformization_linear_eq_deriv_p (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) :
    2 * uniformizationY W L z + W.a₁ * uniformizationX W L z + W.a₃ = L.derivWeierstrassP z := by
  rw [uniformizationY]
  ring

theorem affine_coordinates_of_fibres_and_zeros : FibresAndZerosToAffineCoordinates := by
  intro hF hH W L hL
  have hΔ : W.Δ ≠ 0 := lattice_discriminant_eq_curve hL ▸ (hH L).1
  refine ⟨fun z hz ↦ ?_, fun x y h ↦ ?_⟩
  · rw [← Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ, affine_equation_iff_square_eq_cubic,
      uniformization_linear_eq_deriv_p, deriv_p_sq_eq_two_cubic hL hz]
  obtain ⟨z, hz, hzx⟩ := (hF L).1 (x + W.b₂ / 12)
  have hx : uniformizationX W L z = x := by
    rw [uniformizationX, hzx]
    ring
  have hsq : L.derivWeierstrassP z ^ 2 = (2 * y + W.a₁ * x + W.a₃) ^ 2 := by
    rw [deriv_p_sq_eq_two_cubic hL hz, hx, (affine_equation_iff_square_eq_cubic W x y).1 h]
  obtain hz' | hz' := sq_eq_sq_iff_eq_or_eq_neg.1 hsq
  · refine ⟨z, hz, hx, ?_⟩
    rw [uniformizationY, hx, hz']
    ring
  · have hnx : uniformizationX W L (-z) = x := by rw [uniformizationX, L.weierstrassP_neg, ← uniformizationX, hx]
    refine ⟨-z, by rwa [neg_mem_iff], hnx, ?_⟩
    rw [uniformizationY, hnx, L.derivWeierstrassP_neg, hz']
    ring

end ArithmeticResults
