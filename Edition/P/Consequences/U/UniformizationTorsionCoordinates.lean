/- Reading edition
Uses complex uniformization to show that when nz lies in the lattice and z does not, the
point with coordinates ℘(z) and ℘′(z)/2 is killed by n.
-/

module
public import P.Consequences.E.EllipticTorsionHeightStatements

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.EllipticHeightBounds

open WeierstrassCurve

private lemma short_model_discriminant2 (g₂ g₃ : ℂ) :
    (shortWeierstrassModel (g₂ / 108) (g₃ / 216)).Δ = g₂ ^ 3 - 27 * g₃ ^ 2 := by
  simp only [shortWeierstrassModel, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private lemma short_curve_b_two_eq_zero (g₂ g₃ : ℂ) : (shortWeierstrassModel (g₂ / 108) (g₃ / 216)).b₂ = 0 := by
  simp [shortWeierstrassModel, WeierstrassCurve.b₂]

private lemma is_compatible_period_pair_short_model (Λ : PeriodPair) :
    IsCompatiblePeriodPair (shortWeierstrassModel (Λ.g₂ / 108) (Λ.g₃ / 216)) Λ := by
  constructor <;>
  · simp only [shortWeierstrassModel, WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    ring

private lemma wp_coordinates_short_curve_equation (Λ : PeriodPair) {z : ℂ} (hz : z ∉ Λ.lattice) :
    (shortWeierstrassModel (Λ.g₂ / 108) (Λ.g₃ / 216)).toAffine.Equation (Λ.weierstrassP z)
      (Λ.derivWeierstrassP z / 2) := by
  rw [Affine.equation_iff]
  have h := Λ.derivWeierstrassP_sq z hz
  simp only [shortWeierstrassModel]
  linear_combination h / 4

theorem wp_torsion_of_uniformization : TorsionFromUniformization := by
  intro hInput Λ z n hΔ hz hnz
  have hDeltaNe : (shortWeierstrassModel (Λ.g₂ / 108) (Λ.g₃ / 216)).Δ ≠ 0 := by rw [short_model_discriminant2]; exact hΔ
  have heq := wp_coordinates_short_curve_equation Λ hz
  have hns := (Affine.equation_iff_nonsingular_of_Δ_ne_zero hDeltaNe).mp heq
  refine ⟨hns, ?_⟩
  obtain ⟨φ, -, hPhiSpec, hx⟩ := hInput _ Λ (is_compatible_period_pair_short_model Λ)
  have hnφ : n • φ z = 0 := by
    rw [← map_nsmul, hPhiSpec, nsmul_eq_mul]
    exact hnz
  have hxz := hx z hz
  rw [short_curve_b_two_eq_zero, zero_div, sub_zero] at hxz
  cases hφ : φ z with
  | zero => exact absurd ((hPhiSpec z).1 hφ) hz
  | some x' y' h' =>
    rw [hφ] at hxz hnφ
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hxz
    subst hxz
    rcases Affine.Y_eq_of_X_eq heq h'.1 rfl with hy | hy
    · subst hy
      exact hnφ
    · have hP : (Affine.Point.some _ _ hns) = -Affine.Point.some _ _ h' := by
        simp only [Affine.Point.neg_some, hy]
      rw [hP, smul_neg, hnφ, neg_zero]

end ArithmeticResults.EllipticTorsionTheory.EllipticHeightBounds
