/- Reading edition
Combines a statement fixing the linear transformation in the theta transformation law with
an auxiliary input to show the squared multiplier at zero equals the determinant of the
automorphy factor.
-/

module
public import P.AbelianHeights.T.ThetaNullModularTransformation
import P.AbelianHeights.T.ThetaConstantNonvanishingByDuplication
import P.AbelianHeights.T.ThetaSeriesAnalyticExpansion
import P.AbelianHeights.T.ThetaFunctionNonvanishing
import P.AbelianHeights.S.SymplecticActionOnSiegelSpacePart2

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex Filter Topology

private lemma thetaSeries_zero_characteristic {g M : ℕ} (hM : 0 < M) (σ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) :
    thetaSeries M σ z ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : ThetaCharacteristic g M) =
      thetaWithComplexCharacteristic σ 0 0 z := by
  rw [theta_series_eq_complex_characteristic]
  have h0 : characteristicFraction M (fun _ : Fin g => (⟨0, hM⟩ : Fin M)) = 0 := by
    funext j; simp [characteristicFraction]
  simp only [h0]

theorem multiplier_square_eq_det (hL : thetaTransformMatrixDetermined)
    (hS : thetaSquareTransformation) : thetaMultiplierSquareDet := by
  intro g
  obtain ⟨K₁, hK₁, hL'⟩ := hL g
  obtain ⟨K₂, hK₂, hS'⟩ := hS g
  refine ⟨2 * K₁ * K₂, by positivity, fun M hM hKDvdM γ hγ hcong τ hτ A h hθ => ?_⟩
  obtain ⟨-, rfl⟩ := hL' M hM (dvd_trans ⟨2 * K₂, by ring⟩ hKDvdM) γ hγ hcong τ hτ A h hθ
  have hCongruence3 : IsCongruentToIdentity K₂ γ := fun i j =>
    dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_trans ⟨2 * K₁, by ring⟩ hKDvdM)) (hcong i j)
  have hTwoDvdM : 2 ∣ M := dvd_trans ⟨K₁ * K₂, by ring⟩ hKDvdM
  have hsq := hS' γ hγ hCongruence3 τ hτ
  have hτ' : sourceSiegel (siegelAction γ τ) := (symplectic_action_well_defined g γ hγ τ hτ).2.1
  set P := (siegelDenominator γ τ)⁻¹ᵀ with hP
  set d := (siegelDenominator γ τ).det with hd
  set E : (Fin g → ℂ) → ℂ := fun z => exp (2 * Real.pi * I * (z ⬝ᵥ
    ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ * P) *ᵥ z)) with hE
  set c₀ : ThetaCharacteristic g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) with hc₀
  have hSqRelZero : ∀ z, (h z ^ 2 - d * E z) * thetaWithComplexCharacteristic τ 0 0 z ^ 2 = 0 := by
    intro z
    have e := hθ z c₀
    rw [hc₀, thetaSeries_zero_characteristic, thetaSeries_zero_characteristic] at e
    have e2 := hsq z
    rw [e] at e2
    simp only [hE]
    linear_combination e2
  obtain ⟨c₁, hc₁⟩ := thetaConstant_nonvanishing g M hTwoDvdM hM τ hτ
  set Φ : (Fin g → ℂ) → ℂ := fun z => thetaSeries M (siegelAction γ τ) (P *ᵥ z) c₁ ^ 2 -
    d * E z * thetaSeries M τ z c₁ ^ 2 with hΦ
  have hPhiMulZero : ∀ z, Φ z * thetaWithComplexCharacteristic τ 0 0 z ^ 2 = 0 := by
    intro z
    simp only [hΦ]
    rw [hθ z c₁]
    linear_combination thetaSeries M τ z c₁ ^ 2 * hSqRelZero z
  have hPhiCont : Continuous Φ := by
    have h1 : Continuous fun w => thetaSeries M (siegelAction γ τ) w c₁ :=
      continuousOn_univ.mp (analyticOnNhd_theta_series2 g M _ hτ' c₁).continuousOn
    have h2 : Continuous fun w => thetaSeries M τ w c₁ :=
      continuousOn_univ.mp (analyticOnNhd_theta_series2 g M _ hτ c₁).continuousOn
    have h3 : Continuous E := by
      simp only [hE]
      exact Complex.continuous_exp.comp (continuous_const.mul
        (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)))
    exact ((h1.comp (continuous_const.matrix_mulVec continuous_id)).pow 2).sub
      ((continuous_const.mul h3).mul (h2.pow 2))
  have hThetaFreq : ∃ᶠ z in 𝓝 (0 : Fin g → ℂ), thetaWithComplexCharacteristic τ 0 0 z ≠ 0 := by
    by_contra hNonzero
    rw [Filter.not_frequently] at hNonzero
    have homogeneousEvaluation : (fun z => thetaSeries M τ z c₀) =ᶠ[𝓝 0] 0 :=
      hNonzero.mono fun z hz => by simpa [hc₀, thetaSeries_zero_characteristic] using hz
    have hEqOnZero := (analyticOnNhd_theta_series2 g M τ hτ c₀).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ 0) homogeneousEvaluation
    obtain ⟨z, hz⟩ := theta_not_identically_zero g M τ hτ c₀
    exact hz (hEqOnZero (Set.mem_univ z))
  have hPhiZero : Φ 0 = 0 := by
    by_contra hNonzero
    have homogeneousEvaluation : ∀ᶠ z in 𝓝 (0 : Fin g → ℂ), Φ z ≠ 0 := hPhiCont.continuousAt.eventually_ne hNonzero
    obtain ⟨z, hz₁, hz₂⟩ := (hThetaFreq.and_eventually homogeneousEvaluation).exists
    exact mul_ne_zero hz₂ (pow_ne_zero 2 hz₁) (hPhiMulZero z)
  have hEZero : E 0 = 1 := by simp [hE]
  have e1 := hθ 0 c₁
  rw [mulVec_zero] at e1
  simp only [hΦ, hEZero, mulVec_zero, mul_one] at hPhiZero
  have hThetaNeZero : thetaSeries M τ 0 c₁ ≠ 0 := hc₁
  have key : (h 0 ^ 2 - d) * thetaSeries M τ 0 c₁ ^ 2 = 0 := by
    linear_combination hPhiZero -
      (thetaSeries M (siegelAction γ τ) 0 c₁ + h 0 * thetaSeries M τ 0 c₁) * e1
  rcases mul_eq_zero.mp key with h' | h'
  · exact sub_eq_zero.mp h'
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h') hThetaNeZero

end ArithmeticCore.AbelianHeights2
