/- Reading edition
Establishes positivity and the one-half upper bound for the level constant, then assembles
character transformation and uniqueness inputs into theta transformation statements at
levels four and twelve, plus an Ackermann bound package.
-/

import P.AbelianHeights.A.AckermannBoundStatementsPart2
import P.AbelianHeights.T.ThetaMultiplierSquareRoot


noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix FaltingsHeightBounds

theorem levelConstant_pos (g : ℕ) : 0 < siegelDomainConstant g := by
  unfold siegelDomainConstant reducedLowerConstant hermiteBound
  exact lt_min (by positivity) (by norm_num)

theorem levelConstant_le_half (g : ℕ) : siegelDomainConstant g ≤ 1 / 2 :=
  min_le_right _ _

theorem nonvanishing_reduction_level_of_large (h : nonvanishingForLargeLevel) :
    nonvanishingAtReductionLevel :=
  fun g M hM => h g _ (levelConstant_pos g) M hM

theorem theta_double_level_of_character (hS : thetaTransformWithCharacter)
    (hE : doubleLevelFromCharacterTransform) : thetaTransformDoubleLevel :=
  hE hS

theorem theta_transform_level_four (hS : thetaTransformWithCharacter)
    (hE : doubleLevelFromCharacterTransform) :
    ∀ g : ℕ, 0 < 4 ∧ ContinuousThetaTransformAtLevel g 2 4 :=
  fun g => ⟨by norm_num, hE hS g 2 le_rfl⟩

theorem theta_level_twelve_of_inputs (hL : matrixUniquenessFromInputs)
    (hV : squareRootFactorFromInputs) (hQ : thetaNullSquareFromInputs)
    (hN : multiplierSquareEqDet) (hInj : thetaEvenLevelEquivTranslate)
    (hnz : EvenLevelThetaNonvanishing) : thetaTransformLevelTwelve := by
  have hLResult := hL hInj hnz
  have hV4 := hV theta_multiplier_sq_eq_const_det transformation_factor_mul
    level_two_symplectic_generation upper_unipotent_theta_transform
    lower_unipotent_theta_transform block_diagonal_theta_multiplier_sq
  have hQResult := hQ theta_multiplier_sq_eq_const_det hV4
  intro g M hM hLogHeightDiv γ hγ hcong τ hτ A h hθ
  obtain ⟨hunit, rfl⟩ :=
    hLResult g M hM (dvd_trans (by norm_num : (6 : ℕ) ∣ 12) hLogHeightDiv) γ hγ hcong τ hτ A h hθ
  have h0 := hN hLResult hQResult g M hM hLogHeightDiv γ hγ hcong τ hτ _ h hθ
  rw [h0, det_transpose, det_nonsing_inv, Ring.inverse_eq_inv', mul_inv_cancel₀ hunit.ne_zero]

theorem theta_level_twelve_all_genus (hL : matrixUniquenessFromInputs)
    (hV : squareRootFactorFromInputs) (hQ : thetaNullSquareFromInputs)
    (hN : multiplierSquareEqDet) (hInj : thetaEvenLevelEquivTranslate)
    (hnz : EvenLevelThetaNonvanishing) : ∀ g : ℕ, 0 < 12 ∧ TransformDeterminantNormalized g 12 :=
  fun g => ⟨by norm_num, theta_level_twelve_of_inputs hL hV hQ hN hInj hnz g⟩

theorem ackermann_bounds_package_of_inputs (h4 : TowerPowLeAck) (hP : PowLeAckShift)
    (hD : ConstantLeThreePow) (hc : ConstantLowerBound) (hχ : CountBound)
    (hF : PolyCountBound) (hDataZ : FirstConstantAckBound)
    (hX : SecondConstantAckBound) (hIndexJ : ThirdConstantAckBound)
    (hS : LatticeConstantAckBound) (hb : FactorialAckDominance) (hPL : CombinedAckBoundReduction) :
    AckermannBoundsPackage :=
  ⟨hDataZ h4 hD hc, hX h4 hc hχ, hIndexJ h4 hc hF, hS, hb,
    hPL h4 hP (hDataZ h4 hD hc) (hX h4 hc hχ) (hIndexJ h4 hc hF)⟩

end ArithmeticCore.AbelianHeights2
