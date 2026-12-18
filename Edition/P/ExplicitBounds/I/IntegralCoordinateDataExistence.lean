/- Reading edition
Combines a small integral generator, a bounded monic polynomial and a common denominator
with coordinate estimates to construct integral coordinate data for every number field.
-/

import P.ExplicitBounds.I.IntegralCoordinateTransferDefinitions
import P.ExplicitBounds.S.SmallIntegralPrimitiveElement
import P.ExplicitBounds.B.BoundedPowerCoordinateDenominator
import P.ExplicitBounds.P.PowerBasisCoordinateHeight

section

noncomputable section

namespace ArithBounds.IntegralCoordinateTransfer

open NumberField

private theorem lD_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  unfold ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant
  linarith [Real.log_nonneg h]

private theorem four_mul_cube_le_coordinate_factor (d : ℕ) :
    4 * ((d : ℝ) + 1) ^ 3 ≤ coordinateHeightFactor d := by
  unfold coordinateHeightFactor
  push_cast
  nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ d + 1) 3]

private theorem two_mul_succ_le_coordinate_factor (d : ℕ) :
    2 * ((d : ℝ) + 1) ≤ coordinateHeightFactor d := by
  unfold coordinateHeightFactor
  push_cast
  have h : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith [d.cast_nonneg (α := ℝ)])
    (by norm_num)
  linarith

theorem exists_integral_coordinate_data (F : Type) [Field F] [NumberField F] (d : ℕ)
    (hd : Module.finrank ℚ F = d) :
    ∃ (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)),
      IntegralCoordinateData F d θ f Δ co := by
  obtain ⟨θ, hThetaGen, hθ⟩ := exists_small_integral_generator F d hd
  obtain ⟨f, hMonic, hfd, hfRoot, hind, hf⟩ := exists_bounded_monic_annihilator F d θ hd hThetaGen hθ
  obtain ⟨Δ, hΔ, hBezout, hDeltaHeight, hCoord⟩ :=
    exists_bounded_bezout_denominator F d θ f hd hMonic hfd hfRoot hind hθ
  choose c hc using hCoord
  have hcAdd (x y : 𝓞 F) : c (x + y) = c x + c y :=
    hind.fintypeLinearCombination_injective <| by
      simp only [Fintype.linearCombination_apply, Pi.add_apply, add_smul,
        Finset.sum_add_distrib, ← hc, mul_add]
  have hL := lD_nonneg F
  refine ⟨θ, f, Δ, AddMonoidHom.mk' c hcAdd,
    { finrank_eq := hd
      monic := hMonic
      natDegree_eq := hfd
      aeval_eq_zero := hfRoot
      linearIndependent := hind
      bezout := hBezout
      ne_zero := hΔ
      deltaHeight := hDeltaHeight.trans <|
        mul_le_mul_of_nonneg_right (four_mul_cube_le_coordinate_factor d) hL
      coeffHeightBound := hf
      generatorLogHouseBound := hθ.trans <|
        mul_le_mul_of_nonneg_right (two_mul_succ_le_coordinate_factor d) hL
      mul_eq_sum_proj_mul := hc
      power_basis_coordinate_height_le := fun x a =>
        power_basis_coordinate_height_le F d θ f Δ hd hMonic hfd hfRoot hind hθ hΔ hDeltaHeight x (c x) (hc x) a }⟩

end ArithBounds.IntegralCoordinateTransfer
