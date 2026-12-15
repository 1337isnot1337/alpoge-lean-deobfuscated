/- Reading edition
Defines normalized reciprocal x-coordinates of point multiples and derives a rational
recurrence from the coordinates of a sum and a difference.
-/

import Mathlib
import P.AdditionalResults.L.LegendreSubgroupDifferentialSystem
import P.AdditionalResults.L.LegendreCurveIsogenyStatements
import P.AdditionalResults.L.LegendrePointCoordinateIdentities

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace CyclicIsogenyBounds.C.Rho

open Polynomial WeierstrassCurve.Affine

noncomputable section

variable {SampleDomain : Type} [Field SampleDomain] [DecidableEq SampleDomain]

def fixedGradeFactor (e w r : SampleDomain) : SampleDomain := (2 * (1 + e * r) * (r + 1) + 4 * w * r) / (1 - e * r) ^ 2

def rho2 {l : SampleDomain} (T : (CellSide l).toAffine.Point) (j : ℕ) : SampleDomain := xc T * (xc (j • T))⁻¹

theorem rho_zero_eq_double_sum {l : SampleDomain} (T : (CellSide l).toAffine.Point) : rho2 T 0 = 0 := by
  simp [rho2, LegendreCoordinates.point_x_zero]

theorem rho_one {l : SampleDomain} (T : (CellSide l).toAffine.Point) (h : xc T ≠ 0) : rho2 T 1 = 1 := by
  simp [rho2, h]

theorem rho_eq_zero_of_nsmul_eq_zero {l : SampleDomain} (T : (CellSide l).toAffine.Point) (j : ℕ) (h : j • T = 0) :
    rho2 T j = 0 := by
  simp [rho2, h, LegendreCoordinates.point_x_zero]

theorem normalized_reciprocal_add_sub [CharZero SampleDomain] (l : SampleDomain) (hl : l ≠ 0) (hLamBound2 : l ≠ 1) (S T : (CellSide l).toAffine.Point)
    (hT : T ≠ 0) (hxScale : xc T ≠ 0) (hS : S ≠ 0 → xc S ≠ 0) (hNonzero : xc S * xc T ≠ l) :
    (S + T ≠ 0 → xc (S + T) ≠ 0) ∧
      xc T * (xc (S + T))⁻¹ + xc T * (xc (S - T))⁻¹ =
        fixedGradeFactor (l * (xc T)⁻¹ ^ 2) (alpha_vanishes_on_grade_two l * (xc T)⁻¹) (xc T * (xc S)⁻¹) := by
  by_cases hS0 : S = 0
  · subst hS0
    simp only [zero_add, zero_sub, LegendreCoordinates.point_x_neg2, LegendreCoordinates.point_x_zero, inv_zero, mul_zero]
    refine ⟨fun _ => hxScale, ?_⟩
    rw [mul_inv_cancel₀ hxScale]
    unfold fixedGradeFactor
    norm_num
  · have hxS := hS hS0
    obtain ⟨h1, -, hp⟩ := reciprocal_add_sub_factorization SampleDomain l hl hLamBound2 S T hS0 hT hNonzero
    refine ⟨h1, ?_⟩
    have hne' : xc S * xc T - l ≠ 0 := sub_ne_zero.mpr hNonzero
    have hc : (xc S * xc T - l) ^ 2 ≠ 0 := pow_ne_zero 2 hne'
    have hsum : (xc S * xc T - l) ^ 2 * ((xc (S + T))⁻¹ + (xc (S - T))⁻¹) =
        2 * (xc S + xc T) * (xc S * xc T + l) + 4 * alpha_vanishes_on_grade_two l * xc S * xc T := by
      have h := congrArg (fun p => Polynomial.coeff p 1) hp
      rw [LegendreCoordinates.normalize_to_quadric] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X_one, Polynomial.coeff_C] at h
      norm_num at h
      first | linear_combination h | linear_combination -h
    have hr : (xc (S + T))⁻¹ + (xc (S - T))⁻¹ =
        (2 * (xc S + xc T) * (xc S * xc T + l) + 4 * alpha_vanishes_on_grade_two l * xc S * xc T) /
          (xc S * xc T - l) ^ 2 := by
      rw [eq_div_iff hc]; linear_combination hsum
    rw [← mul_add, hr]
    have key : 1 - l * (xc T)⁻¹ ^ 2 * (xc T * (xc S)⁻¹) = (xc S * xc T - l) / (xc S * xc T) := by
      field_simp
      try ring
    unfold fixedGradeFactor
    rw [key]
    field_simp
    try ring

end

end CyclicIsogenyBounds.C.Rho
