/- Reading edition
Checks coprimality of the auxiliary quartic and its derivative and establishes the
required reduction properties for X⁶ − 2 and quartic power substitutions.
-/

import P.GeometricBounds.H.HyperellipticHeightSharpnessAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.Algebra3

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open ArithmeticCore.MilnorWood2.Field ArithmeticCore.MilnorWood2.Genus2

namespace fixed_curve_reduction_properties

variable {κ : Type} [Field κ]

lemma map_auxiliary_quartic : quarticPolynomial2.map (Int.castRingHom κ) =
    25 * X ^ 4 + 127 * X ^ 3 + 240 * X ^ 2 + 200 * X + 62 := by
  simp [quarticPolynomial2]

lemma derivative_map_auxiliary_quartic : derivative (quarticPolynomial2.map (Int.castRingHom κ)) =
    100 * X ^ 3 + 381 * X ^ 2 + 480 * X + 200 := by
  rw [map_auxiliary_quartic]
  simp only [derivative_add, derivative_mul, derivative_X_pow, derivative_ofNat, derivative_X,
    Nat.cast_ofNat, C_ofNat]
  ring

lemma auxiliary_quartic_coprime_deriv (hSixNe2 : (6 : κ) ≠ 0) : IsCoprime (quarticPolynomial2.map (Int.castRingHom κ))
    (derivative (quarticPolynomial2.map (Int.castRingHom κ))) := by
  have h : C (6 : κ)⁻¹ * (6 : κ[X]) = 1 := by
    rw [← C_ofNat, ← C_mul, inv_mul_cancel₀ hSixNe2, C_1]
  refine ⟨C (6 : κ)⁻¹ * (10000 * X ^ 2 + 25400 * X + 15613),
    C (6 : κ)⁻¹ * (-2500 * X ^ 3 - 9525 * X ^ 2 - 11871 * X - 4840), ?_⟩
  rw [derivative_map_auxiliary_quartic, map_auxiliary_quartic]
  linear_combination h

lemma left_ne_zero_of_product_ne_zero {a b c : κ} (h : c ≠ 0) (e : c = a * b) : a ≠ 0 := by
  rintro rfl
  exact h (by rw [e, zero_mul])

lemma good_quartic_comp_x_pow_of_unit (r : ℕ) (hr : 0 < r) (h : (930 : κ) * r ≠ 0) :
    IsSplitEvenHyperellipticPolynomial (2 * r - 1) ((quarticPolynomial2.map (Int.castRingHom κ)).comp (X ^ r)) := by
  have hCastNeZero3 : (930 : κ) ≠ 0 := left_ne_zero_of_mul h
  have hr' : (r : κ) ≠ 0 := right_ne_zero_of_mul h
  have h2 : (2 : κ) ≠ 0 := left_ne_zero_of_product_ne_zero (b := 465) hCastNeZero3 (by norm_num)
  have h3 : (3 : κ) ≠ 0 := left_ne_zero_of_product_ne_zero (b := 310) hCastNeZero3 (by norm_num)
  have h5 : (5 : κ) ≠ 0 := left_ne_zero_of_product_ne_zero (b := 186) hCastNeZero3 (by norm_num)
  have h31 : (31 : κ) ≠ 0 := left_ne_zero_of_product_ne_zero (b := 30) hCastNeZero3 (by norm_num)
  have hSixNe2 : (6 : κ) ≠ 0 := by
    rw [show (6 : κ) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  have hSixtyTwoNeZero : (62 : κ) ≠ 0 := by
    rw [show (62 : κ) = 2 * 31 by norm_num]; exact mul_ne_zero h2 h31
  have hTwentyFiveNeZero : (25 : κ) ≠ 0 := by
    rw [show (25 : κ) = 5 * 5 by norm_num]; exact mul_ne_zero h5 h5
  have hMapNatDegree : (quarticPolynomial2.map (Int.castRingHom κ)).natDegree = 4 := by
    rw [map_auxiliary_quartic]; compute_degree!
  have hlead : (quarticPolynomial2.map (Int.castRingHom κ)).leadingCoeff = 25 := by
    rw [leadingCoeff, hMapNatDegree, map_auxiliary_quartic]
    simp [coeff_X_pow, coeff_X]
  refine ⟨h2, ?_, ?_, ?_⟩
  · obtain ⟨a, b, hab⟩ := auxiliary_quartic_coprime_deriv hSixNe2
    rw [Separable, derivative_comp, derivative_X_pow]
    refine IsCoprime.mul_right (IsCoprime.mul_right ?_ ?_) ?_
    · exact ⟨0, C (r : κ)⁻¹, by rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hr', C_1]⟩
    · refine IsCoprime.pow_right (IsCoprime.symm ?_)
      refine (irreducible_X.coprime_iff_not_dvd).mpr ?_
      rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_comp, eval_pow, eval_X, zero_pow hr.ne',
        map_auxiliary_quartic]
      simpa using hSixtyTwoNeZero
    · exact ⟨a.comp (X ^ r), b.comp (X ^ r), by
        rw [← mul_comp, ← mul_comp, ← add_comp, hab, one_comp]⟩
  · rw [natDegree_comp, hMapNatDegree, natDegree_X_pow]; omega
  · rw [leadingCoeff_comp (by rw [natDegree_X_pow]; omega), hlead, leadingCoeff_X_pow, one_pow,
      mul_one]
    exact ⟨5, by norm_num⟩

end fixed_curve_reduction_properties

theorem fixed_curve_reduction_properties : ExplicitHyperellipticGoodReduction := by
  refine ⟨fun κ _ h => ?_, fun r hr κ _ h => ?_⟩
  · have hSixNe2 : (6 : κ) ≠ 0 := by exact_mod_cast h
    have h2 : (2 : κ) ≠ 0 := fixed_curve_reduction_properties.left_ne_zero_of_product_ne_zero (b := 3) hSixNe2 (by norm_num)
    have hm : (X ^ 6 - 2 : ℤ[X]).map  (Int.castRingHom κ) = X ^ 6 - C 2 := by
      rw [C_ofNat]; simp
    refine ⟨h2, ?_, ?_, ?_⟩
    · rw [hm]; exact separable_X_pow_sub_C 2 (by exact_mod_cast hSixNe2) h2
    · rw [hm]; compute_degree!
    · rw [hm, leadingCoeff_X_pow_sub_C (by norm_num)]; exact ⟨1, by ring⟩
  · rw [Polynomial.map_comp, Polynomial.map_pow, map_X]
    exact fixed_curve_reduction_properties.good_quartic_comp_x_pow_of_unit r hr (by exact_mod_cast h)

end ArithmeticCore.MilnorWood2.Algebra3
