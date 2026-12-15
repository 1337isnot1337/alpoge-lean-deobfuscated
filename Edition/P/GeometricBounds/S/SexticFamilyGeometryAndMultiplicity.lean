/- Reading edition
Uses quadratic discriminants and resultants to establish good sextic geometry and explicit
derivative calculations to constrain triple roots in both affine charts.
-/

import P.GeometricBounds.H.HyperellipticHeightSharpnessAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.Algebra3

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open ArithmeticCore.MilnorWood2.Field ArithmeticCore.MilnorWood2.Genus2

section ErrorBounds

variable {κ : Type} [Field κ]

theorem coprime_of_bezout_nonzero_constant {p q u v : κ[X]} {r : κ} (h : u * p + v * q = C r)
    (hr : r ≠ 0) : IsCoprime p q :=
  ⟨C r⁻¹ * u, C r⁻¹ * v, by
    rw [mul_assoc, mul_assoc, ← mul_add, h, ← C_mul, inv_mul_cancel₀ hr, C_1]⟩

theorem quadratics_coprime_of_resultant_ne (a b c d e g : κ)
    (h : (a * g - c * d) ^ 2 - (a * e - b * d) * (b * g - c * e) ≠ 0) :
    IsCoprime (C a * X ^ 2 + C b * X + C c) (C d * X ^ 2 + C e * X + C g) := by
  have key : (C (a * d * e - b * d ^ 2) * X + C (-a * d * g + a * e ^ 2 - b * d * e + c * d ^ 2))
      * (C a * X ^ 2 + C b * X + C c) + (C (-a ^ 2 * e + a * b * d) * X
        + C (a ^ 2 * g - a * b * e - a * c * d + b ^ 2 * d)) * (C d * X ^ 2 + C e * X + C g)
      = C ((a * g - c * d) ^ 2 - (a * e - b * d) * (b * g - c * e)) := by
    simp only [map_add, map_sub, map_mul, map_neg, map_pow]
    ring
  exact coprime_of_bezout_nonzero_constant key h

theorem quadratic_separable_of_discr_ne_zero (a b c : κ) (h : b ^ 2 - 4 * a * c ≠ 0) :
    (C a * X ^ 2 + C b * X + C c).Separable := by
  have key : C (-4 * a) * (C a * X ^ 2 + C b * X + C c)
      + (C (2 * a) * X + C b) * derivative (C a * X ^ 2 + C b * X + C c)
      = C (b ^ 2 - 4 * a * c) := by
    rw [derivative_add, derivative_add, derivative_C_mul_X_sq, derivative_C_mul_X, derivative_C,
      add_zero]
    simp only [map_sub, map_mul, map_neg, map_pow, map_ofNat]
    ring
  exact coprime_of_bezout_nonzero_constant key h

theorem sextic_quadratic_factorization (t : κ) : sexticFamily t =
    (C 4 * X ^ 2 + C (-4) * X + C 3) * (C (t + 1) * X ^ 2 + C (2 - 2 * t) * X + C t) *
      (C (t + 1) * X ^ 2 + C (-4 * t) * X + C (3 * t)) := by
  simp only [sexticFamily, map_add, map_sub, map_mul, map_neg, map_ofNat, map_one]
  ring

theorem sextic_coefficient_expansion (t : κ) : sexticFamily t =
    C (4 * (t + 1) ^ 2) * X ^ 6 + C (-4 * (t + 1) * (7 * t - 1)) * X ^ 5
      + C (75 * t ^ 2 + 6 * t - 5) * X ^ 4 + C (-2 * (53 * t ^ 2 - 14 * t - 3)) * X ^ 3
      + C (4 * t * (22 * t - 9)) * X ^ 2 + C (-6 * t * (7 * t - 3)) * X + C (9 * t ^ 2) := by
  simp only [sexticFamily, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, map_one]
  ring

theorem two_three_ne_zero_of_six_ne_zero (hSixNe3 : (6 : κ) ≠ 0) : (2 : κ) ≠ 0 ∧ (3 : κ) ≠ 0 :=
  ⟨fun h => hSixNe3 (by linear_combination 3 * h), fun h => hSixNe3 (by linear_combination 2 * h)⟩

theorem sextic_geometrically_good (t : κ) (hSixNe3 : (6 : κ) ≠ 0)
    (ht : t * (t + 1) * (3 * t - 1) * (t - 3) ≠ 0) : IsSplitEvenHyperellipticPolynomial 2 (sexticFamily t) := by
  obtain ⟨h2, h3⟩ := two_three_ne_zero_of_six_ne_zero hSixNe3
  obtain ⟨⟨⟨hTZero4, hTAddOneNeZero⟩, hThreeTSubOneNeZero⟩, hTSubThreeNeZero⟩ :
      ((t ≠ 0 ∧ t + 1 ≠ 0) ∧ 3 * t - 1 ≠ 0) ∧ t - 3 ≠ 0 := by
    simpa only [mul_ne_zero_iff] using ht
  have h4 : (4 : κ) ≠ 0 := by
    rw [show (4 : κ) = 2 ^ 2 by norm_num]; exact pow_ne_zero _ h2
  have hFixedQuadraticNeZero : (C 4 * X ^ 2 + C (-4) * X + C 3 : κ[X]) ≠ 0 :=
    leadingCoeff_ne_zero.mp (by rw [leadingCoeff_quadratic h4]; exact h4)
  have hParamQuadraticNeZero : (C (t + 1) * X ^ 2 + C (2 - 2 * t) * X + C t : κ[X]) ≠ 0 :=
    leadingCoeff_ne_zero.mp (by rw [leadingCoeff_quadratic hTAddOneNeZero]; exact hTAddOneNeZero)
  have hq3 : (C (t + 1) * X ^ 2 + C (-4 * t) * X + C (3 * t) : κ[X]) ≠ 0 :=
    leadingCoeff_ne_zero.mp (by rw [leadingCoeff_quadratic hTAddOneNeZero]; exact hTAddOneNeZero)
  refine ⟨h2, ?_, ?_, ?_⟩
  · rw [sextic_quadratic_factorization]
    refine ((quadratic_separable_of_discr_ne_zero _ _ _ ?_).mul
      (quadratic_separable_of_discr_ne_zero _ _ _ ?_)
      (quadratics_coprime_of_resultant_ne _ _ _ _ _ _ ?_)).mul
      (quadratic_separable_of_discr_ne_zero _ _ _ ?_)
      ((quadratics_coprime_of_resultant_ne _ _ _ _ _ _ ?_).mul_left
        (quadratics_coprime_of_resultant_ne _ _ _ _ _ _ ?_))
    · exact fun h => pow_ne_zero 5 h2 (by linear_combination -h)
    · exact fun h => mul_ne_zero (pow_ne_zero 2 h2) hThreeTSubOneNeZero (by linear_combination -h)
    · exact fun h => mul_ne_zero (pow_ne_zero 2 h3) (pow_ne_zero 2 hTSubThreeNeZero) (by linear_combination h)
    · exact fun h => mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h2) hTZero4) hTSubThreeNeZero (by linear_combination h)
    · exact fun h => mul_ne_zero (pow_ne_zero 2 h3) (pow_ne_zero 2 hThreeTSubOneNeZero) (by linear_combination h)
    · exact fun h => mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h2) h3) hTZero4)
        (pow_ne_zero 2 hTAddOneNeZero) (by linear_combination h)
  · rw [sextic_quadratic_factorization, natDegree_mul (mul_ne_zero hFixedQuadraticNeZero hParamQuadraticNeZero) hq3,
      natDegree_mul hFixedQuadraticNeZero hParamQuadraticNeZero, natDegree_quadratic h4, natDegree_quadratic hTAddOneNeZero,
      natDegree_quadratic hTAddOneNeZero]
  · rw [sextic_quadratic_factorization, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_quadratic h4,
      leadingCoeff_quadratic hTAddOneNeZero, leadingCoeff_quadratic hTAddOneNeZero]
    exact ⟨2 * (t + 1), by ring⟩

theorem sextic_eval_and_derivatives (t x : κ) :
    (sexticFamily t).eval x =
      4 * t^2 * x^6 - 28 * t^2 * x^5 + 75 * t^2 * x^4 - 106 * t^2 * x^3 + 88 * t^2 * x^2
        - 42 * t^2 * x + 9 * t^2 + 8 * t * x^6 - 24 * t * x^5 + 6 * t * x^4 + 28 * t * x^3
        - 36 * t * x^2 + 18 * t * x + 4 * x^6 + 4 * x^5 - 5 * x^4 + 6 * x^3 ∧
    (derivative (sexticFamily t)).eval x =
      24 * t^2 * x^5 - 140 * t^2 * x^4 + 300 * t^2 * x^3 - 318 * t^2 * x^2 + 176 * t^2 * x
        - 42 * t^2 + 48 * t * x^5 - 120 * t * x^4 + 24 * t * x^3 + 84 * t * x^2 - 72 * t * x
        + 18 * t + 24 * x^5 + 20 * x^4 - 20 * x^3 + 18 * x^2 ∧
    (derivative (derivative (sexticFamily t))).eval x =
      120 * t^2 * x^4 - 560 * t^2 * x^3 + 900 * t^2 * x^2 - 636 * t^2 * x + 176 * t^2
        + 240 * t * x^4 - 480 * t * x^3 + 72 * t * x^2 + 168 * t * x - 72 * t + 120 * x^4
        + 80 * x^3 - 60 * x^2 + 36 * x := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [sextic_coefficient_expansion, derivative_add, derivative_C_mul_X_pow,
      derivative_C_mul_X, derivative_C, eval_add, eval_mul, eval_C, eval_pow, eval_X, add_zero,
      Nat.cast_ofNat] <;> norm_num <;> ring

theorem sextic_triple_root_forces_zero (t x : κ) (hSixNe3 : (6 : κ) ≠ 0)
    (h : ∀ i ≤ 2, (derivative^[i] (sexticFamily t)).eval x = 0) : t = 0 ∧ x = 0 := by
  obtain ⟨h2, h3⟩ := two_three_ne_zero_of_six_ne_zero hSixNe3
  obtain ⟨e0, e1, e2⟩ := sextic_eval_and_derivatives t x
  have hEvalZero : (sexticFamily t).eval x = 0 := h 0 (by norm_num)
  have f1 : (derivative (sexticFamily t)).eval x = 0 := h 1 (by norm_num)
  have f2 : (derivative (derivative (sexticFamily t))).eval x = 0 := h 2 (by norm_num)
  rw [e0] at hEvalZero
  rw [e1] at f1
  rw [e2] at f2
  have ht : (2 ^ 15 * 3 ^ 10 : κ) * t = 0 := by
    linear_combination
      (856341072 * t^4 * x^3 - 3247102188 * t^4 * x^2 + 3482480952 * t^4 * x - 109244106 * t^4
        - 16910481792 * t^3 * x^4 + 84791454496 * t^3 * x^3 - 136033934208 * t^3 * x^2
        + 80487811416 * t^3 * x - 21372796108 * t^3 - 30387849216 * t^2 * x^4
        + 47982308736 * t^2 * x^3 + 46538700424 * t^2 * x^2 - 49899388936 * t^2 * x
        + 20822572920 * t^2 - 10044253056 * t * x^4 - 29011224352 * t * x^3
        - 10162578720 * t * x^2 + 6370348104 * t * x - 8477592084 * t + 3433114368 * x^4
        + 6941580336 * x^3 + 1774735812 * x^2 + 227849328 * x + 1940626674) * hEvalZero
      + (-142723512 * t^4 * x^4 + 707694462 * t^4 * x^3 - 1132503633 * t^4 * x^2
        + 197589564 * t^4 * x + 369943119 * t^4 + 2818413632 * t^3 * x^5 - 17420058320 * t^3 * x^4
        + 37403466264 * t^3 * x^3 - 37176363548 * t^3 * x^2 + 23989318064 * t^3 * x
        - 8189043495 * t^3 + 5064641536 * t^2 * x^5 - 10147915072 * t^2 * x^4
        - 9871467628 * t^2 * x^3 + 19982370130 * t^2 * x^2 - 21679680480 * t^2 * x
        + 10452176613 * t^2 + 1674042176 * t * x^5 + 5877125392 * t * x^4 + 1077742296 * t * x^3
        - 1361474892 * t * x^2 + 4923724320 * t * x - 2813340357 * t - 572185728 * x^5
        - 1252294344 * x^4 - 170730018 * x^3 - 218044521 * x^2 - 678710988 * x + 107495424) * f1
      + (93868227 * t^4 * x^2 - 187736454 * t^4 * x + 93868227 * t^4 - 936105444 * t^3 * x^2
        + 1563192702 * t^3 * x - 860710941 * t^3 + 2127064194 * t^2 * x^2 - 3361127058 * t^2 * x
        + 1914885549 * t^2 - 475960644 * t * x^2 + 1084650858 * t * x - 523462419 * t
        - 13942125 * x^2 - 53747712 * x) * f2
  have hTZero4 : t = 0 :=
    (mul_eq_zero.mp ht).resolve_left (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3))
  subst hTZero4
  have hx : (2 ^ 2 * 3 ^ 8 : κ) * x = 0 := by
    linear_combination (-35760 * x^2 - 58720 * x + 6840) * hEvalZero
      + (5960 * x^3 + 10780 * x^2 - 2820 * x + 2430) * f1 + 729 * f2
  exact ⟨rfl, (mul_eq_zero.mp hx).resolve_left (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3))⟩

theorem reflected_sextic_no_triple_zero (t : κ) (hSixNe3 : (6 : κ) ≠ 0) :
    ∃ i ≤ 2, (derivative^[i] (reflect 6 (sexticFamily t))).eval 0 ≠ 0 := by
  obtain ⟨h2, -⟩ := two_three_ne_zero_of_six_ne_zero hSixNe3
  have key : ∀ i ≤ 6, (derivative^[i] (reflect 6 (sexticFamily t))).eval 0 =
      (i.factorial : κ) * (sexticFamily t).coeff (6 - i) := by
    intro i hi
    rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
      coeff_reflect, revAt_le hi, nsmul_eq_mul]
  have hCoeffSix : (sexticFamily t).coeff 6 = 4 * (t + 1) ^ 2 := by
    rw [sextic_coefficient_expansion]
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
  have hCoeffFour : (sexticFamily t).coeff 4 = 75 * t ^ 2 + 6 * t - 5 := by
    rw [sextic_coefficient_expansion]
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
  by_cases h1 : t + 1 = 0
  · refine ⟨2, le_refl _, ?_⟩
    rw [key 2 (by norm_num)]
    show ((Nat.factorial 2 : ℕ) : κ) * (sexticFamily t).coeff 4 ≠ 0
    rw [hCoeffFour, show t = -1 by linear_combination h1,
      show ((Nat.factorial 2 : ℕ) : κ) * (75 * (-1) ^ 2 + 6 * -1 - 5) = 2 ^ 7 by
        norm_num [Nat.factorial]]
    exact pow_ne_zero _ h2
  · refine ⟨0, by norm_num, ?_⟩
    rw [key 0 (by norm_num)]
    show ((Nat.factorial 0 : ℕ) : κ) * (sexticFamily t).coeff 6 ≠ 0
    rw [hCoeffSix, Nat.factorial_zero, Nat.cast_one, one_mul, show (4 : κ) = 2 ^ 2 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h1)

end ErrorBounds

theorem sextic_family_geometry : SexticFamilyGeometry := by
  intro κ _ t hSixNe3
  exact ⟨sextic_geometrically_good t hSixNe3, fun x hx => sextic_triple_root_forces_zero t x hSixNe3 hx,
    reflected_sextic_no_triple_zero t hSixNe3⟩

end ArithmeticCore.MilnorWood2.Algebra3
