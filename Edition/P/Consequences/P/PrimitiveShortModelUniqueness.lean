/- Reading edition
Shows that rationally equivalent fourth and sixth primitive short Weierstrass equations
have identical coefficients by proving their reduced scaling denominators are units.
-/

module

public import P.Consequences.T.TateReductionAndConductorSpecifications

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open ArithmeticResults.DiscriminantCounting WeierstrassCurve

private theorem scaling_denominator_is_unit {A B A' B' d n : ℤ} (hReductionBound : IsMinimalPair A' B')
    (hcop : IsCoprime d n) (h4 : d ^ 4 * A = n ^ 4 * A') (h6 : d ^ 6 * B = n ^ 6 * B') :
    IsUnit d := by
  rw [Int.isUnit_iff_natAbs_eq]
  by_contra hd
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd
  have hpDvd2 : (p : ℤ) ∣ d := Int.natCast_dvd.mpr hpd
  have hpn : IsCoprime (p : ℤ) n := hcop.of_isCoprime_of_dvd_left hpDvd2
  refine hReductionBound p hp ⟨(hpn.pow (m := 4) (n := 4)).dvd_of_dvd_mul_left ?_,
    (hpn.pow (m := 6) (n := 6)).dvd_of_dvd_mul_left ?_⟩
  · rw [← h4]; exact (pow_dvd_pow_of_dvd hpDvd2 4).mul_right A
  · rw [← h6]; exact (pow_dvd_pow_of_dvd hpDvd2 6).mul_right B

private theorem int_unit_fourth_pow {d : ℤ} (hd : IsUnit d) : d ^ 4 = 1 := by
  rw [show d ^ 4 = (d ^ 2) ^ 2 by ring, Int.isUnit_sq hd, one_pow]

private theorem int_unit_sixth_pow {d : ℤ} (hd : IsUnit d) : d ^ 6 = 1 := by
  rw [show d ^ 6 = (d ^ 2) ^ 3 by ring, Int.isUnit_sq hd, one_pow]

private theorem primitive_coeffs_eq_of_change {A B A' B' : ℤ} (hReductionBound : IsMinimalPair A B)
    (hReduction26 : IsMinimalPair A' B') (C : VariableChange ℚ)
    (hC : C • shortWeierstrassCurve A' B' = shortWeierstrassCurve A B) : A = A' ∧ B = B' := by
  have h₁ := congrArg WeierstrassCurve.a₁ hC
  have h₂ := congrArg WeierstrassCurve.a₂ hC
  have h₃ := congrArg WeierstrassCurve.a₃ hC
  have h₄ := congrArg WeierstrassCurve.a₄ hC
  have h₆ := congrArg WeierstrassCurve.a₆ hC
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, shortWeierstrassCurve] at h₁ h₂ h₃ h₄ h₆
  have hu : ((C.u⁻¹ : ℚˣ) : ℚ) ≠ 0 := Units.ne_zero _
  have hs : C.s = 0 := by simpa [hu] using h₁
  have hr : C.r = 0 := by simpa [hu, hs] using h₂
  have ht : C.t = 0 := by simpa [hu, hr] using h₃
  set v : ℚ := ((C.u⁻¹ : ℚˣ) : ℚ)
  have hA : (A : ℚ) = v ^ 4 * A' := by simpa [hr, hs, ht] using h₄.symm
  have hB : (B : ℚ) = v ^ 6 * B' := by simpa [hr, hs, ht] using h₆.symm
  have hWitness : v * v.den = v.num := Rat.mul_den_eq_num v
  have h4 : (v.den : ℤ) ^ 4 * A = v.num ^ 4 * A' := by
    have : (v.den : ℚ) ^ 4 * A = (v.num : ℚ) ^ 4 * A' := by
      rw [hA, ← hWitness]; ring
    exact_mod_cast this
  have h6 : (v.den : ℤ) ^ 6 * B = v.num ^ 6 * B' := by
    have : (v.den : ℚ) ^ 6 * B = (v.num : ℚ) ^ 6 * B' := by
      rw [hB, ← hWitness]; ring
    exact_mod_cast this
  have hcop : IsCoprime (v.den : ℤ) v.num :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using v.reduced.symm.gcd_eq_one)
  have hd := scaling_denominator_is_unit hReduction26 hcop h4 h6
  have hn := scaling_denominator_is_unit hReductionBound hcop.symm h4.symm h6.symm
  rw [int_unit_fourth_pow hd, int_unit_fourth_pow hn] at h4
  rw [int_unit_sixth_pow hd, int_unit_sixth_pow hn] at h6
  exact ⟨by simpa using h4, by simpa using h6⟩

theorem primitive_coeffs_eq_of_class_eq : PrimitiveShortModelUniqueness := by
  intro A B A' B' hReductionBound hReduction26 h
  obtain ⟨C, hC⟩ := MulAction.orbitRel_apply.mp (Quotient.exact h)
  exact primitive_coeffs_eq_of_change hReductionBound hReduction26 C hC

end ArithmeticResults.ConductorCount2
