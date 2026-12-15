/- Reading edition
Proves an implication between intermediate statements of the classification argument by
unpacking an existence witness and invoking a controlled tensor structure.
-/

import P.Arithmetic.C.ConstantElementsAndUnitStep
import P.Arithmetic.O.OcticPerturbationAndCubicCancellation

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

theorem reductionChain_holds : SupportPointExclusionReduction := by
  rintro - K F _ _ _ _ _ _ D a la h2 hR ⟨u, c, hu, u0, u1, c1, hDeltaPow⟩ ⟨d1, d2⟩
  haveI := hR.residue_structure
  obtain ⟨C, hx, hz, -⟩ := hR.exists_curveData h2
  have chainAction := C.chainAction
  have mappedLift := C.mappedLift
  obtain ⟨m, cm, hm⟩ := (IsConstant.ofNat_mem2 2 : IsConstant (2 : nuUnitBall K (a 1))).root4 four_pos
  have nm : twoPowNeg (1 / 4) = o153732 m := (pow_left_inj₀ (twoPowNeg_pos _).le (val_nonneg2 _) four_ne_zero).1 (by
    rw [dyadic_scale_pow_of_mul_eq _ 4 1 (by norm_num), ← size_pow, hm, C.nu_two2, pow_one])
  obtain ⟨k, hRewrite7, hExistsDirection⟩ := cm.val
  rw [nm, hExistsDirection, secondMinusOne, ← hz] at d1
  rw [nm, hExistsDirection, diffZeroOne, ← hx] at d2
  replace d1 : o153732 (C.z - 1) ≤ o153732 m := d1.nu2.trans hExistsDirection.ge
  replace d2 : o153732 (C.x - encoding_of_combined_input K (a 1)) ≤ o153732 m := d2.nu2.trans hExistsDirection.ge
  obtain ⟨s, hs, -, equalityExponent⟩ := cm.exists_factor_of_le d1
  obtain ⟨r, hr, -, inducedMap⟩ := cm.exists_factor_of_le d2
  replace equalityExponent := equalityExponent 1 (by gg)
  replace inducedMap := inducedMap 1 (by gg)
  have N : NormalForm2 C m 1 s (r - s) :=
    ⟨cm, IsConstant.one2, equalityExponent, by gg, by linear_combination hs, by linear_combination hr, by linear_combination -hm⟩
  have h1 := N.val_sq_add_mul_lt_one inducedMap
  have p0 : 0 < ‖k‖ := (size_pos_of_ne_zero N.hMuPos2).trans_eq hExistsDirection
  have hK6 : algebraMap K F k ≠ 0 := (map_ne_zero _).2 (norm_pos_iff.1 p0)
  have hHeight5 : ∀ x : K, u (algebraMap K F x) ≤ 1 := fun x => by simpa using degreeBounded.c (t := a 1) x u hu
  have e1 : a 0 - a 1 = algebraMap K F k * r := by rw [← hx, ← hRewrite7]; exact congrArg Subtype.val hr
  have h3 : u (r - algebraMap K F (-c / k)) < 1 := by
    have := mul_lt_one_of_lt_of_le (u.map_sub_lt u0 u1) (hHeight5 k⁻¹)
    rw [← map_mul] at this
    convert this using 2
    rw [map_div₀, map_neg, map_inv₀]
    field_simp
    linear_combination -e1
  have h4 : u ((r : F) ^ 2 + r * a 1 - algebraMap K F (-c / k * (-c / k + c))) < 1 := by
    have b1 : u (r : F) ≤ 1 := by simpa using u.map_add_le h3.le (hHeight5 (-c / k))
    have b2 := mul_lt_one_of_lt_of_le h3 (u.map_add_le (u.map_add_le b1 (hHeight5 (-c / k))) (hHeight5 c))
    have first_index_card_le_two_pow_T := mul_lt_one_of_lt_of_le u1 b1
    rw [← map_mul] at b2 first_index_card_le_two_pow_T
    convert u.map_add_lt b2 first_index_card_le_two_pow_T using 2
    rw [map_mul, map_add]; ring
  have g2 : HasLevel 2 (r ^ 2 + r * encoding_of_combined_input K (a 1)) := by gg
  have h5 := (C.spec.val 2 _ _ u c _ g2 (val_nonneg2 _) (le_of_nu_le le_rfl) hu u1 hDeltaPow h4).trans_lt h1
  have k1_2 : ‖k‖ < 1 := lt_of_pow_lt_pow_left₀ 4 zero_le_one (by rw [← hExistsDirection, ← size_pow, hm, C.nu_two2]; norm_num)
  have b1 : 1 ≤ ‖c / k‖ := by rw [norm_div, one_le_div p0, ← hExistsDirection, ← nm]; exact c1
  have b2 : 1 ≤ ‖1 - k‖ := le_of_not_gt fun b => by
    have := IsUltrametricDist.norm_add_le_max (1 - k) k
    rw [sub_add_cancel, norm_one] at this
    exact this.not_gt (max_lt b k1_2)
  rw [show -c / k * (-c / k + c) = c / k * (c / k * (1 - k)) by
    have := norm_pos_iff.1 p0
    field_simp; ring, norm_mul, norm_mul] at h5
  exact h5.not_ge (one_le_mul_of_one_le_of_one_le b1 (one_le_mul_of_one_le_of_one_le b1 b2))

end ArithmeticCore.GaussNorm
