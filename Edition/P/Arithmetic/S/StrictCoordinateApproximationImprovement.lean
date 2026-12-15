/- Reading edition
Improves controlled approximation from radius 2⁻¹ᐟ² to 2⁻⁷ᐟ⁴ under local realizability and
integral coordinate hypotheses, yielding a strictly smaller admissible radius.
-/

import P.Arithmetic.H.HomogeneousCoefficientErrorBounds
import P.Arithmetic.C.CoordinateBoundsFromCrossPairEstimate

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

theorem controlled_approx_upgrade_of_half : ForAllDyadicData fun K _ _ _ _ D a la => FullHypotheses D a la → ApproximationData D a la → LocalConfiguration K a (twoPowNeg (1 / 2)) →
    LocalConfiguration K a (twoPowNeg (7 / 4)) := by
  rintro K F _ _ _ _ _ _ D a la h2 hR ⟨⟨v, v1, v2, v3⟩, ⟨s, hs⟩, ⟨k, k', hβ⟩, j, hj⟩ ⟨⟨k₁, x₁, hFirstProduct, hSecondProduct, hDeltaLe4⟩, k₂, x₂, fourCoordinateTensor, hWidthLe, hDepthLe⟩
  haveI := hR.residue_structure
  obtain ⟨C, hx, hz, hp, -⟩ := hR.exists_curveData h2
  have chainAction := C.chainAction
  have mappedLift := C.mappedLift
  obtain ⟨R₀, -⟩ := C.red [] trivial
  have le : ∀ {g : F} {q : ℝ}, Le K (a 1) g (twoPowNeg q) → nu2 K (a 1) g ≤ twoPowNeg q := fun h =>
    (h.nu_le_max_of_le h2).trans (max_le le_rfl (twoPowNeg_pos _).le)
  have l1 : ∀ q : ℝ, 0 ≤ q → twoPowNeg q ≤ 1 := fun q h => Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 h)
  have lift : ∀ c : K, ‖c‖ ≤ 1 → ∃ g : nuUnitBall K (a 1), IsConstant g ∧ (g : F) = algebraMap K F c ∧ o153732 g = ‖c‖ :=
    fun c h => ⟨constOfNormLeOne c h, bounded_scalar_is_constant _ _, rfl, size_bounded_scalar _ _⟩
  have two : ((2 : nuUnitBall K (a 1)) : F) = 2 := map_ofNat (nuUnitBall K (a 1)).subtype 2
  have mem_roots_map_of_eval_eq_zero : ∀ (c : K) (n : ℕ), n ≠ 0 → ‖c ^ n - 2‖ < 1 / 2 → ∃ g : nuUnitBall K (a 1), IsConstant g ∧ (g : F) = algebraMap K F c ∧
      o153732 g = ‖c‖ ∧ o153732 (g ^ n - 2) < o153732 (2 : nuUnitBall K (a 1)) := fun c n hn h => by
    have := IsUltrametricDist.norm_add_le_max (c ^ n - 2) 2
    rw [sub_add_cancel, norm_pow, h2] at this
    obtain ⟨g, a1, a2, a3⟩ := lift c ((pow_le_one_iff_of_nonneg (norm_nonneg _) hn).1
      (this.trans (max_le (h.le.trans (by norm_num)) (by norm_num))))
    refine ⟨g, a1, a2, a3, ?_⟩
    rw [← nu_algebra_map (t := a 1), map_sub, map_pow, map_ofNat, ← a2, ← two] at h
    rw [C.nu_two2]; exact h
  have un : ∀ c : K, ‖c - 1‖ < 1 → ∃ g : nuUnitBall K (a 1), IsConstant g ∧ (g : F) = algebraMap K F c ∧ o153732 (g - 1) < 1 := fun c h => by
    have := IsUltrametricDist.norm_add_le_max (c - 1) 1
    rw [sub_add_cancel, norm_one] at this
    obtain ⟨g, a1, a2, -⟩ := lift c (this.trans (max_le h.le le_rfl))
    rw [← nu_algebra_map (t := a 1), map_sub, map_one, ← a2] at h
    exact ⟨g, a1, a2, h⟩
  obtain ⟨ω, mulTable, hω⟩ := (IsConstant.ofNat_mem2 2 : IsConstant (2 : nuUnitBall K (a 1))).root4 (n := 16) (by norm_num)
  have f1 : o153732 ω ^ 16 = 1 / 2 := by rw [← size_pow, hω, C.nu_two2]
  obtain ⟨al, haLe4⟩ : ∃ al, al = ω ^ 4 := ⟨_, rfl⟩
  have hAgreement2 : IsConstant al := haLe4 ▸ mulTable.pow 4
  have hMulLeftLe : al ^ 4 = 2 := by rw [haLe4, ← hω]; ring
  have hGradingEq : ∀ (q : ℝ) (m : ℕ), q * (16 : ℕ) = (4 * m : ℕ) → twoPowNeg q = o153732 (al ^ m) := fun q m e => by
    rw [haLe4, ← pow_mul, size_pow, pow_eq_twoPowNeg (val_nonneg2 _) f1 q _ e]
  have a0 : al ≠ 0 := by rintro rfl; exact C.two_ne_zero2 (by simpa using hMulLeftLe.symm)
  have hZero5 : ∀ (R : ReductionSystem K (a 1)) w, R.ρ w al = 0 := fun R w => pow_eq_zero_iff four_ne_zero |>.1 (by
    rw [← map_pow, hMulLeftLe, map_ofNat, (R.G w).two])
  have fr : ∀ {g : nuUnitBall K (a 1)}, IsConstant g → o153732 (g ^ 4 - 2) < o153732 (2 : nuUnitBall K (a 1)) → ∃ p, IsConstant p ∧ g = al * p ∧
      ∀ (R : ReductionSystem K (a 1)) w, R.ρ w p = 1 := fun {g} cg h => by
    obtain ⟨p, rfl, cp, -⟩ := hAgreement2.exists_factor_of_le (size_le_of_pow_le four_ne_zero ((val_eq_of_sub_lt h).trans (congrArg o153732 hMulLeftLe.symm)).le)
    refine ⟨p, cp cg, rfl, fun R w => ReductionSystem.pow_two_pow_injective (R.G w) 2 _ 1 ?_⟩
    have := R.z ((IsConstant.ofNat_mem2 2).hSteps (g := p ^ 4 - 1) ((congrArg o153732 (by linear_combination -p ^ 4 * hMulLeftLe)).trans_lt h)) w
    rw [map_sub, map_pow, map_one] at this
    linear_combination this
  obtain ⟨μ, hMuAux, hSumEq11, hMuFixedPointFree, hSecondBound3⟩ := mem_roots_map_of_eval_eq_zero v 8 (by norm_num) v1
  replace hSecondBound3 := val_eq_of_sub_lt hSecondBound3
  have hμ : o153732 μ < 1 := lt_of_pow_lt_pow_left₀ 8 zero_le_one (by rw [← size_pow, hSecondBound3, C.nu_two2]; norm_num)
  have hMuPos2 : μ ≠ 0 := by rintro rfl; exact (size_pos_of_ne_zero C.two_ne_zero2).ne (by simpa [val_zero12] using hSecondBound3)
  rw [← hMuFixedPointFree, ← hSumEq11, secondMinusOne, ← hz] at v2
  rw [← hMuFixedPointFree, ← hSumEq11, diffZeroOne, ← hx] at v3
  replace v2 : o153732 (C.z - 1 - μ * (1 + encoding_of_combined_input K (a 1))) < o153732 μ := v2.nu2 h2 (size_pos_of_ne_zero hMuPos2)
  replace v3 : o153732 (C.x - encoding_of_combined_input K (a 1) - μ * (1 + encoding_of_combined_input K (a 1))) < o153732 μ := v3.nu2 h2 (size_pos_of_ne_zero hMuPos2)
  have m1 : o153732 (C.z - 1) ≤ o153732 μ := (congrArg o153732 (by ring)).trans_le (val_add_le2 v2.le (size_mul_le_left μ (1 + encoding_of_combined_input K (a 1))))
  have rho_inv_mul_rho : o153732 (C.x - encoding_of_combined_input K (a 1)) ≤ o153732 μ := (congrArg o153732 (by ring)).trans_le (val_add_le2 v3.le (size_mul_le_left μ (1 + encoding_of_combined_input K (a 1))))
  have hBound2_2 : o153732 (2 : nuUnitBall K (a 1)) < o153732 (μ ^ 4) := hSecondBound3.symm.trans_lt ((congrArg o153732 (by ring)).trans_lt
    ((hMuAux.pow 4).val_mul_lt_of_lt_one (pow_ne_zero 4 hMuPos2) ((size_mul_le_left μ (μ ^ 3)).trans_lt hμ)))
  obtain ⟨φ, b, δ, N⟩ := C.exists_normalization hMuAux hBound2_2.le m1 rho_inv_mul_rho
  have hφ : o153732 (φ ^ 4) < 1 := (lt_of_sq_lt (g := 1) (by
    rw [one_pow, size_one4, ← pow_mul]; exact (hMuAux.pow 4).hSteps ((congrArg o153732 N.two.symm).trans_lt hBound2_2))).trans_eq size_one4
  have hRep4 : ∀ (R : ReductionSystem K (a 1)) w, R.ρ w C.x = R.T w := fun R w => by
    have := R.z (rho_inv_mul_rho.trans_lt hμ) w; rwa [map_sub, sub_eq_zero] at this
  have hControl5 : ∀ (R : ReductionSystem K (a 1)) w, R.ρ w C.z = 1 := fun R w => by
    have := R.z (m1.trans_lt hμ) w; rwa [map_sub, map_one, sub_eq_zero] at this
  have sep : ∀ (n : ℕ) (R : ReductionSystem K (a 1)) w, ∀ x ∈ (R.G w).C, ∀ y ∈ (R.G w).C, x * R.T w ^ (n + 1) + y = 0 →
      x = 0 ∧ y = 0 := fun n R w x hx y hy e => by
    obtain ⟨b1, b2⟩ := CharTwoValuedField.zero' (R.reduced_theta_diff_mem_constants w) hy ((CharTwoValuedField.H.constant_mem hx).mul (CharTwoValuedField.H.encoding_of_combined_input.pow n)) (by c2 (R.G w).two, e)
    exact ⟨(mul_eq_zero.1 b2).resolve_right (pow_ne_zero n (CharTwoValuedField.t_ne_zero (R.reduced_theta_diff_mem_constants w))), b1⟩
  rw [← hz] at hβ
  replace hβ := le hβ
  have hExistsDirection : ∀ i, ‖![k, k'] i‖ ≤ 1 := fun i => (norm_coeff_le_of_independent R₀ ![encoding_of_combined_input K (a 1) ^ 8, 1] R₀.root (fun c hc e => by
    rw [Fin.sum_univ_two] at e
    exact Fin.forall_fin_two.2 (sep 7 R₀ _ _ (hc 0) _ (hc 1) (by simpa using e))) ![k, k'] i).trans (by
      rw [Fin.sum_univ_two]
      refine (congrArg (nu2 K (a 1)) ?_).trans_le (nu_sub_le_of_le (size_le_one (C.z ^ 8)) (hβ.trans (l1 _ (by norm_num))))
      show algebraMap K F k * a 1 ^ 8 + algebraMap K F k' * 1 = (C.z : F) ^ 8 - _
      ring)
  obtain ⟨κ, hCardLe7, castEquiv, -⟩ := lift k (hExistsDirection 0)
  obtain ⟨κ', hKappaA, hKappaB, -⟩ := lift k' (hExistsDirection 1)
  rw [← hp, ← hx, ← hz] at hj
  replace hj := le hj
  obtain ⟨j₀, powAct, basisVec2, -⟩ := lift j (by
    have b2 := nu_sub_le_of_le (size_le_one C.p) (hj.trans (l1 _ (by norm_num)))
    have first_index_card_le_two_pow_T : nu2 K (a 1) ((C.x : F) * C.z) = 1 := ((congrArg o153732 (mul_one (C.x * C.z)).symm).trans (C.nu_mul_eq_of_residues_ne_zero fun R v => by
      rw [map_mul, hRep4, hControl5, mul_one]; exact CharTwoValuedField.t_ne_zero (R.reduced_theta_diff_mem_constants v))).trans size_one4
    rwa [sub_sub_cancel, mul_assoc, nu_algebra_map_mul, first_index_card_le_two_pow_T, mul_one] at b2)
  rw [← castEquiv, ← hKappaB] at hβ
  rw [← basisVec2] at hj
  have hSmallVal := C.exists_cubic_approx_mixed_ninth_powers powAct hCardLe7 hKappaA hβ hj
  rw [hGradingEq (13 / 4) 13 (by norm_num)] at hSmallVal
  replace hj : o153732 (C.p - j₀ * C.x * C.z) < o153732 (2 : nuUnitBall K (a 1)) := (hj.trans_eq (hGradingEq _ 6 (by norm_num))).trans_lt
    ((congrArg o153732 (by linear_combination al ^ 2 * hMulLeftLe)).trans_lt ((IsConstant.ofNat_mem2 2).val_mul_lt_of_lt_one (g := al * al) C.two_ne_zero2
      ((R₀.ker _).2 fun w => by rw [map_mul, hZero5, zero_mul])))
  obtain ⟨K₁, c1, e1, u1⟩ := un k₁ hFirstProduct
  obtain ⟨K₂, finiteness_branch_of_auxiliary_results, e2, hLeMul3⟩ := un k₂ fourCoordinateTensor
  obtain ⟨X₁, slotLabels, e3, -, hLeU⟩ := mem_roots_map_of_eval_eq_zero x₁ 4 (by norm_num) hSecondProduct
  obtain ⟨X₂, widthFactor, hEstimate12, -, u4⟩ := mem_roots_map_of_eval_eq_zero x₂ 4 (by norm_num) hWidthLe
  obtain ⟨p, cp, rfl, shifted_power_root_bound⟩ := fr slotLabels hLeU
  obtain ⟨q, countable_algebraicClosure_rat, rfl, reindexRat⟩ := fr widthFactor u4
  rw [← hx, ← hz, ← e1, ← e3] at hDeltaLe4
  rw [← hx, ← hz, ← e2, ← hEstimate12] at hDepthLe
  replace hDeltaLe4 : o153732 (C.x ^ 2 + K₁ * encoding_of_combined_input K (a 1) ^ 2 - al * p * C.z) ≤ o153732 (al ^ 2) :=
    (le hDeltaLe4).trans_eq (hGradingEq _ 2 (by norm_num))
  replace hDepthLe : o153732 (C.z ^ 2 + K₂ * 1 ^ 2 - al * q * (C.x * encoding_of_combined_input K (a 1))) ≤ o153732 (al ^ 2) :=
    (le hDepthLe).trans_eq (hGradingEq _ 2 (by norm_num))
  obtain ⟨r, hr, -, inducedMap⟩ := (hAgreement2.pow 2).exists_factor_of_le hDeltaLe4
  obtain ⟨s', hs', -, equalityExponent⟩ := (hAgreement2.pow 2).exists_factor_of_le hDepthLe
  replace inducedMap := inducedMap 2 (by gg)
  replace equalityExponent := equalityExponent 2 (by gg)
  obtain ⟨d1, d2, succ_sub_ceil_div_eq_sub_div, mul_sub_div_le_mul_sub_div, -, -, one_le_I_one⟩ := C.exists_pair_reduction_coeffs (f := encoding_of_combined_input K (a 1) ^ 2) (f' := C.z) (by gg) (by gg)
    (fun R w x hx y hy e => sep 1 R w x hx y hy (by rwa [map_pow, hControl5, mul_one] at e)) inducedMap
  obtain ⟨d3, twice_combined_width_bound, mul_sub_ceil_div_le_mul_sub_div, hD3_2, -, -, three_le_two_pow_I_one⟩ := C.exists_pair_reduction_coeffs (f := 1) (f' := C.x * encoding_of_combined_input K (a 1)) (by gg) (by gg)
    (fun R w x hx y hy e => (sep 1 R w y hy x hx (by
      rw [map_one, map_mul, hRep4] at e; linear_combination e)).symm) equalityExponent
  have r1 : ∀ {g : nuUnitBall K (a 1)} (d : nuUnitBall K (a 1)), o153732 (g - 1) < 1 → ∀ (R : ReductionSystem K (a 1)) w, R.ρ w (g - al ^ 2 * d) = 1 :=
    fun d h R w => by
      have := R.z h w
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this ⊢
      rw [hZero5]; linear_combination this
  have r2 : ∀ {g : nuUnitBall K (a 1)} (d : nuUnitBall K (a 1)), (∀ (R : ReductionSystem K (a 1)) w, R.ρ w g = 1) →
      ∀ (R : ReductionSystem K (a 1)) w, R.ρ w (g + al * d) = 1 := fun d h R w => by rw [map_add, map_mul, h, hZero5, zero_mul, add_zero]
  have h7 := hs.nu2 h2 one_pos
  have M : CoefficientReductionData C al (p + al * d2) (q + al * twice_combined_width_bound) (K₁ - al ^ 2 * d1) (K₂ - al ^ 2 * d3)
      (r - (d1 * encoding_of_combined_input K (a 1) ^ 2 + d2 * C.z)) (s' - (d3 * 1 + twice_combined_width_bound * (C.x * encoding_of_combined_input K (a 1)))) j₀ :=
    ⟨hAgreement2, by cn, by cn, by cn, by cn, powAct, hMulLeftLe, fun R w => ⟨r2 _ shifted_power_root_bound R w, r2 _ reindexRat R w, r1 _ u1 R w, r1 _ hLeMul3 R w, (by
      have b1 := R.z (hj.trans (by rw [C.nu_two2]; norm_num)) w
      have b2 := R.z C.speed w
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at b1 b2
      rw [hRep4, hControl5] at b1 b2
      exact mul_right_cancel₀ (CharTwoValuedField.t_ne_zero (R.reduced_theta_diff_mem_constants w)) (by linear_combination b2 - b1)), hRep4 R w, hControl5 R w, hZero5 R w⟩,
    by gg, by gg, by linear_combination hr, by linear_combination hs', hSmallVal.1, hSmallVal.2,
    fun L π S y₀ y₁ hL hProduct13 hπ hStepAux5 g1 e => by
      have gp := C.gp
      refine C.joinShiftedUnit L μ π _ (j₀ * y₀ - encoding_of_combined_input K (a 1) * C.p) (j₀ * y₁ + C.p) hL hProduct13 hBound2_2.le m1 rho_inv_mul_rho
        (((IsConstant.ofNat_mem2 2).val_mul_lt_of_lt_one C.two_ne_zero2 ((congrArg o153732 (pow_two μ)).trans_lt ((size_mul_le_left _ _).trans_lt hμ))).trans_le hπ)
        (by gg) (by gg) (((congrArg o153732 (by rw [e]; ring)).trans_le (N.hSlice j₀)).trans_lt
        ((max_lt (((hMuAux.pow 8).val_mul_lt_of_lt_one (pow_ne_zero 8 hMuPos2) hφ).trans_eq hSecondBound3) hj).trans_le hπ)),
    ⟨⟨s, (pow_le_one_iff_of_nonneg (nu_nonneg _) two_ne_zero).1 (by rw [← nu_pow]; simpa using ad h7.le nu_t_le_one)⟩, h7⟩,
    one_le_I_one, three_le_two_pow_I_one⟩
  have fin : ∀ {k p x y z r : nuUnitBall K (a 1)}, IsConstant k → IsConstant p → (∀ w, R₀.ρ w k = 1) → (∀ w, R₀.ρ w p = 1) →
      x ^ 2 + k * y ^ 2 - al * p * z = al ^ 2 * r → o153732 r ≤ o153732 (al ^ 5) → NearQuadricForm K (a 1) (x : F) y z (twoPowNeg (7 / 4)) := by
    rintro k p x y z r ⟨k₀, hRewrite7⟩ cp b1 b2 e first_index_card_le_two_pow_T
    obtain ⟨c, hCoeffEq7⟩ := hAgreement2.mul cp
    refine ⟨k₀, c, ?_, ?_, le_of_nu_le ?_⟩
    · rw [← nu_algebra_map (t := a 1), map_sub, map_one, ← hRewrite7]
      exact (R₀.ker (k - 1)).2 fun w => by rw [map_sub, b1, map_one, sub_self]
    · rw [← nu_algebra_map (t := a 1), map_sub, map_pow, map_ofNat, ← hCoeffEq7, ← two, ← C.nu_two2]
      exact (congrArg o153732 (show (al * p) ^ 4 - 2 = 2 * (p ^ 4 - 1) by linear_combination p ^ 4 * hMulLeftLe)).trans_lt
        ((IsConstant.ofNat_mem2 2).val_mul_lt_of_lt_one C.two_ne_zero2 ((R₀.ker _).2 fun w => by rw [map_sub, map_pow, b2, map_one, one_pow, sub_self]))
    · rw [← hRewrite7, ← hCoeffEq7, hGradingEq _ 7 (by norm_num), show al ^ 7 = al ^ 2 * al ^ 5 by ring, (hAgreement2.pow 2).size_mul3]
      exact ((congrArg o153732 e).trans ((hAgreement2.pow 2).size_mul3 r)).trans_le (mul_le_mul_of_nonneg_left first_index_card_le_two_pow_T (val_nonneg2 _))
  rw [LocalConfiguration, ← hx, ← hz]
  exact ⟨fin M.replaceActivityBit M.cp (r1 _ u1 R₀) (r2 _ shifted_power_root_bound R₀) M.ha M.coefficient_bounds2.1, fin (x := C.z) (y := 1) (z := C.x * encoding_of_combined_input K (a 1)) M.cl M.countable_algebraicClosure_rat
    (r1 _ hLeMul3 R₀) (r2 _ reindexRat R₀) (by linear_combination M.hc) M.coefficient_bounds2.2⟩

theorem exists_strictly_smaller_approx_radius : LocalRadiusBounds := fun K F _ _ _ _ _ _ D a la h2 h c n =>
  ⟨_, Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num), controlled_approx_upgrade_of_half K F D a la h2 h c n⟩
theorem controlled_approx_upgrade_of_lt_half : ControlledApproxUpgradeBelowHalf := fun K F _ _ _ _ _ _ D a la h2 h c _ hr ⟨⟨k, x, a1, a2, a3⟩, k', x', b1, b2, first_index_card_le_two_pow_T⟩ =>
  controlled_approx_upgrade_of_half K F D a la h2 h c ⟨⟨k, x, a1, a2, fun w hw c hc => a3 w hw c (hr.le.trans hc)⟩,
    k', x', b1, b2, fun w hw c hc => first_index_card_le_two_pow_T w hw c (hr.le.trans hc)⟩

end ArithmeticCore.GaussNorm
