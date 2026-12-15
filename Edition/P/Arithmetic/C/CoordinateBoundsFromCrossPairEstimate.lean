/- Reading edition
Uses the cross-pair approximation estimate and a local coordinate expansion to derive
integral coordinate bounds and a quadratic approximation with error at most 2⁻¹ᐟ².
-/

import P.Arithmetic.C.ConstantElementsAndUnitStep
import P.Arithmetic.C.CharTwoQuadraticIdentityAndScaleCase

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

theorem pow_eq_twoPowNeg {f : ℝ} (hAtZero3 : 0 ≤ f) (h : f ^ 16 = 1 / 2) (q : ℝ) (m : ℕ) (e : q * (16 : ℕ) = m) : f ^ m = twoPowNeg q :=
  (pow_left_inj₀ (pow_nonneg hAtZero3 m) (twoPowNeg_pos q).le (by norm_num : 16 ≠ 0)).1 (by
    rw [dyadic_scale_pow_of_mul_eq q 16 m e, ← h, ← pow_mul, ← pow_mul, mul_comm])

theorem coordinate_bounds_of_cross_pair : CoordinateBoundsFromCrossPair := by
  rintro hSp K F _ _ _ _ _ _ D a la h2 hR ⟨α, v₁, v₂, ρ, s, hα, h1, h3, h4, h5, h6, h7, hAuxBound⟩
  haveI := hR.residue_structure
  obtain ⟨C, hx, hz, hp, hz', h12⟩ := hR.exists_curveData h2
  have s1 : secondMinusOne a = (C.z - 1 : nuUnitBall K (a 1)) := by rw [secondMinusOne, ← hz]; rfl
  have s2 : diffZeroOne a = (C.x - encoding_of_combined_input K (a 1) : nuUnitBall K (a 1)) := by rw [diffZeroOne, ← hx]; rfl
  have hFirstBound4 : ‖v₂‖ ≤ max ‖v₁‖ ‖ρ‖ := by
    have := IsUltrametricDist.norm_add_le_max v₁ (v₂ - v₁)
    rw [add_sub_cancel, norm_sub_rev] at this
    exact this.trans (max_le_max le_rfl h4)
  have hRhoAux6 : ‖ρ‖ < 1 := lt_of_not_ge fun b => by
    have b1 := (IsUltrametricDist.norm_add_le_max 1 v₂).trans
      (max_le (norm_one.le.trans b) (hFirstBound4.trans (max_le (h3.le.trans b) le_rfl)))
    have b2 := congrArg norm h5
    rw [norm_pow, norm_mul, norm_mul] at b2
    have first_index_card_le_two_pow_T : ‖α‖ * ‖v₁‖ < 1 := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (h1.trans h3) h3.le
    nlinarith [mul_le_mul_of_nonneg_left b1 (mul_nonneg (norm_nonneg α) (norm_nonneg v₁))]
  have sampleDegrees := hFirstBound4.trans_lt (max_lt h3 hRhoAux6)
  have hSevenMulLe := h7.nu2 h2 one_pos
  have lift : ∀ c : K, ‖c‖ ≤ 1 → ∃ g : nuUnitBall K (a 1), IsConstant g ∧ (g : F) = algebraMap K F c ∧ o153732 g = ‖c‖ :=
    fun c h => ⟨constOfNormLeOne c h, bounded_scalar_is_constant _ _, rfl, size_bounded_scalar _ _⟩
  obtain ⟨μ, hMuAux, hSumEq11, hMuFixedPointFree⟩ := lift v₁ h3.le
  obtain ⟨ν, hMuBound, indexMap, hLiftAux8⟩ := lift v₂ sampleDegrees.le
  obtain ⟨r, cr, invLogPow, hProd5⟩ := lift ρ hRhoAux6.le
  obtain ⟨β, cβ, eβ, nβ⟩ := lift α (h1.trans h3).le
  obtain ⟨S, rfl⟩ : ∃ S : nuUnitBall K (a 1), (S : F) = s := ⟨⟨s, (pow_le_one_iff_of_nonneg (nu_nonneg _) two_ne_zero).1 (by
    rw [← nu_pow]; simpa using ad hSevenMulLe.le nu_t_le_one)⟩, rfl⟩
  have hS : o153732 (S ^ 2 - encoding_of_combined_input K (a 1)) < 1 := hSevenMulLe
  have e1 : β ^ 4 = 2 := Subtype.ext ((show (β : F) ^ 4 = 2 by rw [eβ, ← map_pow, hα, map_ofNat]).trans
    (map_ofNat (nuUnitBall K (a 1)).subtype 2).symm)
  have e2 : r ^ 2 = β * μ * (1 + ν) := Subtype.ext (show (r : F) ^ 2 = β * μ * (1 + ν) by
    rw [invLogPow, eβ, hSumEq11, indexMap, ← map_pow, h5, map_mul, map_mul, map_add, map_one])
  have e3 : C.z - 1 = μ * encoding_of_combined_input K (a 1) + ν + r * S := Subtype.ext (by rw [← s1, h6, ← hSumEq11, ← indexMap, ← invLogPow]; rfl)
  have hEstimate12 : o153732 (ν - μ) ≤ o153732 r := by
    rw [hProd5]; refine le_trans (le_of_eq ?_) h4
    rw [norm_sub_rev, ← nu_algebra_map (t := a 1), map_sub, ← hSumEq11, ← indexMap]; rfl
  have hRelBound : o153732 (C.x - encoding_of_combined_input K (a 1) - (C.z - 1)) ≤ o153732 r := by rw [s1, s2] at hAuxBound; rw [hProd5]; exact hAuxBound.nu2
  have hβ : o153732 β < o153732 μ := by rwa [nβ, hMuFixedPointFree]
  have hμ : o153732 μ < 1 := by rwa [hMuFixedPointFree]
  have hr : o153732 r ≤ o153732 μ := (lt_of_sq_lt (((congrArg o153732 e2).trans_le (size_mul_le_left _ _)).trans_lt (size_mul_lt_sq_of_lt_of_le hβ le_rfl))).le
  have m1 : o153732 (C.z - 1) ≤ o153732 μ := (congrArg o153732 (by linear_combination e3)).trans_le
    (val_add_le2 (val_add_le2 (size_mul_le_left μ (1 + encoding_of_combined_input K (a 1))) (hEstimate12.trans hr)) ((size_mul_le_left r S).trans hr))
  have hBound2_2 : o153732 (2 : nuUnitBall K (a 1)) < o153732 (μ ^ 4) := by
    rw [← e1, size_pow, size_pow]; exact pow_lt_pow_left₀ hβ (val_nonneg2 _) four_ne_zero
  obtain ⟨φ, b, δ, N⟩ := C.exists_normalization hMuAux hBound2_2.le m1 ((congrArg o153732 (by ring)).trans_le (val_add_le2 (hRelBound.trans hr) m1))
  obtain ⟨π, hProduct13, rfl⟩ := N.hLiftId.root4 two_pos
  have hπ : o153732 π < 1 := by
    have := (hMuAux.pow 4).hSteps ((congrArg o153732 N.two.symm).trans_lt hBound2_2)
    rw [← pow_mul, size_pow] at this
    exact lt_of_pow_lt_pow_left₀ _ zero_le_one (by rwa [one_pow])
  have hSix2 : r ^ 8 = (μ * π ^ 2) ^ 8 * (1 + ν) ^ 4 := by
    rw [show r ^ 8 = (r ^ 2) ^ 4 by ring, e2]; linear_combination μ ^ 4 * (1 + ν) ^ 4 * (e1 + N.two)
  have hSeven := size_le_of_pow_le (by norm_num) ((congrArg o153732 hSix2).trans_le (size_mul_le_left _ _))
  obtain ⟨j, basisVec2, -⟩ := (hMuAux.mul N.hLiftId).exists_factor_of_le hSeven
  obtain ⟨w, hEvalSingle, netParams, -⟩ := (hMuAux.mul N.hLiftId).exists_factor_of_le (hEstimate12.trans hSeven)
  replace netParams := netParams (hMuBound.sub2 hMuAux)
  have hProduct4 : j ^ 2 ^ 3 = (1 + ν) ^ 4 :=
    mul_left_cancel₀ (pow_ne_zero 8 (mul_ne_zero N.hMuPos2 N.phi_ne_zero)) (by rw [← hSix2, basisVec2]; ring)
  have hFactorEq2 : b = 1 + encoding_of_combined_input K (a 1) + π ^ 2 * (j * S + w) :=
    mul_left_cancel₀ N.hMuPos2 (by linear_combination e3 - N.hz + hEvalSingle + S * basisVec2)
  obtain ⟨R, -⟩ := C.red [] trivial
  have hFactors3 : HasLevel 1 (j * S) := by
    have := N.ga
    have e : b - 1 - encoding_of_combined_input K (a 1) - π ^ 2 * w = π ^ 2 * (j * S) := by linear_combination hFactorEq2
    obtain ⟨y, hy, -, gy⟩ := N.hLiftId.exists_factor_of_le ((congrArg o153732 e).trans_le (size_mul_le_left _ _))
    rw [mul_left_cancel₀ N.phi_ne_zero (e.symm.trans hy)]; exact gy 1 (by gg)
  obtain ⟨b', c, r', n, Q, M⟩ := N.exists_next_step hμ hπ hProduct13 netParams hFactors3 hFactorEq2 ((R.ker _).2 fun v => by
    have a1 := congrArg (R.ρ v) hProduct4
    have a2 := R.z hS v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at a1 a2 ⊢
    rw [R.z (hLiftAux8.trans_lt sampleDegrees), add_zero, one_pow] at a1
    rw [ReductionSystem.pow_two_pow_injective (R.G v) 3 (R.ρ v j) 1 (by rw [a1, one_pow]), one_mul, a2])
  have l1 : C.z - 1 - μ * (1 + encoding_of_combined_input K (a 1)) = μ * (π * (π * (j * S + w))) := by linear_combination N.hz + μ * hFactorEq2
  have routing_lower_bound : C.x - encoding_of_combined_input K (a 1) - μ * (1 + encoding_of_combined_input K (a 1)) = μ * (π * (π * (j * S + w + δ))) := by
    linear_combination N.hx + μ * hFactorEq2
  have routing_index_count_le_two_pow_T : ∀ {y z : nuUnitBall K (a 1)}, y = μ * (π * z) → o153732 y < o153732 μ := fun e =>
    (congrArg o153732 e).trans_lt (hMuAux.val_mul_lt_of_lt_one N.hMuPos2 ((size_mul_le_left _ _).trans_lt hπ))
  have routing_cost_le_q_mul_overflow : ∀ {y z : nuUnitBall K (a 1)}, y - μ * (1 + encoding_of_combined_input K (a 1)) = μ * (π * z) →
      StrictLe K (a 1) ((y : F) ^ 2 - (algebraMap K F v₁ * (1 + a 1)) ^ 2) (‖v₁‖ ^ 2) := fun {y z} e => by
    rw [← hMuFixedPointFree, ← hSumEq11, ← size_pow]
    exact strict_le_of_nu_lt ((congrArg o153732 (show y ^ 2 - (μ * (1 + encoding_of_combined_input K (a 1))) ^ 2 = _ by
      linear_combination (y - μ * (1 + encoding_of_combined_input K (a 1))) * e)).trans_lt
      (size_mul_lt_sq_of_lt_of_le (routing_index_count_le_two_pow_T e) (size_mul_le_left μ (π * z + 2 * (1 + encoding_of_combined_input K (a 1))))))
  obtain ⟨f1, f2, ⟨k, k', ⟨k₀, hRewrite7⟩, ⟨k₁, hSumEqK⟩, hCombined3⟩, ⟨i, ⟨i₀, chartData4⟩, hConstraint⟩, l, l', ⟨l₀, el⟩, ⟨l₁, exists_lift7⟩, hSpec12, hWeight4, hPowLe15⟩ :=
    M.fin fun k k' m ⟨k₀, hRewrite7⟩ ⟨k₁, hSumEqK⟩ cm m0 a1 a2 => by
      obtain ⟨m₀, -, nm⟩ := cm.val
      have p1 := size_pos_of_ne_zero N.hMuPos2
      obtain ⟨c, hc⟩ := hSp K F D a la h2 hR v₁ 0 k₀ k₁ (o153732 (μ * m)) (size_pos_of_ne_zero (mul_ne_zero N.hMuPos2 m0)) h3 (by simp)
        (by rw [map_zero, zero_mul, add_zero, s1]; exact routing_cost_le_q_mul_overflow l1)
        (by rw [map_zero, zero_mul, zero_mul, add_zero, s2]; exact routing_cost_le_q_mul_overflow routing_lower_bound)
        (by rw [← h12, ← hRewrite7, ← hx]; exact le_of_nu_le a1) (by rw [← hz', ← hSumEqK, ← hz]; exact le_of_nu_le a2)
        (norm_pos_iff.1 (p1.trans_eq hMuFixedPointFree))
      rw [hMuAux.size_mul3, ← hMuFixedPointFree, mul_div_cancel_left₀ _ p1.ne', nm, ← hp, ← hx, ← hz] at hc
      have b1 := hc.nu2.trans nm.ge
      have b2 := nu_sub_le_of_le (size_le_one C.p) (b1.trans (size_le_one m))
      have first_index_card_le_two_pow_T : nu2 K (a 1) ((C.x : F) * C.z) = 1 := ((congrArg o153732 (mul_one (C.x * C.z)).symm).trans (C.nu_mul_eq_of_residues_ne_zero fun R v => by
        rw [map_mul, M.residue_x_eq_T, M.residue_z_eq_one, mul_one]; exact CharTwoValuedField.t_ne_zero (R.reduced_theta_diff_mem_constants v))).trans size_one4
      rw [sub_sub_cancel, mul_assoc, nu_algebra_map_mul, first_index_card_le_two_pow_T, mul_one] at b2
      exact ⟨constOfNormLeOne c b2, bounded_scalar_is_constant _ _, b1⟩
  rw [size_pow] at f1 hCombined3 hConstraint hPowLe15
  rw [pow_eq_twoPowNeg (val_nonneg2 _) f1 (7 / 4) 28 (by norm_num)] at hCombined3
  rw [pow_eq_twoPowNeg (val_nonneg2 _) f1 (3 / 2) 24 (by norm_num)] at hConstraint
  rw [pow_eq_twoPowNeg (val_nonneg2 _) f1 (1 / 2) 8 (by norm_num)] at hPowLe15
  have two : ((2 : nuUnitBall K (a 1)) : F) = 2 := map_ofNat (nuUnitBall K (a 1)).subtype 2
  refine ⟨⟨⟨v₁, ?_, ?_, ?_⟩, ⟨_, h7⟩, ⟨k₀, k₁, ?_⟩, i₀, ?_⟩, l₀, l₁, ?_, ?_, ?_⟩
  · rw [← nu_algebra_map (t := a 1), map_sub, map_pow, map_ofNat, ← hSumEq11, ← two]; exact f2
  · rw [s1, ← hMuFixedPointFree, ← hSumEq11]; exact strict_le_of_nu_lt (routing_index_count_le_two_pow_T l1)
  · rw [s2, ← hMuFixedPointFree, ← hSumEq11]; exact strict_le_of_nu_lt (routing_index_count_le_two_pow_T routing_lower_bound)
  · rw [← hz, ← hRewrite7, ← hSumEqK]; exact le_of_nu_le hCombined3
  · rw [← hp, ← hx, ← hz, ← chartData4]; exact le_of_nu_le hConstraint
  · rw [← nu_algebra_map (t := a 1), map_sub, map_one, ← el]; exact hSpec12
  · rw [← nu_algebra_map (t := a 1), map_sub, map_pow, map_ofNat, ← exists_lift7, ← two]; exact hWeight4
  · rw [← hx, ← hz, ← el, ← exists_lift7]; exact le_of_nu_le hPowLe15

end ArithmeticCore.GaussNorm
