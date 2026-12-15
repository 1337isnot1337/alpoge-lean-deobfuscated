/- Reading edition
Proves the permutation edge expansion statement by unpacking bounded predicates and tensor
data for the quadruple and its derivation.
-/

import P.Arithmetic.P.PairedQuadraticErrorElimination
import P.Arithmetic.O.OcticErrorExpansionAndRootLifting
import P.Arithmetic.C.CoordinateBoundsFromCrossPairEstimate

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

theorem permutationEdgeExpansion_holds : PairingCriterionOfControlledApprox := by
  rintro K F _ _ _ _ _ _ D a la h2 hR ⟨⟨v, v1, v2, v3⟩, -⟩ ⟨⟨k₁, x₁, hFirstProduct, hSecondProduct, hDeltaLe4⟩, k₂, x₂, fourCoordinateTensor, hWidthLe, hDepthLe⟩
  haveI := hR.residue_structure
  obtain ⟨C, hx, hz, -⟩ := hR.exists_curveData h2
  have two : ((2 : nuUnitBall K (a 1)) : F) = 2 := map_ofNat (nuUnitBall K (a 1)).subtype 2
  have mem_roots_map_of_eval_eq_zero : ∀ (c : K) (n : ℕ), n ≠ 0 → ‖c ^ n - 2‖ < 1 / 2 → ∃ g : nuUnitBall K (a 1), IsConstant g ∧ (g : F) = algebraMap K F c ∧
      o153732 g = ‖c‖ ∧ o153732 (g ^ n) = o153732 (2 : nuUnitBall K (a 1)) := fun c n hn h => by
    have := IsUltrametricDist.norm_add_le_max (c ^ n - 2) 2
    rw [sub_add_cancel, norm_pow, h2] at this
    obtain ⟨g, a1, a2, a3⟩ : ∃ g : nuUnitBall K (a 1), IsConstant g ∧ (g : F) = algebraMap K F c ∧ o153732 g = ‖c‖ :=
      ⟨constOfNormLeOne c ((pow_le_one_iff_of_nonneg (norm_nonneg _) hn).1
        (this.trans (max_le (h.le.trans (by norm_num)) (by norm_num)))), bounded_scalar_is_constant _ _, rfl, size_bounded_scalar _ _⟩
    refine ⟨g, a1, a2, a3, val_eq_of_sub_lt ?_⟩
    rw [← nu_algebra_map (t := a 1), map_sub, map_pow, map_ofNat, ← a2, ← two] at h
    rw [C.nu_two2]; exact h
  have un : ∀ c : K, ‖c - 1‖ < 1 → ∃ g : nuUnitBall K (a 1), IsConstant g ∧ (g : F) = algebraMap K F c := fun c h => by
    have := IsUltrametricDist.norm_add_le_max (c - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact ⟨constOfNormLeOne c (this.trans (max_le h.le le_rfl)), bounded_scalar_is_constant _ _, rfl⟩
  obtain ⟨ω, mulTable, hω⟩ := (IsConstant.ofNat_mem2 2 : IsConstant (2 : nuUnitBall K (a 1))).root4 (n := 16) (by norm_num)
  obtain ⟨w, hw⟩ : ∃ w, w = ω ^ 2 := ⟨_, rfl⟩
  have netParams : IsConstant w := hw ▸ mulTable.pow 2
  have valuation_eight_eq : w ^ 8 = 2 := by rw [hw, ← hω]; ring
  have w0 : w ≠ 0 := by rintro rfl; exact C.two_ne_zero2 (by simpa using valuation_eight_eq.symm)
  have hGradingMax : max (twoPowNeg (7 / 4)) 0 = o153732 (w ^ 14) := by
    rw [max_eq_left (twoPowNeg_pos _).le, hw, ← pow_mul, size_pow,
      pow_eq_twoPowNeg (val_nonneg2 _) (by rw [← size_pow, hω, C.nu_two2]) (7 / 4) (2 * 14) (by norm_num)]
  have fr : ∀ {g : nuUnitBall K (a 1)}, IsConstant g → o153732 (g ^ 4) = o153732 (2 : nuUnitBall K (a 1)) → ∃ p, IsConstant p ∧ g = w ^ 2 * p ∧ o153732 p = 1 :=
    fun {g} cg h => by
      have e : o153732 (g ^ 4) = o153732 ((w ^ 2) ^ 4) := h.trans (congrArg o153732 (by linear_combination -valuation_eight_eq))
      have e' := size_le_of_pow_le four_ne_zero e.ge
      obtain ⟨p, rfl, cp, -⟩ := (netParams.pow 2).exists_factor_of_le (size_le_of_pow_le four_ne_zero e.le)
      exact ⟨p, cp cg, rfl, le_antisymm (size_le_one _) (le_of_not_gt fun b => e'.not_gt ((netParams.pow 2).val_mul_lt_of_lt_one (pow_ne_zero 2 w0) b))⟩
  obtain ⟨μ, hMuAux, hSumEq11, hMuFixedPointFree, hSecondBound3⟩ := mem_roots_map_of_eval_eq_zero v 8 (by norm_num) v1
  replace hSecondBound3 := hSecondBound3.trans (congrArg o153732 valuation_eight_eq.symm)
  have hProductEstimate4 : o153732 μ = o153732 w := le_antisymm (size_le_of_pow_le (by norm_num) hSecondBound3.le) (size_le_of_pow_le (by norm_num) hSecondBound3.ge)
  have p0 : 0 < o153732 μ := (size_pos_of_ne_zero w0).trans_eq hProductEstimate4.symm
  have hμ : o153732 μ < 1 := lt_of_pow_lt_pow_left₀ 8 zero_le_one (by rw [← size_pow, hSecondBound3, valuation_eight_eq, C.nu_two2]; norm_num)
  rw [← hMuFixedPointFree, ← hSumEq11, secondMinusOne, ← hz] at v2
  rw [← hMuFixedPointFree, ← hSumEq11, diffZeroOne, ← hx] at v3
  replace v2 : o153732 (C.z - 1 - μ * (1 + encoding_of_combined_input K (a 1))) < o153732 μ := v2.nu2 h2 p0
  replace v3 : o153732 (C.x - encoding_of_combined_input K (a 1) - μ * (1 + encoding_of_combined_input K (a 1))) < o153732 μ := v3.nu2 h2 p0
  have m1 : o153732 (C.z - 1) ≤ o153732 μ := (congrArg o153732 (by ring)).trans_le (val_add_le2 v2.le (size_mul_le_left μ (1 + encoding_of_combined_input K (a 1))))
  have rho_inv_mul_rho : o153732 (C.x - encoding_of_combined_input K (a 1)) ≤ o153732 μ := (congrArg o153732 (by ring)).trans_le (val_add_le2 v3.le (size_mul_le_left μ (1 + encoding_of_combined_input K (a 1))))
  obtain ⟨b, hb, -⟩ := hMuAux.exists_factor_of_le m1
  obtain ⟨b', hb', -⟩ := hMuAux.exists_factor_of_le rho_inv_mul_rho
  obtain ⟨K₁, c1, e1⟩ := un k₁ hFirstProduct
  obtain ⟨K₂, finiteness_branch_of_auxiliary_results, e2⟩ := un k₂ fourCoordinateTensor
  obtain ⟨X₁, slotLabels, e3, -, hLeU⟩ := mem_roots_map_of_eval_eq_zero x₁ 4 (by norm_num) hSecondProduct
  obtain ⟨X₂, widthFactor, hEstimate12, -, u4⟩ := mem_roots_map_of_eval_eq_zero x₂ 4 (by norm_num) hWidthLe
  obtain ⟨p, cp, rfl, hNormLeR⟩ := fr slotLabels hLeU
  obtain ⟨q, countable_algebraicClosure_rat, rfl, hPolar⟩ := fr widthFactor u4
  rw [← hx, ← hz, ← e1, ← e3] at hDeltaLe4
  rw [← hx, ← hz, ← e2, ← hEstimate12] at hDepthLe
  replace hDeltaLe4 : o153732 (C.x ^ 2 + K₁ * encoding_of_combined_input K (a 1) ^ 2 - w ^ 2 * p * C.z) ≤ o153732 (w ^ 14) := (hDeltaLe4.nu_le_max_of_le h2).trans_eq hGradingMax
  replace hDepthLe : o153732 (C.z ^ 2 + K₂ * 1 ^ 2 - w ^ 2 * q * (C.x * encoding_of_combined_input K (a 1))) ≤ o153732 (w ^ 14) := (hDepthLe.nu_le_max_of_le h2).trans_eq hGradingMax
  obtain ⟨r, hr, -⟩ := (netParams.pow 14).exists_factor_of_le hDeltaLe4
  obtain ⟨s, hs, -⟩ := (netParams.pow 14).exists_factor_of_le hDepthLe
  obtain ⟨hOneLeZ2, topGram, al, f1, f2, d1, d2, d3, twice_combined_width_bound, combined_cost_le_second_height, g1, g2, hComp10, hComp11, hSizeBound9, hGLe4, hDoubleG⟩ := C.quadratic_relation_bounds (a := b) (b := b') (s := s) hMuAux
    (by linear_combination hb) (by linear_combination hb')
    (hMuAux.hSteps ((congrArg o153732 (by linear_combination -hb)).trans_lt v2))
    (hMuAux.hSteps ((congrArg o153732 (by linear_combination -hb')).trans_lt v3)) netParams valuation_eight_eq hProductEstimate4 cp countable_algebraicClosure_rat c1 finiteness_branch_of_auxiliary_results hNormLeR hPolar hr
    (by linear_combination hs)
  obtain ⟨one_le_y, y2, -, -, hFirstCond, hSum8, hCubic, hEstimate3⟩ := exists_exact_twisted_quadratics C d1 d2 d3 twice_combined_width_bound combined_cost_le_second_height g1 g2 hComp10 (rho_inv_mul_rho.trans_lt hμ) (m1.trans_lt hμ) hComp11 hSizeBound9 hGLe4 hDoubleG
  refine representation_of_paired_quadratics a hR.1.one one_le_y y2 al (congrArg Subtype.val hFirstCond) (congrArg Subtype.val hSum8)
    ((congrArg Subtype.val hComp10).trans two) ?_ ?_
  · rw [← hx, ← hz]; exact congrArg Subtype.val hCubic
  · rw [← hx, ← hz]; exact congrArg Subtype.val hEstimate3

end ArithmeticCore.GaussNorm
