/- Reading edition
Derives the first joint condition at the iterated growth scale by applying the uniform
chart hypothesis to bounded chart data.
-/

import P.SpecialPoints.E.ExponentialChartFactorization

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ValuationMatrixBounds.ExponentialChartBounds
open PureShimura2 PureShimura2.Datum2 Matrix Complex Metric K Function
open EntrywiseAnalyticAt (blockMinGram domainActionMatrix)
open H (modularAction)
variable {F : ℕ → ℕ} {S : Scheme2} (idealUnit : N.domainAutomorphismProperties) (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (hResidueLift2 : EntrywiseAnalyticAt.SideFactorFamily) (g : GroundRelation F)

include idealUnit cn hResidueLift2 g

theorem first_joint_of_inputs (cN : scaleFactor5 F) : LinearDescentOfTrivialTorsionFiber (hxPolar F) := fun D R b s l k hAdjointPairs f σ a hArgSpec h m x hx hs t t0 y tr => by
  have n := cN.at g s 0 1 (by omega) a hArgSpec
  have X := a.hCompact2.2 hx
  have : levelPowerOperator (scaleOfGrowthBound g s.1) k 0 := ⟨hAdjointPairs⟩
  have : levelPowerOperator (scaleOfGrowthBound g s.1) (Finset.univ : Finset (Fin a.m)).card 0 := ⟨(a.ind.fintype_card_le_finrank.trans_eq (by simp)).trans s.2.1.1⟩
  have hSigmaNonneg : 0 ≤ σ := (mul_nonneg_iff_of_pos_right growth_pos).1 ((norm_nonneg _).trans (m x X))
  have im : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
  obtain ⟨Θ, d, hThetaSpec, e⟩ := exists_cusp_expansion idealUnit cn hResidueLift2 n (le_iterate_of_levelPowerOperator g s 1) (le_iterate_of_levelPowerOperator g s 4) hx h fun y v =>
    (m y v.1).trans (mul_le_mul_of_nonneg_left (growth_le_of_norm_le v.2 (le_iterate_of_levelPowerOperator g s 8)) hSigmaNonneg)
  have w : ((F^[8] R : ℕ) : ℝ) * (F^[4] R : ℕ) ^ k ≤ (F^[9] R : ℕ) := by exact_mod_cast le_iterate_of_levelPowerOperator g s 9
  have e0 := e 0 x (fun _ => le_rfl) ⟨X, by simp [Datum2.e2, Datum2.NilpotentConeData.coordVal, ad]⟩
  rw [show chartExponential (0 : Fin a.m → ℂ) = 1 from funext fun j => by simp [chartExponential, Siegel2.ex]] at e0
  have hNormBound := (matrix_point_norm_two_sided n hx (z := 0) fun _ => le_rfl).1.trans (growth_le_of_norm_le (a := 0) (by simp) (le_iterate_of_levelPowerOperator g s 4))
  obtain ⟨p, p1, -, hpSpec⟩ := IsProductDecomp.exists_rotated_point_large_value (chartExponential fun j => I * t j) (Real.exp_pos (-(2 * ‖t‖))) (Real.exp_le_one_iff.2 (by simp)) (fun j => by
      rw [norm_chartExponential_apply, I_mul_im, ofReal_re, Real.exp_le_exp, Real.exp_le_one_iff]
      constructor <;> nlinarith [t0 j, Real.pi_pos, Real.pi_le_four, (le_abs_self _).trans (norm_le_pi_norm t j)])
    Finset.univ (F^[12] R) Θ (σ * (F^[9] R : ℕ)) (le_iterate_of_levelPowerOperator g s 12) (add_le_add le_rfl (one_div_le_one_div_of_le
      (Nat.cast_pos.2 (le_iterate_of_levelPowerOperator g s 1 : 1 ≤ _)) (Nat.cast_le.2 (le_iterate_of_levelPowerOperator g s 12)))) d
    (fun q v => (hThetaSpec q v).1.trans ((mul_assoc ..).trans_le (mul_le_mul_of_nonneg_left w hSigmaNonneg))) (by
      calc _ ≤ R * (‖Θ 1‖ * (F^[4] R : ℕ) ^ k) * (F^[9] R : ℕ) := by
            gcongr
            exact hs.trans (by rw [e0]; gcongr)
        _ = (R * F^[4] R ^ k * F^[9] R : ℕ) * ‖Θ 1‖ := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_iterate_of_levelPowerOperator g s 12)) (norm_nonneg _))
  have hIterBound : F^[12] R ^ 12 ^ (Finset.univ : Finset (Fin a.m)).card ≤ F^[13] R := le_iterate_of_levelPowerOperator g s 13
  generalize F^[12] R ^ 12 ^ (Finset.univ : Finset (Fin a.m)).card = G at p1 hpSpec hIterBound
  have : levelPowerOperator (scaleOfGrowthBound g s.1) G 13 := ⟨hIterBound⟩
  choose u v u1 hLeMul3 hEq36 using fun j => p1 j (Finset.mem_univ j)
  have hSixGLe : 6 * G ≤ F^[14] R := le_iterate_of_levelPowerOperator g s 14
  obtain ⟨α, hα, sh⟩ := (cN.at g s 14 15 (by omega) a (boundedCoordinates_mono hArgSpec (le_iterate_of_levelPowerOperator g s 14))).sh (fun j => ((6 * u j : ℕ) : ℚ) / v j) fun j =>
    height_bound_nat_div_nat (by have := u1 j; omega) (by have := u1 j; have := hLeMul3 j; omega) (by have := hLeMul3 j; omega)
  replace sh := sh _ x y tr
  obtain ⟨z, hzDef⟩ : ∃ z : Fin a.m → ℂ, z = fun j => I * t j + ((((6 * u j : ℕ) : ℚ) / v j : ℚ) : ℂ) := ⟨_, rfl⟩
  rw [← hzDef] at sh
  have hzImNonneg : ∀ j, 0 ≤ (z j).im := fun j => by rw [hzDef, add_im, ratCast_im, add_zero]; exact im j
  have hChartExpEq : chartExponential z = p := funext fun j => by
    rw [hEq36, chartExponential, chartExponential, Siegel2.ex, Siegel2.ex, IsProductDecomp.seq2, ← exp_nat_mul, ← exp_add, hzDef]
    congr 1
    push_cast
    ring
  have t1 := (n.ht x hx t t0 y tr).2
  have hyNonneg := norm_nonneg y
  have hzNormLe : ‖z‖ ≤ bracket2 (F^[1] R + 6) y := le_trans ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
    have a1 : ((6 * u j : ℕ) : ℝ) / v j ≤ 6 := div_le_of_le_mul₀ (by positivity) (by positivity) (by have := u1 j; norm_cast; omega)
    rw [hzDef]
    refine (norm_add_le _ _).trans ?_
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, norm_div, Complex.norm_natCast, Complex.norm_natCast, Nat.cast_add, Nat.cast_ofNat]
    linarith [(norm_le_pi_norm (fun j => I * t j) j).trans (norm_imaginary_vector_le t)]) (linear_le_growth (by omega))
  have B := tensorPow_le (k := k) ((matrix_point_norm_two_sided n hx hzImNonneg).2.trans (mul_le_mul_of_nonneg_right (growth_comp_le hzNormLe (le_iterate_of_levelPowerOperator g s 6)) (norm_nonneg _))) (norm_nonneg (Θ (chartExponential z)))
  rw [← e z _ hzImNonneg sh, hChartExpEq] at B
  have c : ((F^[15] R * F^[15] R + G * (2 * F^[1] R) : ℕ) : ℝ) ≤ b := Nat.cast_le.2 ((le_iterate_of_levelPowerOperator g s 17).trans (iterate_le_of_scale_le g l))
  refine ⟨α, boundedEquivariant_mono hα (iterate_le_of_scale_le g l), le_of_mul_le_mul_right ?_ (Real.exp_pos ((F^[15] R : ℕ) * (F^[15] R : ℕ) * (1 + ‖y‖)))⟩
  calc _ ≤ σ * (F^[9] R : ℕ) * Real.exp (-(2 * ‖t‖)) ^ G := by
        rw [mul_assoc, ← Real.exp_add, ← Real.exp_nat_mul]
        refine mul_le_mul (le_mul_of_one_le_right hSigmaNonneg (Nat.one_le_cast.2 (le_iterate_of_levelPowerOperator g s 9))) (Real.exp_le_exp.2 ?_) (by positivity) (by positivity)
        push_cast at c
        nlinarith [mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ 1 + ‖y‖), mul_le_mul_of_nonneg_left t1 G.cast_nonneg]
    _ ≤ G * (‖f (modularAction D α y)‖ * bracket2 (F^[6] R) y ^ k) := hpSpec.trans (mul_le_mul_of_nonneg_left B G.cast_nonneg)
    _ ≤ _ := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul ((Nat.cast_le.2 hIterBound).trans (natCast_le_growth (le_iterate_of_levelPowerOperator g s 13))) (growth_pow_le (le_iterate_of_levelPowerOperator g s 8))
          (pow_nonneg growth_pos.le k) growth_pos.le).trans ((growth_mul_le (le_iterate_of_levelPowerOperator g s 15)).trans digitLinearCombo_le_exp)) (norm_nonneg _)

end PureShimuraBounds2.ValuationMatrixBounds.ExponentialChartBounds
