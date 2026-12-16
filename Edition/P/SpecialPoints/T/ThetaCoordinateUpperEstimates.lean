/- Reading edition
Bounds individual theta coordinates indexed by admissible singletons and combines explicit
inequalities with chart and determinant estimates to obtain the upper bound.
-/

import P.SpecialPoints.E.ExponentialChartFactorization

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ValuationMatrixBounds.ExponentialChartBounds
open PureShimura2 PureShimura2.Datum2 Matrix Complex Metric K Function
open EntrywiseAnalyticAt (blockMinGram domainActionMatrix)
open H (modularAction)
variable {F : ℕ → ℕ} {S : Scheme2} (idealUnit : N.domainAutomorphismProperties) (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (hResidueLift2 : EntrywiseAnalyticAt.SideFactorFamily) (g : GroundRelation F)

theorem theta_coord_le_factor_mul_norm {D : Datum2} {C : D.ThetaFamilyData} {i} (h : {i} ∈ C.𝒯 3) (y) : ‖C.θ 3 y i‖ ≤ productNorm C y * ‖C.θ 3 y‖ := by
  have := Finset.single_le_sum (f := fun T => ∏ i ∈ T, ‖C.θ 3 y i‖ / ‖C.θ 3 y‖) (fun T _ => by positivity) h
  rw [Finset.prod_singleton] at this
  rcases (norm_nonneg (C.θ 3 y)).eq_or_lt with e | e
  · exact (norm_le_pi_norm _ i).trans_eq (by rw [← e, mul_zero])
  · exact (div_le_iff₀ e).1 this
include idealUnit cn hResidueLift2 g

theorem up (quarterMin : EntrywiseAnalyticAt.boundedFormsVanishAtCusps) (p1 : Z.ThetaDecayBeatsPolynomial) (nm : ExplicitInequalities2 F S) (hClosed23 : ThetaModularProducts F) (cN : scaleFactor5 F) (nu : FrameDeterminantBounds F S) : DimensionUltraproduct (hxPolar F) S := fun D R b s l y hy => by
  obtain ⟨γ, i, a, hGammaSpec, q⟩ := hClosed23.at g s 0 1 (by omega) y hy
  have n := cN.at g s 1 2 (by omega) a hGammaSpec
  obtain ⟨r1, ⟨k, hK1, -, hK2, hK3, -⟩, one, -⟩ := nm.nm D 3 R s ⟨three_pos, dvd_rfl, le_iterate_of_levelPowerOperator g s 0⟩
  have u : ThetaNormTwoSided (F^[2] R) (S.C D) := nu.at g s 0 2
  generalize S.C D = C at *
  have hb := (C.base 3 three_pos dvd_rfl).1
  have : levelPowerOperator (scaleOfGrowthBound g s.1) k 1 := ⟨hK1⟩
  have : levelPowerOperator (scaleOfGrowthBound g s.1) (C.r 3) 1 := ⟨r1⟩
  refine ⟨γ, i, a, boundedCoordinates_mono hGammaSpec (iterate_le_of_scale_le g l), q, (Z.Lattice5.ratioSum_congruence_invariant hb hy i).ge.trans ?_⟩
  generalize act2 γ y = y at q ⊢
  obtain ⟨t, t0, x, hx, tr⟩ := q
  have im : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
  obtain ⟨E, hE⟩ := p1 D _ _ _ k hb hK3 1
  have hNt := (n.ht x hx t t0 _ tr).1
  have p := @growth_pos (F^[2] R) _ _ y
  have key : ∀ T ∈ C.𝒯 3, ∏ i ∈ T, ‖C.θ 3 y i‖ / ‖C.θ 3 y‖ ≤ (F^[12] R : ℕ) * Real.exp (-‖t‖) * bracket2 (F^[7] R) t := fun T hT => by
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 (one T hT)
    obtain ⟨Θ, d, hThetaD, e⟩ := exists_cusp_expansion idealUnit cn hResidueLift2 n (le_iterate_of_levelPowerOperator g s 2) (le_iterate_of_levelPowerOperator g s 6) hx (hK3 i) fun y v =>
      (norm_le_pi_norm _ i).trans ((u y v.1).1.trans (growth_le_of_norm_le v.2 (le_iterate_of_levelPowerOperator g s 9)))
    have w : ((F^[9] R : ℕ) : ℝ) * (F^[6] R : ℕ) ^ k ≤ (F^[12] R : ℕ) := by exact_mod_cast le_iterate_of_levelPowerOperator g s 12
    have z := quarterMin D k _ hK2 (show EntrywiseAnalyticAt.Control D k (C.θ 3 · i) from ⟨E ^ 2, fun y v => by
      obtain ⟨γ, -, a⟩ := hE y v
      have a1 := pow_le_pow_left₀ (norm_nonneg _) (theta_coord_le_factor_mul_norm hT y) 2
      have a0 : 0 ≤ blockMinGram D y := norm_nonneg _
      have a2 := pow_nonneg a0 k
      have a3 : 0 ≤ productNorm C y := Finset.sum_nonneg fun _ _ => by positivity
      have hNonneg : 0 ≤ ‖C.θ 3 y‖ ^ 2 * blockMinGram D y ^ k := by positivity
      refine (mul_le_mul_of_nonneg_right a1 a2).trans (le_trans ?_ (pow_le_pow_left₀ (by positivity) a 2))
      rw [mul_pow, mul_assoc, mul_pow, pow_one]
      have hLe := le_mul_of_one_le_left (add_nonneg zero_le_one hNonneg) (le_add_of_nonneg_right (norm_nonneg (act2 γ y)) : (1 : ℝ) ≤ _)
      exact mul_le_mul_of_nonneg_left (((le_add_of_nonneg_left zero_le_one).trans hLe).trans
        (le_self_pow₀ ((le_add_of_nonneg_right hNonneg).trans hLe) two_ne_zero)) (sq_nonneg _)⟩)
    have m := chartExponential_mem_closedBall (b := F^[2] R) im
    have r : (1 : ℝ) < 1 + 1 / (F^[2] R : ℕ) := lt_add_of_pos_right _ (one_div_pos.2 (Nat.cast_pos.2 (le_iterate_of_levelPowerOperator g s 2 : 1 ≤ _)))
    have A := le_exp_neg_norm_of_coordinate_bounds t0 ((hThetaD _ m).1.trans w) fun j => by
      have v : ‖chartExponential (fun j => I * t j) j‖ ≤ Real.exp (-t j) := (norm_chartExponential_apply _ j).trans_le (Real.exp_le_exp.2 (by
        rw [I_mul_im, ofReal_re]; nlinarith [t0 j, Real.pi_gt_three]))
      have z0 := (hThetaD _ (IsProductDecomp.hRowEq m j (mem_closedBall_self (zero_le_one.trans r.le)))).2 z ⟨j, update_self ..⟩
      have := dist_le_div_mul_dist_of_mapsTo_ball ((IsProductDecomp.effective_etale_lifting_of_growth d m j).mono ball_subset_closedBall) (R₂ := (F^[12] R : ℕ)) (fun w' v' => by
        beta_reduce; rw [z0, mem_closedBall_zero_iff]; exact (hThetaD _ (IsProductDecomp.hRowEq m j (ball_subset_closedBall v'))).1.trans w)
        (mem_ball_zero_iff.2 ((v.trans (Real.exp_le_one_iff.2 (neg_nonpos.2 (t0 j)))).trans_lt r))
      beta_reduce at this
      rw [z0, update_eq_self, dist_zero_right, dist_zero_right] at this
      exact this.trans (mul_le_mul (div_le_self (Nat.cast_nonneg _) r.le) v (norm_nonneg _) (Nat.cast_nonneg _))
    have B := (pow_le_pow_left₀ (norm_nonneg _) ((matrix_point_norm_two_sided n hx im).1.trans (growth_mono_norm (norm_imaginary_vector_le t))) k).trans (growth_pow_le (le_iterate_of_levelPowerOperator g s 4))
    rw [Finset.prod_singleton, div_eq_mul_inv, e _ _ im tr, mul_assoc]
    exact mul_le_mul A ((mul_le_mul B (((one_div _).ge.trans (div_le_of_le_mul₀ (norm_nonneg _) p.le (u y tr.1).2)).trans
      (growth_comp_le (hNt.trans (linear_le_growth (le_iterate_of_levelPowerOperator g s 2))) (le_iterate_of_levelPowerOperator g s 6))) (by positivity) growth_pos.le).trans (growth_mul_le (le_iterate_of_levelPowerOperator g s 7))) (by positivity) (by positivity)
  have c : (C.𝒯 3).card ≤ 2 ^ C.r 3 := (Finset.card_le_univ _).trans_eq (by simp)
  have hLeB : ((2 * F^[2] R : ℕ) : ℝ) ≤ b := Nat.cast_le.2 ((le_iterate_of_levelPowerOperator g s 3).trans (iterate_le_of_scale_le g l))
  have hBPos : (0 : ℝ) < b := Nat.cast_pos.2 ((le_iterate_of_levelPowerOperator g s 0 : 1 ≤ _).trans (iterate_le_of_scale_le g l))
  have v : ‖y‖ / b ≤ (1 + ‖t‖) / 2 := by
    rw [div_le_iff₀ hBPos]
    push_cast at hLeB
    nlinarith [norm_nonneg t]
  calc _ ≤ _ := Finset.sum_le_card_nsmul _ _ _ key
    _ ≤ (2 ^ C.r 3 : ℕ) * ((F^[12] R : ℕ) * Real.exp (-‖t‖) * (((2 * F^[7] R * F^[7] R) ^ F^[7] R : ℕ) * Real.exp ((1 + ‖t‖) / 2))) := by
      have := @growth_pos (F^[7] R) _ _ t
      rw [nsmul_eq_mul]
      exact mul_le_mul (Nat.cast_le.2 c) (mul_le_mul_of_nonneg_left (digitLinearCombo_le_scaled_half_exp (le_iterate_of_levelPowerOperator g s 7)) (by positivity)) (by positivity) (by positivity)
    _ = (2 ^ C.r 3 * F^[12] R * (2 * F^[7] R * F^[7] R) ^ F^[7] R : ℕ) * Real.exp 1 * Real.exp (-((1 + ‖t‖) / 2)) := by
      rw [mul_assoc _ (Real.exp 1), ← Real.exp_add, show 1 + -((1 + ‖t‖) / 2) = -‖t‖ + (1 + ‖t‖) / 2 by ring, Real.exp_add,
        Nat.cast_mul, Nat.cast_mul]
      ring
    _ ≤ _ := mul_le_mul ((mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le (Nat.cast_nonneg _)).trans
      (by norm_cast; exact (le_iterate_of_levelPowerOperator g s 15).trans (iterate_le_of_scale_le g l))) (Real.exp_le_exp.2 (neg_le_neg v)) (by positivity) hBPos.le

end PureShimuraBounds2.ValuationMatrixBounds.ExponentialChartBounds
