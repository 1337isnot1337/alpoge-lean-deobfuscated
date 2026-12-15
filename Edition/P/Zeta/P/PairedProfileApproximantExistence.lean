/- Reading edition
Given the band approximant hypothesis and two profile families within prescribed bounds at
different base indices, constructs an approximant whose error involves the square root of
the layer count times the index cardinality.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.H.HalfThresholdWittInputs
public import P.Zeta.H.HalfThresholdUnselectedFactor
public import P.Zeta.H.HalfThresholdBoxApproximation
public import P.Zeta.H.HalfThresholdValuationDominance
public import P.Zeta.H.HalfThresholdShiftComparison
public import P.Zeta.H.HalfThresholdAsymptoticMonotonicity
public import P.Zeta.A.ActionComparisonCalculus

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

open Classical

theorem exists_paired_family_approximant (hH : BandApproximantExists) : ∃ (threshold3 : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, threshold3 ≤ ce → ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (q q₁ q₁' q₂ q₃ : ℕ) [NeZero q] [NeZero q₁] [NeZero q₁'] [NeZero q₂] [NeZero q₃] (a b : σ → WeightSystem)
      (m r : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ Condition const2 em : ℝ),
    ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h → BandScaleBounds c Θ sc h η (Fintype.card σ) → (m : ℝ) ≤ sc.n → (r : ℝ) ≤ sc.n →
    (∀ α, (a α).withinBounds m 0 (topScaleIndex η)) → (∀ α, (b α).withinBounds r k₀ ⌈Real.log 2 / η⌉) → k₀ ≤ 0 →
    Real.exp (-(k₀ * η)) ≤ Θ → (q₁ : ℝ) * sc.T ^ 10 ≤ q → (q₂ : ℝ) * sc.T ^ 10 ≤ q →
    (q₁' : ℝ) * sc.T ^ 10 ≤ q₁ → (q₁' : ℝ) * sc.T ^ 10 ≤ q₂ → (q₃ : ℝ) * sc.T ^ 10 ≤ q₁' → sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₃ →
    Real.log q ≤ Θ → 1 ≤ R → R ≤ Θ → Nonempty σ → 0 ≤ D → D ≤ h * sc.T → Condition = sc.T ^ (1 / 1000 : ℝ) → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ δ₁ → 0 ≤ em → 0 ≤ const2 → 0 ≤ e → e ≤ 1 → const2 ≤ sc.T ^ (1 / 100 : ℝ) →
    ProfileComparisonData w sc h η σ q q₁ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ Condition const2 em →
    Nonempty (SplitProfileComparisonData w sc h η σ q q₂ q₃ a b (1 / 2) (1 / 2) (D + sc.T ^ c) (R + Θ ^ C)
      (o + sc.T ^ (-(9 / 10 : ℝ))) (C * Real.sqrt ((m + 1) * Fintype.card σ)) (e + PrimePowerApproximation.lowDigitSum sc 9) (3 * sc.n * Real.log sc.Y) (U - c * Real.log sc.T) (δ + PrimePowerApproximation.lowDigitSum sc 9)
      (C * δ₁ + C * em + PrimePowerApproximation.lowDigitSum sc 9) Condition (const2 + 20) em) := by
  obtain ⟨firstOffset, C₁, h₁⟩ := HalfThresholdStage.witt_polynomial_inputs_of_band_approximant hH
  obtain ⟨secondOffset, C₂, h₂⟩ := HalfThresholdStage.unselected_factor_le_mul_sqrt_card hH
  obtain ⟨thirdOffset, h₃⟩ := HalfThresholdStage.lower_upper_stack_approximation_bound hH
  obtain ⟨fourthOffset, h₄⟩ := HalfThresholdStage.uniform_fibers_bound_of_band_approximant hH
  obtain ⟨fifthOffset, C₅, h₅⟩ := HalfThresholdStage.half_stack_approximation_bound hH
  obtain ⟨finalOffset, h₆⟩ := HalfThresholdStage.asymp_monotone_of_band_approximant hH
  refine ⟨firstOffset + secondOffset + thirdOffset + fourthOffset + fifthOffset + finalOffset, max (max C₁ C₅) (max C₂ 1), (le_max_right C₂ 1).trans (le_max_right _ _), fun ce hce => ?_⟩
  obtain ⟨c₁, k₁⟩ := h₁ ce (by omega)
  obtain ⟨c₂, k₂⟩ := h₂ ce (by omega)
  obtain ⟨c₃, k₃⟩ := h₃ ce (by omega)
  obtain ⟨c₄, k₄⟩ := h₄ ce (by omega)
  obtain ⟨cFive, hCFive⟩ := h₅ ce (by omega)
  obtain ⟨c₆, hCSix⟩ := h₆ ce (by omega)
  refine ⟨c₁ + c₂ + c₃ + c₄ + cFive + c₆, ?_⟩
  intro Θ B x w sc h η σ _ _ q q₁ q₁' q₂ q₃ _ _ _ _ _ a b m r k₀ D R o ν e U δ δ₁ Condition const2 em
    x1 hThetaEq14 cubic_constant_bound_le_n Delta_le_v_zero_mul_two_pow_T n_pos n_le_T scaled_h_le_C_zero_mul_capacity scaled_C_sq_le_C_zero scaled_C_sq_bound_le_C_zero_aux constant_sum_mul_n_le_D triple_T_pow_le_two_pow_l_succ scaled_index_count_le_v three_quarter_pow_mul_l_capacity_le_v C_two_mul_v_zero_le_v C_two_mul_v_le_two_pow_T triple_T_pow_le_combined_count ambient_mul_combined_count_le_v three_quarter_pow_mul_count_le_v encoding_length_le_T encoding_length_sq_le_z_pow C_three_le_z log_T_add_two_pow_le_lam scaled_n_add_log_sq_le_kt W_three_encoding_cost_le_v half_T_encoding_cost_le_v C_three_mul_v_zero_le_v z_sq_mul_lam_mul_v_le_two_pow_T two_le_encoding_length hEncodingAux hEncodingBound hOneLeXCube hEncodingFinal Y
  have H : HalfThresholdStage.satisfiesStageHypotheses ce (c₁ + c₂ + c₃ + c₄ + cFive + c₆) Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁
      Condition const2 em :=
    ⟨x1, hThetaEq14, cubic_constant_bound_le_n, Delta_le_v_zero_mul_two_pow_T, n_pos, n_le_T, scaled_h_le_C_zero_mul_capacity, scaled_C_sq_le_C_zero, scaled_C_sq_bound_le_C_zero_aux, constant_sum_mul_n_le_D, triple_T_pow_le_two_pow_l_succ, scaled_index_count_le_v, three_quarter_pow_mul_l_capacity_le_v, C_two_mul_v_zero_le_v, C_two_mul_v_le_two_pow_T, triple_T_pow_le_combined_count, ambient_mul_combined_count_le_v, three_quarter_pow_mul_count_le_v, encoding_length_le_T, encoding_length_sq_le_z_pow, C_three_le_z, log_T_add_two_pow_le_lam, scaled_n_add_log_sq_le_kt, W_three_encoding_cost_le_v, half_T_encoding_cost_le_v, C_three_mul_v_zero_le_v, z_sq_mul_lam_mul_v_le_two_pow_T, two_le_encoding_length, hEncodingAux, hEncodingBound, hOneLeXCube, hEncodingFinal⟩
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hThetaEq14.ge
  obtain ⟨hLower, upperFamily, hRootPow, hRangeAux, hApproxDist⟩ := k₃ _ (by omega) Θ B x w sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o ν e U δ δ₁ Condition const2 em H Y
  exact ⟨{
    y := PrimePowerApproximation.thresholdLift (1 / 2) (fun _ : σ => q₂) Y.y
    rat := TransferCertificate.pathApprox_mono (k₁ _ (by omega) Θ B x w sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o ν e U δ δ₁ Condition const2 em H Y)
      (by have := Real.rpow_le_rpow_of_exponent_le hΘ ((le_max_left C₁ C₅).trans (le_max_left _ (max C₂ 1))); linarith) le_rfl le_rfl
    norm_le_of_boundedBy := (k₂ _ (by omega) Θ B x w sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o ν e U δ δ₁ Condition const2 em H Y).trans
      (mul_le_mul_of_nonneg_right ((le_max_left C₂ 1).trans (le_max_right _ _)) (Real.sqrt_nonneg _))
    controlled_approx_of_same_point := ⟨hLower, upperFamily, hRootPow, hRangeAux, hApproxDist⟩
    abv := k₄ _ (by omega) Θ B x w sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o ν e U δ δ₁ Condition const2 em H Y
    upper := fun ζ hζ => TransferCertificate.le_mono_error2 (hCFive _ (by omega) Θ B x w sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o ν e U δ δ₁ Condition const2 em H Y ζ hζ) (by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      have h₁' := mul_le_mul_of_nonneg_right ((le_max_right C₁ C₅).trans (le_max_left _ (max C₂ 1))) z_sq_mul_lam_mul_v_le_two_pow_T
      have h₂' := mul_le_mul_of_nonneg_right ((le_max_right C₁ C₅).trans (le_max_left _ (max C₂ 1))) two_le_encoding_length
      linarith)
    mod := hCSix _ (by omega) Θ B x w sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o ν e U δ δ₁ Condition const2 em H Y }⟩

end ZetaTheory.DefectVanishesOn
