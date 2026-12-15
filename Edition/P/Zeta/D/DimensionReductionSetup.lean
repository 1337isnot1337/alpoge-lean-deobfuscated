/- Reading edition
Establishes the existence of constants so that, for large x and n between x^ϑ and
x^{0.95}, admissible data yield an approximation bound involving a square root of the
block slot count.
-/

module
public import P.Zeta.B.BaseWeightsAndAdmissibleData
public import P.Zeta.D.DisjointCopyReplication
public import P.Zeta.M.MainApproximationStatement
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.B.BaseParameterMonotonicity
public import P.Zeta.A.AdmissibleRegimeErrorAndNormBounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base.DimensionReduction2

open ZetaTheory.Base ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.DefectVanishesOn

open Classical

theorem dimension_scaled_bound_exists : ∀ C₀ C xValue : ℝ, 0 < C₀ → 0 < C → ∃ C' : ℝ, 0 < C' ∧ ∀ ϑ A : ℝ, 0 < ϑ → ∀ K : ℕ,
    ∃ c₀ : ℕ, ∀ (ce : ℕ) (B : ℝ), ∃ x₁ : ℝ,
    ∀ (x : ℝ) (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (h η ε Θ U β : ℝ) (n κ tetrahedralNumber N q q₁ : ℕ) [NeZero q] [NeZero q₁],
      x₁ ≤ x → ProfileFamilyConstruction.ProfileScaleHypotheses ce c₀ B x sc h → ε = (n : ℝ) ^ (-(2 * C₀ + 8)) → κ = ⌈ε⁻¹ ^ 2⌉₊ →
      x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → n ≤ sc.n → sc.n ≤ 2000 * n →
      x ≤ Θ → Θ ^ c₀ ≤ sc.T → Real.log tetrahedralNumber ≤ xValue * n * Real.log n →
      sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U → U ≤ 2 / 5 * sc.T ^ (1 / 1000 : ℝ) →
      1 ≤ N → Θ ^ (2 * K) ≤ N → (N : ℝ) ≤ Θ ^ (2 * K + 1) →
      BlockApproximationData w sc h η β n (Fin κ) q q₁ (fun α => bandBlockWeight η n α.2) ⌊Real.log ε / η⌋
        (C * h * Fintype.card (Fin κ × Fin (n + 1)) * n * (Real.log tetrahedralNumber + n + Real.log (κ * n)))
        (Θ ^ K) (C * sc.T ^ (-(49 / 50 : ℝ)))
        (Real.sqrt (Fintype.card (Fin κ × Fin (n + 1)) * n * (Real.log ε⁻¹ + 2)) + (C * n ^ 3 * Real.sqrt (ε * κ) + C * PrimePowerApproximation.lowDigitSum sc 9))
        (3 * sc.n * Real.log sc.Y) U (Θ ^ (-(max A 0)))
        ((C * n ^ 3 * Real.sqrt (ε * κ) + C * PrimePowerApproximation.lowDigitSum sc 9) / Real.sqrt (Fintype.card (Fin κ × Fin (n + 1))))
        (sc.T ^ (1 / 1000 : ℝ)) 2 0 →
    Nonempty (BlockApproximationData w sc h η β n (Fin κ × Fin N) q q₁
        (indexedBandWeight η n) ⌊Real.log ε / η⌋
        (C' * h * Fintype.card (BlockSlotIndex κ N n) * n ^ 2 * Real.log n)
        ((n : ℝ) ^ 2 * Real.sqrt (Fintype.card (BlockSlotIndex κ N n)))
        (sc.T ^ (-(4 / 5 : ℝ)))
        (Real.sqrt (C' * Fintype.card (BlockSlotIndex κ N n) * n * Real.log n))
        (3 * sc.n * Real.log sc.Y) U (x ^ (-A)) ((n : ℝ) ^ (-C₀))
        (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ)))) := by
  intro C₀ C xValue hC₀ hC
  refine ⟨ZetaTheory.Base.ParameterRegime4.combinedCoeff C₀ C xValue, ZetaTheory.Base.ParameterRegime4.combinedCoeff_pos hC₀ hC, ?_⟩
  intro ϑ A hA K
  refine ⟨ZetaTheory.Base.ParameterRegime4.scaleExp C₀ K, ?_⟩
  intro ce B
  refine ⟨ZetaTheory.Base.ParameterRegime4.xThreshold3 C₀ C xValue ϑ B, ?_⟩
  intro x w sc h η ε Θ U β n κ tetrahedralNumber N q q₁ _ _ hx hS hε hκ hxn hnx _ _ hThetaAux hThetaLeT hNLeReal _ _ hN1 hN2 hNCubeLe I
  have H : ZetaTheory.Base.ParameterRegime4.ScaleParameterBounds3 C₀ C xValue ϑ B K ce x sc h ε Θ n κ tetrahedralNumber N :=
    ZetaTheory.Base.ParameterRegime4.scale_parameter_bounds_of_large_x hC₀ hC hA hx hS hε hκ hxn hnx hThetaAux hThetaLeT hNLeReal hN1 hN2 hNCubeLe
  have hCardProdFin : ((Fintype.card (Fin κ × Fin (n + 1)) : ℕ) : ℝ) = (κ : ℝ) * (n + 1) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have hM : ((Fintype.card (BlockSlotIndex κ N n) : ℕ) : ℝ) = (κ : ℝ) * N * (n + 1) := by
    simp [BlockSlotIndex, Fintype.card_prod, Fintype.card_fin]
  rw [hCardProdFin] at I
  rw [hM]
  have hδ : 0 ≤ Θ ^ (-(max A 0)) := Real.rpow_nonneg (by linarith [H.one_le_theta]) _
  have hδ₁ : 0 ≤ (C * n ^ 3 * Real.sqrt (ε * κ) + C * PrimePowerApproximation.lowDigitSum sc 9) / Real.sqrt ((κ : ℝ) * (n + 1)) :=
    div_nonneg (add_nonneg (mul_nonneg (mul_nonneg hC.le (by positivity)) (Real.sqrt_nonneg _))
      (mul_nonneg hC.le H.low_digit_sum_nonneg2)) (Real.sqrt_nonneg _)
  have hThetaPowSqLeN : (Θ ^ K) ^ 2 ≤ (N : ℝ) := by rw [← pow_mul, mul_comm]; exact hN2
  obtain ⟨I₁, -⟩ := ZetaTheory.DefectVanishesOn.BlockApproximationData.replicate2 H.approxRegime_h_T_sq N hN1 H.theta_pow_le_T2 H.N_le_T H.weighted_log_term_le_h_T_sq_div hThetaPowSqLeN H.one_le_combined_error_sum hδ hδ₁ I
  obtain ⟨I₂, -⟩ := ZetaTheory.Base.BlockApproximationData.mono I₁ H.height_bound_or_degenerate H.log_weighted_error_le_sq_mul_sqrt H.scaled_remainder_le_neg_rpow H.error_le_sqrt_const_mul_n_log_n le_rfl le_rfl
    (H.theta_rpow_neg_max_le_x_rpow_neg A) H.normalized_error_le_n_rpow_neg_C0 H.N_mul_two_le_T_rpow_inv_hundred H.N_mul_zero_le_T_rpow_neg_half
  exact ⟨I₂⟩

end ZetaTheory.Base.DimensionReduction2
