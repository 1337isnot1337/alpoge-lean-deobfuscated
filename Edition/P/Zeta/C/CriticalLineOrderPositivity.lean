/- Reading edition
Proves that the group-indexed weighted zero-order function at 1/2 + γi satisfies a
positive semidefinite quadratic inequality under a layered correlation bound and share
system hypothesis.
-/

module

public import P.Zeta.L.LogDerivativeZeroExpansion
public import P.Zeta.T.TruncatedLaplaceExplicitFormula
public import P.Zeta.S.ShiftedTwistCorrelationBounds
public import P.Zeta.K.KernelIntegralLowerBound
public import P.Zeta.T.TwistedMassCauchySchwarz
public import P.Zeta.S.SmallEnergyFromFourierDecay
public import P.Zeta.P.PairingPerturbationBound
public import P.Zeta.N.NegativeFunctionalFromNonPositiveType
public import P.Zeta.T.TestFunctionPrimeCorrelationBound
public import P.Zeta.P.ParameterChoiceInequalities

@[expose] public section

namespace ZetaTheory

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem LogDerivDecomposition.zero_order_pos_semidef (D : LogDerivDecomposition sh) (hq : layeredCorrelationBound sh) (hFieldResult : ZeroEstimates.isShareSystem sh)
    (h0 : ∑ σ : G, D.weightedZeroMultiplicity 0 σ = 0) (γ : ℝ) : isPositiveType (D.weightedZeroMultiplicity γ) := by
  by_contra hγ
  obtain ⟨ψ, hψ, κ, hκ, hKappaEstimate, T1, hT⟩ := D.exists_neg_target_of_not_pos_type h0 hγ
  obtain ⟨C0, hCZeroPos, hCZeroSpec⟩ := exists_test_function_prime_correlation_bound hq hFieldResult γ ψ hψ
  obtain ⟨groupConstant, hGroupBound⟩ := real_kernel_integral_lower_bound (G := G)
  have hA : 0 ≤ D.coefNormSum :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun σ _ => norm_nonneg _
  obtain ⟨tolerance, hTolerancePos, hToleranceBound⟩ := exists_constant_cross_term_small hκ D.coefNormSum hKappaEstimate hA
  have hOneAddAbsGammaPos : 0 < 1 + |γ| := by positivity
  obtain ⟨e2, hETwoPos, hETwoBound⟩ :=
    D.energy_small_of_fourier_decay (tolerance / (4 * (C0 * (1 + |γ|)) ^ 2)) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt (max 4 (1 / e2))
  have hFourLtM : (4 : ℝ) < m := lt_of_le_of_lt (le_max_left _ _) hm
  have hMCastPos : (0 : ℝ) < m := by linarith
  have hFourLeM : 4 ≤ m := by exact_mod_cast hFourLtM.le
  have hInvMLeETwo : 1 / (m : ℝ) ≤ e2 := by
    have h1 : 1 / e2 < m := lt_of_le_of_lt (le_max_right _ _) hm
    rw [div_lt_iff₀ hETwoPos] at h1
    rw [div_le_iff₀ hMCastPos]
    linarith
  obtain ⟨e1, he1, hEOneBound⟩ := D.energy_small_of_fourier_decay (tolerance / (4 * (C0 * m) ^ 2)) (by positivity)
  have hMinEOnePos : 0 < min e1 (1 / (4 * (m : ℝ))) := lt_min he1 (by positivity)
  obtain ⟨K0, A', C1, hK⟩ := hCZeroSpec m (min e1 (1 / (4 * (m : ℝ)))) hFourLeM hMinEOnePos (min_le_right _ _)
  obtain ⟨formulaConstant, hFormulaBound⟩ := exists_explicit_formula_comparison hFieldResult K0
  obtain ⟨ε, hε, hEightEps, δ, hδ, hTenPowEightLeT, hTAux, hfin⟩ :=
    exists_parameters_strict_inequality hκ hKappaEstimate A' C1 ((|formulaConstant| + 1 / (2 * Real.pi) * |groupConstant|) * C0)
  obtain ⟨T, hTLower, F, firstError, secondError, hFBound, hF0, hNormSq, hDecomp, hPi, hP1, hP2, hQuadraticForm⟩ :=
    hK ε δ (max hTenPowEightLeT T1) hε hEightEps hδ
  have hThresholdLeT : hTenPowEightLeT ≤ T := le_trans (le_max_left _ _) hTLower
  have hTOneLeT : T1 ≤ T := le_trans (le_max_right _ _) hTLower
  obtain ⟨hTwoEpsTLower, hFinAux⟩ := hfin T hThresholdLeT
  have hTPos : 0 < T := by linarith
  have hTwoEpsTLeT : 2 * ε * T ≤ T := by
    have h2 : 2 * ε ≤ 1 := by linarith
    calc 2 * ε * T ≤ 1 * T := mul_le_mul_of_nonneg_right h2 hTPos.le
      _ = T := one_mul T
  obtain ⟨hint, ⟨δ0, hDeltaZeroPos, hDeltaZeroBound⟩, hSizeBound⟩ := hT T (2 * ε * T) hTOneLeT hTwoEpsTLower hTwoEpsTLeT
  set u0 := 2 * ε * T with hu0
  set scale := logScaleBound u0 T with hBLe
  have hScaleNonneg : 0 ≤ scale := by
    rw [hBLe]
    unfold logScaleBound
    have : 0 ≤ T / u0 := div_nonneg hTPos.le (by linarith)
    exact mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
  set residue_eq_zero_iff10 := dampedMass T (expHalfTwist F) * mass2 T (expHalfTwist F) / Fintype.card G with hZeroCriterion
  have hMinPos : 0 < min (min δ0 (1 / 4)) (1 / (T * (|residue_eq_zero_iff10| + 1))) :=
    lt_min (lt_min hDeltaZeroPos (by norm_num)) (by positivity)
  set δ' := min (min δ0 (1 / 4)) (1 / (T * (|residue_eq_zero_iff10| + 1))) with hDeltaDef5
  have hDeltaPrimeLeDeltaZero : δ' ≤ δ0 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hDeltaPrimeLeQuarter : δ' ≤ 1 / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hDeltaPrimeLeOne : δ' ≤ 1 := by linarith
  have hDeltaTAbsLeOne : δ' * T * |residue_eq_zero_iff10| ≤ 1 := by
    have h1 : δ' ≤ 1 / (T * (|residue_eq_zero_iff10| + 1)) := min_le_right _ _
    have h2 : δ' * (T * (|residue_eq_zero_iff10| + 1)) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at h1
    have h3 : 0 ≤ δ' * T := by positivity
    nlinarith [abs_nonneg residue_eq_zero_iff10]
  have hE := D.primeSumFunctional_explicit_formula hFieldResult hTPos hMinPos hDeltaPrimeLeQuarter hFBound
  have hFormulaAtDeltaPrime := hFormulaBound T δ' F hTPos hMinPos.le hFBound hF0
  have hGroupAtDeltaPrime := hGroupBound T δ' F hTPos hMinPos hDeltaPrimeLeQuarter hFBound
  have hFEstimate := exp_mass_le_product_integrals hTPos.le hMinPos.le hFBound hF0
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hExpWeightedLe : Real.exp (-(δ' * T)) * residue_eq_zero_iff10 ≤
      (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp (-((1 / 2 - δ') * u))) *
        (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp ((1 / 2 - δ') * u)) / Fintype.card G := by
    rw [hZeroCriterion, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hFEstimate hG.le
  have hScaledAbsEstimate := sub_one_le_exp_neg_mul (x := δ' * T) (r := residue_eq_zero_iff10) (by positivity) hDeltaTAbsLeOne
  have hSumIntegralSqNonneg : 0 ≤ ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2 :=
    Finset.sum_nonneg fun τ _ =>
      intervalIntegral.integral_nonneg hTPos.le fun u _ => sq_nonneg _
  have hM1 : 0 ≤ C0 * m * scale := by positivity
  have hFirstEstimateApplied := hEOneBound (min e1 (1 / (4 * (m : ℝ)))) (C0 * m * scale) T δ' firstError hMinEOnePos (min_le_left _ _)
    hM1 hMinPos hDeltaPrimeLeOne (fun τ t => hP1 τ t)
  have hM2 : 0 ≤ C0 * (1 + |γ|) * scale := by positivity
  have hSecondEstimateApplied := hETwoBound (1 / (m : ℝ)) (C0 * (1 + |γ|) * scale) T δ' secondError (by positivity) hInvMLeETwo hM2
    hMinPos hDeltaPrimeLeOne (fun τ t => ⟨by rw [mul_one_div]; exact (hP2 τ t).1, (hP2 τ t).2⟩)
  have hMScaleCancel : tolerance / (4 * (C0 * m) ^ 2) * (C0 * m * scale) ^ 2 = tolerance / 4 * scale ^ 2 := by
    field_simp
  have hGammaScaleCancel : tolerance / (4 * (C0 * (1 + |γ|)) ^ 2) * (C0 * (1 + |γ|) * scale) ^ 2 = tolerance / 4 * scale ^ 2 := by
    field_simp
  rw [hMScaleCancel] at hFirstEstimateApplied
  rw [hGammaScaleCancel] at hSecondEstimateApplied
  have hErrorSumBound : D.weightedL2Energy T δ' (firstError + secondError) ≤
      2 * ENNReal.ofReal (tolerance / 4 * scale ^ 2) + 2 * ENNReal.ofReal (tolerance / 4 * scale ^ 2) :=
    le_trans (D.energy_add_le (fun τ => (hPi τ).1) (fun τ => (hPi τ).2)) (by gcongr)
  have hSizeAtDeltaPrime := hSizeBound δ' hMinPos hDeltaPrimeLeOne
  have hToleranceAtScale := hToleranceBound scale _ _ hSizeAtDeltaPrime hErrorSumBound
  have hne1 : D.weightedL2Energy T δ' (target γ ψ u0 T) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hSizeAtDeltaPrime
  have hne2 : D.weightedL2Energy T δ' (firstError + secondError) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [ENNReal.mul_eq_top]) hErrorSumBound
  have hFTargetDecomp : F = target γ ψ u0 T + (firstError + secondError) := by
    funext τ u
    simp only [Pi.add_apply]
    rw [hDecomp τ u]
    ring
  have hSumPolynomialEstimate := D.pairing_perturbation_le (P := firstError + secondError) hMinPos hint (fun τ => (hPi τ).1.add (hPi τ).2) hne1 hne2
  rw [← hFTargetDecomp] at hSumPolynomialEstimate
  have hQuadraticUpper : D.explicitFormulaPairing T δ' F ≤ -(κ * scale ^ 2) + hKappaEstimate * (scale + u0) + κ / 4 * scale ^ 2 := by
    have h1 := (abs_le.mp hSumPolynomialEstimate).2
    have h2 := hDeltaZeroBound δ' hMinPos hDeltaPrimeLeDeltaZero
    linarith
  have hInvTwoPiPos : 0 < 1 / (2 * Real.pi) := by positivity
  have hA1 := mul_le_mul_of_nonneg_left hGroupAtDeltaPrime hInvTwoPiPos.le
  have hA2 := mul_le_mul_of_nonneg_left hQuadraticUpper hInvTwoPiPos.le
  have hS : formulaConstant * (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) +
      1 / (2 * Real.pi) * (groupConstant * ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) ≤
      (|formulaConstant| + 1 / (2 * Real.pi) * |groupConstant|) * C0 * u0 := by
    have e1 : formulaConstant * (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) ≤ |formulaConstant| * (C0 * u0) :=
      le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) hSumIntegralSqNonneg)
        (mul_le_mul_of_nonneg_left hNormSq (abs_nonneg _))
    have e2 : groupConstant * (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) ≤ |groupConstant| * (C0 * u0) :=
      le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) hSumIntegralSqNonneg)
        (mul_le_mul_of_nonneg_left hNormSq (abs_nonneg _))
    have hScaledSecondIneq := mul_le_mul_of_nonneg_left e2 hInvTwoPiPos.le
    linarith
  have s1 : residue_eq_zero_iff10 - 1 + 1 / (2 * Real.pi) * -(groupConstant * ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) -
      1 / (2 * Real.pi) * (-(κ * scale ^ 2) + hKappaEstimate * (scale + u0) + κ / 4 * scale ^ 2) ≤
      primeSumFunctional sh 0 T δ' (expHalfTwist F) := by
    rw [hE]
    linarith [hExpWeightedLe, hScaledAbsEstimate, hA1, hA2]
  have s2 : 1 / (2 * Real.pi) * (3 / 4 * κ) * scale ^ 2 ≤ 1 + 1 / (2 * Real.pi) * hKappaEstimate * (scale + u0) +
      (primeShiftCorrelation sh K0 T (expHalfTwist F) - residue_eq_zero_iff10) +
      (formulaConstant * (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) +
        1 / (2 * Real.pi) * (groupConstant * ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2)) := by
    linarith [s1, hFormulaAtDeltaPrime]
  linarith [s2, hQuadraticForm, hS, hFinAux]

end ZetaTheory
