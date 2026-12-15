/- Reading edition
Proves truncation stability for scaled bounded elements, exponential dominance
inequalities for the scale parameter, and algebraic lemmas converting a perturbed
quadratic inequality into a simplified squared-norm upper bound.
-/

module
public import P.Zeta.O.OppositeCellEnergyBound
public import P.Zeta.E.EndomorphismOrderSumBounds
public import P.Zeta.F.FilteredFamilyFromPathApprox
public import P.Zeta.P.ProfileIntegralAndEnergyBounds
public import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
public import P.Auxiliary.G.GenericFiberLimitsAndJetPairings
public import P.PrimeCoordinates.C.ChartSupportFrobeniusData
public import P.PrimeCoordinates.S.SupportFiberLimitPropertiesPart2
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
public import P.Auxiliary.F.FiltrationDiscretizationEstimates
public import P.Auxiliary.J.JointMeasureTranslationAndIndicators
public import P.Auxiliary.C.ConeMetricInnerProductLemmas
public import P.PrimeCoordinates.C.ClosedSubconeAndFixedProjectionEstimates
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements
public import P.ZeroEstimates.S.ScalingParameterInequalities


@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.FiberNormUpperBound.QuadraticBoundAlgebra

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta

theorem truncate_smul_eq_of_bounded_div {A : ArithmeticModel} {u : A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : IsBoundedBy u (R / t)) : (t • u).truncate2 (R : ℝ≥0) = t • u := by
  have hTPos2 : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  apply Filtration2.ext
  funext a
  rw [Filtration2.step_truncate, Filtration2.smul_step_of_ne_zero (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ hTPos2, neg_mul, div_mul_cancel₀ _ hTPos2.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) hTPos2

theorem dist_normalizeTrunc_le_one {A : ArithmeticModel} {x u : A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : IsBoundedBy u (R / t)) (hud : dist u x ≤ o) :
    dist (LocalModels.normalizeTrunc R (t • x)) (t • x) ≤ 2 * (t * o) + 1 := by
  have hm : mass2 (A.M.Sub Unit) = 1 := mass_sub_eq_one A
  have hDistLeOne : dist ((t • x).truncate2 (R : ℝ≥0)) (LocalModels.normalizeTrunc R (t • x)) ≤ 1 := by
    have h1 := Filtration2.dist_discretize_le (δ := 1) (θ := 0) one_pos ((t • x).truncate2 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have hxu : dist (t • x) (t • u) ≤ t * o := by
    rw [AuxiliaryTheory.MetricCone.dist_smul_smul, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have c1 : dist ((t • x).truncate2 (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (Filtration2.lipschitz_truncate (R : ℝ≥0)).dist_le_mul (t • x) (t • u)
    rw [truncate_smul_eq_of_bounded_div ht hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have c2 : dist ((t • x).truncate2 (R : ℝ≥0)) (t • x) ≤ 2 * (t * o) := by
    have h3 := dist_triangle ((t • x).truncate2 (R : ℝ≥0)) (t • u) (t • x)
    linarith [dist_comm (t • u) (t • x)]
  have h3 := dist_triangle (LocalModels.normalizeTrunc R (t • x)) ((t • x).truncate2 (R : ℝ≥0)) (t • x)
  linarith [dist_comm (LocalModels.normalizeTrunc R (t • x)) ((t • x).truncate2 (R : ℝ≥0))]

theorem two_le_and_depth_le_theta {c : ℕ} (hc : 1 ≤ c) {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} (hR : ScaleConditions2 c sc g) {Θ : ℝ}
    (hOneLeBetaT6 : Real.log (g.β * sc.T) ≤ Θ) (hNLogYLe : sc.n * Real.log sc.Y ≤ Θ) : 2 ≤ Θ ∧ (sc.n : ℝ) ≤ Θ := by
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hHundredLeT
  have hβ : sc.T ≤ g.β := by
    have h1 : sc.T ^ c ≤ g.β := hR.2.2.2.1
    have h2 : sc.T ≤ sc.T ^ c := by
      calc sc.T = sc.T ^ 1 := (pow_one _).symm
        _ ≤ sc.T ^ c := pow_le_pow_right₀ hOneLeT hc
    linarith
  have hHundredSqLeBetaT : 100 * 100 ≤ g.β * sc.T := by nlinarith
  refine ⟨?_, ?_⟩
  · have h1 : (2 : ℝ) ≤ Real.log (g.β * sc.T) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have he : Real.exp 2 ≤ 10000 := by
        have h0 := Real.exp_one_lt_d9
        have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2]
        nlinarith [Real.exp_pos 1]
      linarith
    linarith
  · have h1 : (1 : ℝ) ≤ Real.log sc.Y := sc.one_le_log_Y
    have h2 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    nlinarith

theorem linear_le_two_pow_sub_one (c : ℕ) (hc : 20 ≤ c) : 10 * c + 116 ≤ 2 ^ (c - 1) := by
  induction c, hc using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have h : 2 ^ (j + 1 - 1) = 2 * 2 ^ (j - 1) := by
      rw [show j + 1 - 1 = (j - 1) + 1 by omega, pow_succ]
      ring
    rw [h]
    omega

theorem linear_mul_theta_le_pow {c : ℕ} (hc : 20 ≤ c) {Θ : ℝ} (hΘ : 2 ≤ Θ) :
    (10 * (c : ℝ) + 116) * Θ ≤ Θ ^ c := by
  have h1 : (10 * (c : ℝ) + 116) ≤ 2 ^ (c - 1) := by exact_mod_cast linear_le_two_pow_sub_one c hc
  have h2 : (2 : ℝ) ^ (c - 1) ≤ Θ ^ (c - 1) := pow_le_pow_left₀ (by norm_num) hΘ _
  have h3 : Θ ^ c = Θ ^ (c - 1) * Θ := by
    rw [← pow_succ]
    congr 1
    omega
  rw [h3]
  exact mul_le_mul_of_nonneg_right (h1.trans h2) (by linarith)

theorem le_of_sq_le_sq_nonneg5 {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hc
  push_neg at hc
  nlinarith

set_option maxHeartbeats 800000 in
theorem scaled_norm_le_of_sq_bound {k σ s T sq dg P n hi M Θ degree10 L2 a : ℝ} (hk : 3 ≤ k) (hσ1 : 1 ≤ σ) (hs0 : 0 ≤ s)
    (hSLeSigma : s ≤ σ) (hT : 1 ≤ T) (hM : 1 ≤ M) (hP : P ≤ M) (hP0 : 0 ≤ P) (hn : n ≤ Θ) (hnNonneg : 0 ≤ n)
    (hΘ : 2 ≤ Θ) (hcR : 0 ≤ degree10) (hLNonneg5 : 0 ≤ L2) (hOneLeL4 : L2 ≤ 1) (hsq : sq ≤ M * n)
    (third_joint_of_generation_and_bounds : -(M * n * hi) ≤ dg) (hhi : 0 ≤ hi) (h4 : 4 * hi ≤ k * σ) (ha : 0 ≤ a)
    (hSqBound11 : (k * σ * a) ^ 2 ≤ k ^ 2 * σ ^ 2 * sq - 2 * k * σ * dg + 2 * P * n * hi ^ 2 * L2 +
      degree10 * (M ^ 2 * Θ + 1) * (k ^ 2 * σ * s) + k ^ 2 * σ * (σ / T)) :
    a ≤ (degree10 + 5) * M * Θ := by
  have hSigmaNonneg12 : 0 ≤ σ := by linarith
  have hK0 : 0 < k * σ := mul_pos (by linarith) (by linarith)
  have hK2 : 0 ≤ (k * σ) ^ 2 := sq_nonneg _
  have hSizeNonneg3 : 0 ≤ M := by linarith
  have hMnLeMTheta : M * n ≤ M * Θ := mul_le_mul_of_nonneg_left hn hSizeNonneg3
  have hMnNonneg : 0 ≤ M * n := mul_nonneg hSizeNonneg3 hnNonneg
  have t1 : k ^ 2 * σ ^ 2 * sq ≤ (k * σ) ^ 2 * (M * Θ) := by
    have h := mul_le_mul_of_nonneg_left (hsq.trans hMnLeMTheta) hK2
    calc k ^ 2 * σ ^ 2 * sq = (k * σ) ^ 2 * sq := by ring
      _ ≤ _ := h
  have t2 : -(2 * k * σ * dg) ≤ (k * σ) ^ 2 * (M * Θ) / 2 := by
    have h1 := mul_le_mul_of_nonneg_left third_joint_of_generation_and_bounds (by linarith : (0 : ℝ) ≤ 2 * (k * σ))
    have h2 : M * n * hi ≤ M * n * (k * σ / 4) := mul_le_mul_of_nonneg_left (by linarith) hMnNonneg
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 2 * (k * σ))
    have h5 := mul_le_mul_of_nonneg_left hMnLeMTheta hK2
    linarith
  have hHiSqTermBound : 2 * P * n * hi ^ 2 * L2 ≤ (k * σ) ^ 2 * (M * Θ) / 8 := by
    have hHiLeQuarterKSigma : hi ≤ k * σ / 4 := by linarith
    have hh : hi ^ 2 ≤ (k * σ) ^ 2 / 16 := by linarith [mul_le_mul hHiLeQuarterKSigma hHiLeQuarterKSigma hhi (by linarith)]
    have hPPowBound : P * n ≤ M * Θ := mul_le_mul hP hn hnNonneg (by linarith)
    have hPnLLeMTheta : P * n * L2 ≤ M * Θ := by
      linarith [mul_le_of_le_one_right (mul_nonneg hP0 hnNonneg) hOneLeL4]
    have hPnLTwoNonneg : 0 ≤ P * n * L2 := mul_nonneg (mul_nonneg hP0 hnNonneg) hLNonneg5
    have h := mul_le_mul (by linarith : 2 * (P * n * L2) ≤ 2 * (M * Θ)) hh (sq_nonneg hi) (by linarith [mul_nonneg hSizeNonneg3 (by linarith : (0 : ℝ) ≤ Θ)])
    linarith
  have hX : k ^ 2 * σ * s ≤ (k * σ) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hSLeSigma (mul_nonneg (sq_nonneg k) hSigmaNonneg12)]
  have hScaledSqThetaNonneg : 0 ≤ degree10 * (M ^ 2 * Θ + 1) := mul_nonneg hcR (by linarith [mul_nonneg (sq_nonneg M) (by linarith : (0 : ℝ) ≤ Θ)])
  have hScaledXBound := mul_le_mul_of_nonneg_left hX hScaledSqThetaNonneg
  have hKSqSigmaRatioLeSq : k ^ 2 * σ * (σ / T) ≤ (k * σ) ^ 2 := by
    have h1 : σ / T ≤ σ := div_le_self hSigmaNonneg12 hT
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg k) hSigmaNonneg12)
    linarith
  have hV : 2 ≤ M * Θ := by linarith [mul_le_mul hM hΘ (by norm_num) hSizeNonneg3]
  have hMSqThetaLeSq : M ^ 2 * Θ ≤ (M * Θ) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith : (0 : ℝ) ≤ Θ) (by linarith : (1 : ℝ) ≤ Θ)) (sq_nonneg M)]
  have hV2 : 2 * (M * Θ) ≤ (M * Θ) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hV (by linarith : (0 : ℝ) ≤ M * Θ)]
  have hc : M * Θ * (13 / 8) + degree10 * (M ^ 2 * Θ + 1) + 1 ≤ ((degree10 + 5) * M * Θ) ^ 2 := by
    have e : ((degree10 + 5) * M * Θ) ^ 2 = (degree10 ^ 2 + 10 * degree10 + 25) * (M * Θ) ^ 2 := by ring
    rw [e]
    have hV4 : 4 ≤ (M * Θ) ^ 2 := by linarith
    linarith [mul_le_mul_of_nonneg_left hMSqThetaLeSq hcR, mul_nonneg (sq_nonneg degree10) (sq_nonneg (M * Θ)),
      mul_le_mul_of_nonneg_left hV4 hcR]
  have h5 := mul_le_mul_of_nonneg_left hc hK2
  have hsum : (k * σ * a) ^ 2 ≤ (k * σ * ((degree10 + 5) * M * Θ)) ^ 2 := by
    linarith [hSqBound11, t1, t2, hHiSqTermBound, hScaledXBound, hKSqSigmaRatioLeSq, h5]
  have hNonneg6 : 0 ≤ k * σ * ((degree10 + 5) * M * Θ) := by
    have : 0 ≤ (degree10 + 5) * M * Θ := mul_nonneg (mul_nonneg (by linarith) hSizeNonneg3) (by linarith)
    exact mul_nonneg hK0.le this
  have hScaledSumBound := le_of_sq_le_sq_nonneg5 hNonneg6 hsum
  exact le_of_mul_le_mul_left hScaledSumBound hK0

set_option maxHeartbeats 800000 in
theorem perturbed_sq_bound_of_quadratic {k σ s T sq dg P n hi M Θ degree10 shiftMap3 L2 a b F : ℝ}
    (hk : 0 ≤ k) (hSigmaEq11 : σ = s * s) (hs : 1 ≤ s) (hT : 1 ≤ T) (hM : 1 ≤ M) (hP : P ≤ M)
    (hP0 : 0 ≤ P) (hn : n ≤ Θ) (hnNonneg : 0 ≤ n) (hΘ : 2 ≤ Θ) (hcR : 0 ≤ degree10) (hLNonneg5 : 0 ≤ L2) (hOneLeL4 : L2 ≤ 1)
    (hb : b = (degree10 + 5) * M * Θ) (hQ : (10 * degree10 + 116) * Θ ≤ shiftMap3) (hF0 : 0 ≤ F)
    (hF : F ≤ k * σ * a + k * (4 + 5 * (σ / T))) (hab : a ≤ b)
    (hSqBound11 : (k * σ * a) ^ 2 ≤ k ^ 2 * σ ^ 2 * sq - 2 * k * σ * dg + 2 * P * n * hi ^ 2 * L2 +
      degree10 * (M ^ 2 * Θ + 1) * (k ^ 2 * σ * s) + k ^ 2 * σ * (σ / T)) :
    F ^ 2 ≤ k ^ 2 * σ ^ 2 * sq - 2 * k * σ * dg +
      shiftMap3 * M * (hi ^ 2 + M * (k ^ 2 * σ * s) + k ^ 2 * σ * (σ / T)) := by
  have hs0 : 0 ≤ s := by linarith
  have hσ1 : 1 ≤ σ := by rw [hSigmaEq11]; exact one_le_mul_of_one_le_of_one_le hs hs
  have hSigmaNonneg12 : 0 ≤ σ := by linarith
  have hTPos : 0 < T := by linarith
  have hSizeNonneg3 : 0 ≤ M := by linarith
  have hu0 : 0 ≤ σ / T := div_nonneg hSigmaNonneg12 hTPos.le
  have hSigmaDivTLeSigma : σ / T ≤ σ := div_le_self hSigmaNonneg12 hT
  have hNonneg6 : 0 ≤ b := by
    rw [hb]
    exact mul_nonneg (mul_nonneg (by linarith) hSizeNonneg3) (by linarith)
  have hKSqNonneg : 0 ≤ k ^ 2 := sq_nonneg k
  have hKSqSigmaNonneg : 0 ≤ k ^ 2 * σ := mul_nonneg hKSqNonneg hSigmaNonneg12
  have hKSqSigmaSNonneg : 0 ≤ k ^ 2 * σ * s := mul_nonneg hKSqSigmaNonneg hs0
  have hKSqSigmaRatioNonneg : 0 ≤ k ^ 2 * σ * (σ / T) := mul_nonneg hKSqSigmaNonneg hu0
  have e1 : k ^ 2 * σ ≤ k ^ 2 * σ * s := le_mul_of_one_le_right hKSqSigmaNonneg hs
  have hOneLeSigmaS : 1 ≤ σ * s := one_le_mul_of_one_le_of_one_le hσ1 hs
  have e2 : k ^ 2 ≤ k ^ 2 * σ * s := by linarith [mul_le_mul_of_nonneg_left hOneLeSigmaS hKSqNonneg]
  have hKSqRatioLeSigmaMul : k ^ 2 * (σ / T) ≤ k ^ 2 * σ * (σ / T) :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hKSqNonneg hσ1) hu0
  have hKSqRatioSqLe : k ^ 2 * (σ / T) ^ 2 ≤ k ^ 2 * σ * (σ / T) := by
    have h : (σ / T) ^ 2 ≤ σ * (σ / T) := by linarith [mul_le_mul_of_nonneg_right hSigmaDivTLeSigma hu0]
    linarith [mul_le_mul_of_nonneg_left h hKSqNonneg]
  have h1 : F ^ 2 ≤ (k * σ * a + k * (4 + 5 * (σ / T))) ^ 2 := pow_le_pow_left₀ hF0 hF 2
  have h2 : (k * σ * a) * (k * (4 + 5 * (σ / T))) ≤ (k * σ * b) * (k * (4 + 5 * (σ / T))) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab (mul_nonneg hk hSigmaNonneg12))
      (mul_nonneg hk (by linarith))
  have h3 := mul_le_mul_of_nonneg_left e1 hNonneg6
  have hTwoLeMTheta : 2 ≤ M * Θ := by linarith [mul_le_mul hM hΘ (by norm_num) hSizeNonneg3]
  have hM2 : 1 ≤ M ^ 2 := by linarith [mul_le_mul hM hM zero_le_one hSizeNonneg3]
  have hOneLeMSqTheta : 1 ≤ M ^ 2 * Θ := by linarith [mul_le_mul hM2 (by linarith : (1 : ℝ) ≤ Θ) zero_le_one (sq_nonneg M)]
  have hMThetaLeMSqTheta : M * Θ ≤ M ^ 2 * Θ := by
    linarith [mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hSizeNonneg3 hM) (by linarith : (0 : ℝ) ≤ Θ)]
  have c1 : 2 * P * n * L2 ≤ shiftMap3 * M := by
    have hPPowBound : P * n ≤ M * Θ := mul_le_mul hP hn hnNonneg (by linarith)
    have h := mul_le_mul_of_nonneg_right hQ hSizeNonneg3
    linarith [mul_le_of_le_one_right (mul_nonneg hP0 hnNonneg) hOneLeL4, mul_nonneg hcR (mul_nonneg hSizeNonneg3 (by linarith : (0 : ℝ) ≤ Θ))]
  have c2 : degree10 * (M ^ 2 * Θ + 1) + 8 * b + 16 ≤ shiftMap3 * M ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hQ (sq_nonneg M)
    rw [hb]
    linarith [mul_le_mul_of_nonneg_left hOneLeMSqTheta hcR, mul_le_mul_of_nonneg_left hMThetaLeMSqTheta hcR]
  have hTenBAddConstBound : 10 * b + 66 ≤ shiftMap3 * M := by
    have h := mul_le_mul_of_nonneg_right hQ hSizeNonneg3
    rw [hb]
    linarith [mul_nonneg hcR (mul_nonneg hSizeNonneg3 (by linarith : (0 : ℝ) ≤ Θ))]
  have f1 := mul_le_mul_of_nonneg_right c1 (sq_nonneg hi)
  have f2 := mul_le_mul_of_nonneg_right c2 hKSqSigmaSNonneg
  have hRatioScaledBound := mul_le_mul_of_nonneg_right hTenBAddConstBound hKSqSigmaRatioNonneg
  linarith [h1, h2, h3, hSqBound11, e2, hKSqRatioLeSigmaMul, hKSqRatioSqLe, f1, f2, hRatioScaledBound]

end ZetaTheory.IsAdmissibleZeta.FiberNormUpperBound.QuadraticBoundAlgebra
