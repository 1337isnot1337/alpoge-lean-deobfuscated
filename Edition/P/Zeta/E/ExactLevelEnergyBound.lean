/- Reading edition
Combines exponent monotonicity, parameter bounds, and an elementary energy budget
inequality to bound the squared distance of opposite-cell approximants under the level
induction hypotheses.
-/

module
public import P.Zeta.O.OppositeCellStability
public import P.Zeta.E.EndomorphismOrderSumBounds
public import P.Zeta.F.FiltrationGramLowerBounds
public import P.Zeta.R.ReducedPartitionSplit
public import P.Zeta.G.GenericFiberNormSquareBound
public import P.Zeta.S.SignedExpansionNormAndReduction
public import P.Zeta.N.NormalizeTruncDistanceBound
public import P.Zeta.P.ProfileIntegralAndEnergyBounds
public import P.Zeta.G.GradedDataExtendAndExpansion
public import P.Zeta.E.EndomorphismOrderSumBound
public import P.ZeroEstimates.S.ScalingParameterInequalities
public import P.ZeroEstimates.H.HarmonicBalanceCongruenceLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility

private theorem levelData_mono_exponent {c c' : ℕ} (hcc : c ≤ c') {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} (hT : (100 : ℝ) ≤ sc.T)
    (hOneLeBetaT6 : 1 ≤ g.β * sc.T) (hY : 0 ≤ sc.Y) {Pl Rest σ : Type} [Fintype σ] {e : PairDecomposition Pl Rest σ} {st : σ → ℕ → ℝ → ℝ≥0}
    {m l L q₀ : ℕ} {N Q : σ → ℕ} {H : ℝ} (h : LevelInductionData c' sc g e st m l L q₀ N Q H) :
    LevelInductionData c sc g e st m l L q₀ N Q H := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have hTPowLe : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ hOneLeT5 hcc
  have hBetaTPowLe : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ hOneLeBetaT6 hcc
  refine { h with alphaSizeBound := fun α => ?_, alphaProductBound := fun α => ?_, alphaBound2 := fun α => ?_, piBound := fun π => ?_ }
  · have h1 := h.alphaSizeBound α
    have h2 : (0 : ℝ) ≤ (q₀ : ℝ) ^ m := by positivity
    nlinarith
  · have h1 := h.alphaProductBound α
    have h2 : (0 : ℝ) ≤ (N α : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have h1 := h.alphaBound2 α
    have h2 : (0 : ℝ) ≤ sc.Y ^ sc.n := pow_nonneg hY _
    nlinarith
  · have h1 := h.piBound π
    have hH : 0 ≤ H := le_trans zero_le_one h.one_le_height_of_totalRadius_pos
    have h2 : (0 : ℝ) ≤ (Q (e.lo π) : ℝ) := Nat.cast_nonneg _
    have h3 : H * (g.β * sc.T) ^ c * 1 * Q (e.lo π) ≤ H * (g.β * sc.T) ^ c' * 1 * Q (e.lo π) := by gcongr
    linarith

private theorem scale_bounds_of_harmonic_balance {c : ℕ} (hc : 1 ≤ c) {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} (hR : ScaleConditions2 c sc g) {σ' : ℝ≥0}
    (hσ1 : 1 ≤ σ') {Θ : ℝ} (hOneLeBetaT6 : Real.log (g.β * sc.T) ≤ Θ) (hNLogYLe : sc.n * Real.log sc.Y ≤ Θ)
    (hΛ : ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ) :
    (100 : ℝ) ≤ sc.T ∧ 1 ≤ g.β * sc.T ∧ 0 ≤ sc.Y ∧ 2 ≤ Θ ∧ (sc.n : ℝ) ≤ Θ ∧
      ∀ c' : ℕ, c' ≤ c → ((σ' : ℝ) * sc.G * sc.T) ^ c' ≤ sc.ω.Λ := by
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hHundredLeT
  have hβ : sc.T ≤ g.β := by
    have h1 : sc.T ^ c ≤ g.β := hR.2.2.2.1
    have h2 : sc.T ≤ sc.T ^ c := by
      calc sc.T = sc.T ^ 1 := (pow_one _).symm
        _ ≤ sc.T ^ c := pow_le_pow_right₀ hOneLeT5 hc
    linarith
  have hOneLeBetaT : 100 * 100 ≤ g.β * sc.T := by nlinarith
  refine ⟨hHundredLeT, by linarith, ?_, ?_, ?_, ?_⟩
  · have h1 : (g.β * sc.T) ^ c ≤ sc.lo := hR.2.2.2.2.1
    have h2 : sc.lo ≤ sc.Y := sc.lo_le_Y
    have h3 : (0 : ℝ) ≤ (g.β * sc.T) ^ c := by positivity
    linarith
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
  · intro c' hc'
    have h1 : (1 : ℝ) ≤ (σ' : ℝ) * sc.G * sc.T := by
      have ha : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
      have hOneLeG : (1 : ℝ) ≤ sc.G := le_trans hOneLeT5 sc.threshold_le_half
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hOneLeG) hOneLeT5
    exact le_trans (pow_le_pow_right₀ h1 hc') hΛ

private theorem nat_mul_pow_le_pow {K a c : ℕ} (hc : a + K ≤ c) {Θ : ℝ} (hΘ : 2 ≤ Θ) : (K : ℝ) * Θ ^ a ≤ Θ ^ c := by
  have hcs : c = a + (c - a) := by omega
  rw [hcs, pow_add, mul_comm (Θ ^ a)]
  have h1 : (K : ℝ) ≤ Θ ^ (c - a) := by
    have h2 : (K : ℝ) ≤ 2 ^ (c - a) := by
      have h3 : K < 2 ^ K := Nat.lt_two_pow_self
      have h4 : 2 ^ K ≤ 2 ^ (c - a) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast (le_of_lt (lt_of_lt_of_le h3 h4))
    exact le_trans h2 (pow_le_pow_left₀ (by norm_num) hΘ _)
  exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith) _)

private theorem energy_budget_inequality {k σ S Dg binaryEquiv ny pairing7 T errorFactor2 phiFactor Φ shiftMap3 M supportedSet hi ϖ hSecondPair hLogTerm2 : ℝ}
    (hOneLe29 : 1 ≤ k) (hσ : 1 ≤ σ) (hT : 0 < T) (hOneLeT5 : 1 ≤ T) (hM : 1 ≤ M) (hFactorNonneg5 : 0 ≤ hLogTerm2) (hSqrtAux : hLogTerm2 ≤ M) (hLowerBound3 : σ ≤ hSecondPair)
    (hhi : 0 ≤ hi) (hϖ : 0 ≤ ϖ) (hExpNonneg3 : 0 ≤ supportedSet) (hThetaTwenty : 0 ≤ errorFactor2) (hPhiFactorNonneg : 0 ≤ phiFactor) (hThetaLeSq2 : errorFactor2 ≤ Φ) (hTheta14 : phiFactor ≤ Φ)
    (hOneLePhi2 : 1 ≤ Φ) (hPhiScaled : (14 * supportedSet + 4) * Φ ≤ shiftMap3)
    (affine_height_linear_forms_le_add_const : binaryEquiv ≤ k ^ 2 * σ ^ 2 * S - 2 * k * σ * Dg + phiFactor * M * (hi ^ 2 + M * k ^ 2 * hSecondPair + k ^ 2 * σ ^ 2 / T))
    (hcs : ny ≤ S + T⁻¹)
    (affine_height_le_projection_add_const : k * σ * S - Dg - (supportedSet * errorFactor2 * (M * (hi * ϖ + k) + (k + 1) * (2 + σ / T ^ 2) * hLogTerm2) + k * σ * T⁻¹) ≤ pairing7) :
    binaryEquiv + (k * σ) ^ 2 * ny - 2 * (k * σ) * pairing7 ≤
      shiftMap3 * M * (k * hi * σ * ϖ + hi ^ 2 + M * k ^ 2 * hSecondPair + k ^ 2 * σ ^ 2 / T) := by
  have hKNonneg : 0 ≤ k := by linarith
  have hSigmaNonneg : 0 ≤ σ := by linarith
  have hA : 0 ≤ k * σ := mul_nonneg hKNonneg hSigmaNonneg
  have hMNonneg : 0 ≤ M := by linarith
  have hPhiNonneg : 0 ≤ Φ := le_trans hThetaTwenty hThetaLeSq2
  have hb₁ : 0 ≤ k * hi * σ * ϖ := by positivity
  have hb₂ : 0 ≤ hi ^ 2 := sq_nonneg _
  have hTermNonneg19 : 0 ≤ hSecondPair := le_trans hSigmaNonneg hLowerBound3
  have hMKSqNonneg : 0 ≤ M * k ^ 2 * hSecondPair := by positivity
  have hKSigmaSqNonneg : 0 ≤ k ^ 2 * σ ^ 2 / T := by positivity
  have hT' : k ^ 2 * σ ^ 2 / T = (k * σ) ^ 2 * T⁻¹ := by rw [div_eq_mul_inv]; ring
  have hKSigmaEq : k * σ * (k * σ * T⁻¹) = k ^ 2 * σ ^ 2 / T := by rw [hT']; ring
  obtain ⟨E, hE⟩ : ∃ E, E = supportedSet * errorFactor2 * (M * (hi * ϖ + k) + (k + 1) * 2 * hLogTerm2) := ⟨_, rfl⟩
  obtain ⟨errorTerm, hErrorTerm⟩ : ∃ errorTerm, errorTerm = supportedSet * errorFactor2 * ((k + 1) * (σ / T ^ 2) * hLogTerm2) := ⟨_, rfl⟩
  have hsplit : supportedSet * errorFactor2 * (M * (hi * ϖ + k) + (k + 1) * (2 + σ / T ^ 2) * hLogTerm2) = E + errorTerm := by rw [hE, hErrorTerm]; ring
  rw [hsplit] at affine_height_le_projection_add_const
  have e1 : (k * σ) ^ 2 * ny ≤ (k * σ) ^ 2 * S + k ^ 2 * σ ^ 2 / T := by
    have := mul_le_mul_of_nonneg_left hcs (sq_nonneg (k * σ))
    rw [hT']
    linarith [this, show (k * σ) ^ 2 * (S + T⁻¹) = (k * σ) ^ 2 * S + (k * σ) ^ 2 * T⁻¹ by ring]
  have e2 : 2 * (k * σ) * (k * σ * S - Dg - (E + errorTerm + k * σ * T⁻¹)) ≤ 2 * (k * σ) * pairing7 :=
    mul_le_mul_of_nonneg_left affine_height_le_projection_add_const (by positivity)
  have hExpandIdentity : 2 * (k * σ) * (k * σ * S - Dg - (E + errorTerm + k * σ * T⁻¹)) =
      2 * ((k * σ) ^ 2 * S) - 2 * (k * σ) * Dg - 2 * (k * σ) * E - 2 * (k * σ) * errorTerm - 2 * (k ^ 2 * σ ^ 2 / T) := by
    rw [← hKSigmaEq]; ring
  have e0 : k ^ 2 * σ ^ 2 * S = (k * σ) ^ 2 * S := by ring
  have hRearrange : 2 * k * σ * Dg = 2 * (k * σ) * Dg := by ring
  have h1 : binaryEquiv + (k * σ) ^ 2 * ny - 2 * (k * σ) * pairing7 ≤
      phiFactor * M * (hi ^ 2 + M * k ^ 2 * hSecondPair + k ^ 2 * σ ^ 2 / T) + 3 * (k ^ 2 * σ ^ 2 / T) + 2 * (k * σ) * E +
        2 * (k * σ) * errorTerm := by
    linarith
  have h2b : 2 * (k * σ) * errorTerm ≤ 4 * supportedSet * Φ * M * (k ^ 2 * σ ^ 2 / T) := by
    have hInvTLeOne : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hOneLeT5
    have eT : σ / T ^ 2 = σ / T * T⁻¹ := by rw [div_eq_mul_inv, div_eq_mul_inv, pow_two, mul_inv]; ring
    have hq : σ / T ^ 2 ≤ σ / T := by
      rw [eT]; exact mul_le_of_le_one_right (div_nonneg hSigmaNonneg hT.le) hInvTLeOne
    have f1 : (k + 1) * (σ / T ^ 2) * hLogTerm2 ≤ (2 * k) * (σ / T) * M :=
      mul_le_mul (mul_le_mul (by linarith) hq (by positivity) (by positivity)) hSqrtAux hFactorNonneg5 (by positivity)
    have f2 : k * σ * ((2 * k) * (σ / T) * M) = 2 * M * (k ^ 2 * σ ^ 2 / T) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    have hErrBound : 2 * (k * σ) * errorTerm ≤ 2 * supportedSet * errorFactor2 * (2 * M * (k ^ 2 * σ ^ 2 / T)) := by
      calc 2 * (k * σ) * errorTerm = 2 * supportedSet * errorFactor2 * (k * σ * ((k + 1) * (σ / T ^ 2) * hLogTerm2)) := by rw [hErrorTerm]; ring
        _ ≤ 2 * supportedSet * errorFactor2 * (k * σ * ((2 * k) * (σ / T) * M)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left f1 hA) (by positivity)
        _ = 2 * supportedSet * errorFactor2 * (2 * M * (k ^ 2 * σ ^ 2 / T)) := by rw [f2]
    have hMulBound := mul_le_mul_of_nonneg_left hThetaLeSq2 (by positivity : (0 : ℝ) ≤ 4 * supportedSet * M * (k ^ 2 * σ ^ 2 / T))
    calc 2 * (k * σ) * errorTerm ≤ 2 * supportedSet * errorFactor2 * (2 * M * (k ^ 2 * σ ^ 2 / T)) := hErrBound
      _ = (4 * supportedSet * M * (k ^ 2 * σ ^ 2 / T)) * errorFactor2 := by ring
      _ ≤ (4 * supportedSet * M * (k ^ 2 * σ ^ 2 / T)) * Φ := hMulBound
      _ = 4 * supportedSet * Φ * M * (k ^ 2 * σ ^ 2 / T) := by ring
  have h2 : 2 * (k * σ) * E ≤ 10 * supportedSet * Φ * M * (k * hi * σ * ϖ + M * k ^ 2 * hSecondPair) := by
    have u1 : (k + 1) * 2 * hLogTerm2 ≤ 4 * k * M := by
      have a1 : (k + 1) * 2 * hLogTerm2 ≤ (2 * k) * 2 * hLogTerm2 :=
        mul_le_mul_of_nonneg_right (by linarith) hFactorNonneg5
      have a2 : 4 * k * hLogTerm2 ≤ 4 * k * M := mul_le_mul_of_nonneg_left hSqrtAux (by linarith)
      linarith
    have hInnerBound : k * σ * (M * (hi * ϖ + k) + (k + 1) * 2 * hLogTerm2) ≤
        M * (k * hi * σ * ϖ) + 5 * M * (M * k ^ 2 * hSecondPair) := by
      have v1 : k * σ * ((k + 1) * 2 * hLogTerm2) ≤ k * σ * (4 * k * M) := mul_le_mul_of_nonneg_left u1 hA
      have v2 : M * (k ^ 2 * σ) ≤ M * (M * k ^ 2 * hSecondPair) := by
        have hKSqSigmaLe : k ^ 2 * σ ≤ k ^ 2 * hSecondPair := mul_le_mul_of_nonneg_left hLowerBound3 (sq_nonneg k)
        have hLeMul : k ^ 2 * hSecondPair ≤ M * (k ^ 2 * hSecondPair) := le_mul_of_one_le_left (by positivity) hM
        have := le_trans hKSqSigmaLe hLeMul
        have := mul_le_mul_of_nonneg_left this hMNonneg
        linarith [show M * (M * (k ^ 2 * hSecondPair)) = M * (M * k ^ 2 * hSecondPair) by ring]
      have e : k * σ * (M * (hi * ϖ + k) + (k + 1) * 2 * hLogTerm2) =
          M * (k * hi * σ * ϖ) + M * (k ^ 2 * σ) + k * σ * ((k + 1) * 2 * hLogTerm2) := by ring
      have e' : k * σ * (4 * k * M) = 4 * (M * (k ^ 2 * σ)) := by ring
      linarith
    have hEEq : 2 * (k * σ) * E = 2 * supportedSet * errorFactor2 * (k * σ * (M * (hi * ϖ + k) + (k + 1) * 2 * hLogTerm2)) := by
      rw [hE]; ring
    have u4 : 2 * supportedSet * errorFactor2 * (k * σ * (M * (hi * ϖ + k) + (k + 1) * 2 * hLogTerm2)) ≤
        2 * supportedSet * errorFactor2 * (M * (k * hi * σ * ϖ) + 5 * M * (M * k ^ 2 * hSecondPair)) :=
      mul_le_mul_of_nonneg_left hInnerBound (by positivity)
    have hErrLe : 2 * supportedSet * errorFactor2 * (M * (k * hi * σ * ϖ) + 5 * M * (M * k ^ 2 * hSecondPair)) ≤
        2 * supportedSet * Φ * (M * (k * hi * σ * ϖ) + 5 * M * (M * k ^ 2 * hSecondPair)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hThetaLeSq2 (by positivity)
    have hPhiBound : 2 * supportedSet * Φ * (M * (k * hi * σ * ϖ) + 5 * M * (M * k ^ 2 * hSecondPair)) ≤
        10 * supportedSet * Φ * M * (k * hi * σ * ϖ + M * k ^ 2 * hSecondPair) := by
      have : 0 ≤ supportedSet * Φ * M * (k * hi * σ * ϖ) := by positivity
      linarith
    linarith
  obtain ⟨B, hB⟩ : ∃ B, B = k * hi * σ * ϖ + hi ^ 2 + M * k ^ 2 * hSecondPair + k ^ 2 * σ ^ 2 / T := ⟨_, rfl⟩
  rw [← hB]
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have h3 : phiFactor * M * (hi ^ 2 + M * k ^ 2 * hSecondPair + k ^ 2 * σ ^ 2 / T) ≤ Φ * M * B := by
    have : hi ^ 2 + M * k ^ 2 * hSecondPair + k ^ 2 * σ ^ 2 / T ≤ B := by rw [hB]; linarith
    have h' : phiFactor * M ≤ Φ * M := mul_le_mul_of_nonneg_right hTheta14 hMNonneg
    calc phiFactor * M * (hi ^ 2 + M * k ^ 2 * hSecondPair + k ^ 2 * σ ^ 2 / T) ≤ phiFactor * M * B :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ Φ * M * B := mul_le_mul_of_nonneg_right h' hB0
  have hPhiMLower : 1 ≤ Φ * M := one_le_mul_of_one_le_of_one_le hOneLePhi2 hM
  have h4 : 3 * (k ^ 2 * σ ^ 2 / T) ≤ 3 * Φ * M * B := by
    have h' : k ^ 2 * σ ^ 2 / T ≤ B := by rw [hB]; linarith
    have h'' : B ≤ Φ * M * B := le_mul_of_one_le_left hB0 hPhiMLower
    linarith
  have h5 : 10 * supportedSet * Φ * M * (k * hi * σ * ϖ + M * k ^ 2 * hSecondPair) ≤ 10 * supportedSet * Φ * M * B := by
    have h' : k * hi * σ * ϖ + M * k ^ 2 * hSecondPair ≤ B := by rw [hB]; linarith
    exact mul_le_mul_of_nonneg_left h' (by positivity)
  have hMulRight := mul_le_mul_of_nonneg_right hPhiScaled (mul_nonneg hMNonneg hB0)
  have hAssoc : shiftMap3 * M * B = shiftMap3 * (M * B) := by ring
  rw [hAssoc]
  have hFinalLe : 4 * supportedSet * Φ * M * (k ^ 2 * σ ^ 2 / T) ≤ 4 * supportedSet * Φ * M * B := by
    have h' : k ^ 2 * σ ^ 2 / T ≤ B := by rw [hB]; linarith
    exact mul_le_mul_of_nonneg_left h' (by positivity)
  linarith [h1, h2, h2b, h3, h4, h5, hFinalLe, hMulRight]

set_option maxHeartbeats 800000 in
theorem exact (hS : BandApproximantExists) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] [Nonempty σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (denominator3 : ℝ), 2 ≤ denominator3 → scaleGap e N 1 denominator3 → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
      sc.n * Real.log sc.Y ≤ Θ → Real.log H ≤ Θ → Real.log (g.β * sc.T) ≤ Θ →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → (∀ u, ν u ≠ 0 ∧ ν u ≠ 1) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (Z : SampleDomain → Box N), Uniform2 Z →
    ∀ D : LocalModels.Data2 w.A.M k, (∀ u, D.g u = shear6 (ν u)) → (∀ u, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ D.R u ∧ (D.R u : ℝ) ≤ sc.G ^ 7) →
      (∀ u, dist (D.z u) (σ' • (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y Z) ≤ 2 + (σ' : ℝ) / sc.T ^ 2) →
      (∀ (ℓ : Nat.Primes) (q : ℕ), ∑ v : ZMod ℓ, filtrationDefect ℓ D.supportFiltration v q ≤
        Θ ^ c * Fintype.card σ * (k * hi * σ' * √(10 * Real.log denominator3 / denominator3) + hi ^ 2 + Fintype.card σ * k ^ 2 * (σ' : ℝ) ^ ((3 : ℝ) / 2) +
          k ^ 2 * (σ' : ℝ) ^ 2 / sc.T)) ∧
      ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
        dist (D.supportFiltration.eval2 ((s : ℚ), 1))
            (((k : ℝ≥0) * σ') • (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s N).Y Z) ^ 2 ≤
          Θ ^ c * Fintype.card σ * (k * hi * σ' * √(10 * Real.log denominator3 / denominator3) + hi ^ 2 + Fintype.card σ * k ^ 2 * (σ' : ℝ) ^ ((3 : ℝ) / 2) +
          k ^ 2 * (σ' : ℝ) ^ 2 / sc.T) := by
  obtain ⟨cP, hC⟩ := oppositeCell_stable_under_modulus_change hS 1
  obtain ⟨supportedSet, hL⟩ := gram_lower_bound_filtration hS 1
  obtain ⟨cP3, hP⟩ := gram_lower_bound_variant hS 1
  obtain ⟨cI, hI⟩ := gram_lower_bound_assembled hS 1
  obtain ⟨cF, hF⟩ := FiberNormUpperBound.genericFiber_normFromZero_sq_le hS
  obtain ⟨cO, hO⟩ := FiberNormUpperBound.exists_threshold_band_approximation_bound hS
  refine ⟨cP + supportedSet + cP3 + cI + cF + cO + 100 * (supportedSet + cP3 + cI + 1) + 10, fun c hc w sc g hR hG Pl Rest σ _ _ _ _ _ e st m l L q₀ N Q _ _ H hLevelSet
    lo hi hsupp hHiLe6 hlh denominator3 hLiftValid hEval13 Θ hm hQ hNLogYLe hH hOneLeBetaT6 J k ν hν hThreeLeK2 hKBound15 hNuAbsLe2 hNontrivial2 σ' hσ1 hSigmaLeLo hInterp3 hΛ Z hDataZ D hGEq15 hREq3 hDz => ?_⟩
  have hApplied := scale_bounds_of_harmonic_balance (by omega) hR hσ1 hOneLeBetaT6 hNLogYLe hΛ
  obtain ⟨hHundredLeT, hOneLeBetaT, hThetaGe, hThetaLeSq2, hn, hFinal⟩ := hApplied
  have hBetaTPowLeG : ∀ c' : ℕ, c' ≤ c → (g.β * sc.T) ^ c' ≤ sc.G := fun c' hc' =>
    le_trans (pow_le_pow_right₀ hOneLeBetaT hc') hG
  have hSize2 : ∀ c' : ℕ, c' ≤ c → LevelInductionData c' sc g e st m l L q₀ N Q H := fun c' hc' =>
    levelData_mono_exponent hc' hHundredLeT hOneLeBetaT hThetaGe hLevelSet
  have hHarmonicBalance : ∀ c' : ℕ, c' ≤ c → ScaleConditions2 c' sc g := fun c' hc' => ScaleConditions2.mono hc' hR
  have hM1 : (1 : ℝ) ≤ (Fintype.card σ : ℝ) := by exact_mod_cast Fintype.card_pos
  have hOneLeSigma : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have hOneLe29 : (1 : ℝ) ≤ k := by exact_mod_cast (le_trans (by norm_num) hThreeLeK2)
  have hSigmaLeRpow : (σ' : ℝ) ≤ (σ' : ℝ) ^ ((3 : ℝ) / 2) := by
    calc (σ' : ℝ) = (σ' : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (σ' : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hOneLeSigma (by norm_num)
  have hLoPos : (0 : ℝ) < lo := lt_of_lt_of_le zero_lt_one (le_trans hOneLeSigma hSigmaLeLo)
  have hHiNonneg : 0 ≤ hi := le_trans hLoPos.le hlh
  have hThetaNonneg : (0 : ℝ) ≤ Θ := by linarith
  have hOneLePhi2 : (1 : ℝ) ≤ Θ ^ (cF + 2) := one_le_pow₀ (by linarith)
  have hThetaSqLePow : Θ ^ 2 ≤ Θ ^ (cF + 2) := pow_le_pow_right₀ (by linarith) (by omega)
  have hThetaPowLePow : Θ ^ cF ≤ Θ ^ (cF + 2) := pow_le_pow_right₀ (by linarith) (by omega)
  have hConstLe : ((100 * (supportedSet + cP3 + cI + 1) : ℕ) : ℝ) * Θ ^ (cF + 2) ≤ Θ ^ c :=
    nat_mul_pow_le_pow (by omega) hThetaLeSq2
  have hSqrtAux : √(Fintype.card σ : ℝ) ≤ (Fintype.card σ : ℝ) := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hOppositeNormSqLe : ∀ u : ℤ, (|u| : ℝ) ≤ H →
      norm2 ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y Z) ^ 2 ≤ totalSelfEnergy sc.n st + sc.T⁻¹ := by
    intro u hu
    have h := (hC cP le_rfl w sc g (hHarmonicBalance cP (by omega)) (hBetaTPowLeG cP (by omega)) e st m l L q₀ N Q H
      (hSize2 cP (by omega)) J u hu).2.1 Z hDataZ
    rw [pow_one] at h
    linarith [(abs_le.1 h).2]
  constructor
  · exact hO c (by omega) w sc g hR hG e st m l L q₀ N Q H hLevelSet lo hi hsupp hHiLe6 hlh denominator3 hLiftValid hEval13 Θ hm hQ hNLogYLe hH hOneLeBetaT6
      J ν hν hThreeLeK2 hKBound15 hNuAbsLe2 hNontrivial2 σ' hσ1 hSigmaLeLo hInterp3 hΛ Z hDataZ D hGEq15 hREq3 hDz
  · intro s hs hsProp
    have affine_height_le_projection_add_const := hL supportedSet le_rfl w sc g (hHarmonicBalance supportedSet (by omega)) (hBetaTPowLeG supportedSet (by omega)) e st m l L q₀ N Q H (hSize2 supportedSet (by omega))
      lo hi hsupp hHiLe6 hlh denominator3 hLiftValid hEval13 Θ hm hQ J ν hν hThreeLeK2 hKBound15 hNuAbsLe2 σ' hσ1 hSigmaLeLo hInterp3 (hFinal supportedSet (by omega)) Z hDataZ (2 + (σ' : ℝ) / sc.T ^ 2)
      (by positivity) s hs hsProp D hGEq15 hDz
    rw [pow_one] at affine_height_le_projection_add_const
    have hp : (((s : ℚ), (1 : ℚ)) : ℚ × ℚ) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
    have affine_height_linear_forms_le_add_const := hF cF le_rfl w sc g (hHarmonicBalance cF (by omega)) (hBetaTPowLeG cF (by omega)) e st m l L q₀ N Q H
      (hSize2 cF (by omega)) lo hi hsupp hHiLe6 hlh Θ hm hQ hNLogYLe hOneLeBetaT6 J ν hν hThreeLeK2 hKBound15 hNuAbsLe2 (fun u => (hNontrivial2 u).1) σ' hσ1 hSigmaLeLo
      hInterp3 (hFinal cF (by omega)) Z hDataZ D hGEq15 hREq3 hDz _ hp
    have hcs := hOppositeNormSqLe s hs
    rw [MetricCone.dist_sq_eq_norm_sq_sub_inner, MetricCone.normOf_smul, MetricCone.inner_smul_right2]
    push_cast
    have hK : (14 * (supportedSet : ℝ) + 4) * Θ ^ (cF + 2) ≤ Θ ^ c := by
      refine le_trans ?_ hConstLe
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      push_cast
      have : (0 : ℝ) ≤ cP3 := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ cI := Nat.cast_nonneg _
      linarith
    refine le_trans (le_of_eq ?_) (energy_budget_inequality hOneLe29 hOneLeSigma (by linarith) (by linarith) hM1 (Real.sqrt_nonneg _) hSqrtAux hSigmaLeRpow hHiNonneg (Real.sqrt_nonneg _)
      (Nat.cast_nonneg supportedSet) (by positivity) (by positivity) hThetaSqLePow hThetaPowLePow hOneLePhi2 hK affine_height_linear_forms_le_add_const hcs affine_height_le_projection_add_const)
    ring

end ZetaTheory.IsAdmissibleZeta
