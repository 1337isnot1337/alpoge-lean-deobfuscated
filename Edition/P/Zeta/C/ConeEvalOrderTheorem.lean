/- Reading edition
Under the main approximation and band approximant hypotheses, chooses constants so that
a restricted cone prime evaluation approximating budget evaluations within Θ^(−A′) for
most good primes implies the full evaluation approximates within Θ^(−A), with A′ = A +
5. The name `hkLe4` is the saturated evaluation function, and `g.schemeTensor` is a
shell set, not a tensor.
-/

module
public import P.Zeta.N.NodeGradedFamiliesAndPrimeEvaluations
public import P.Zeta.M.MainApproximationStatement
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.C.CoarsenedScalingTransferBounds
public import P.Zeta.S.SplitNodeFamilyCompatibility
public import P.Zeta.S.SplitNodeComparison
public import P.Zeta.S.SingleWeightNodeApproximation
public import P.Zeta.N.NodeFamilyRegularityBounds
public import P.Zeta.F.FullRegimeScaledStack
public import P.Zeta.E.EvaluationEquivarianceFacts
public import P.Zeta.S.ShiftedGridProfileDecreasingBounds
public import P.Zeta.M.ModulusExistenceForProfiles
public import P.Zeta.C.CoordinateSliceEquivariance
public import P.Zeta.C.CarryAssociativityTriangle
public import P.Zeta.S.ScaleParameterErrorBounds
public import P.ZeroEstimates.H.HarmonicBalanceCongruenceLemmas
public import P.ZeroEstimates.B.BandApproximantsYieldVanishingWeights

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2.ConeEvalOrderTheorem
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.Full2

set_option maxHeartbeats 800000 in
theorem order (hTS : BlockIndex3.MainApproximation) (hBandApprox : ZeroEstimates.BandApproximantExists) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ,
    ∃ A' c : ℕ,
    ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c₀ sc g →
    GridParameters c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → PrimePowerApproximation.isAdmissible2 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r k : ℕ), 1 ≤ r → k ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.schemeTensor i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
      (sc.ω.ForMostGoodPrimes (Θ ^ (-(A' : ℝ))) fun P =>
        ApproxLe (Θ ^ (-(A' : ℝ))) (conePrimeEval (w := w) sc.n (IsSaturated2.shiftMonomialRows r k (IsSaturated2.totalDegreeCutoffMonomialTable r (r - k) k (gridWeightSum g f))) P)
          (fun E => hkLe4 sc.n ϖ (r - k) k g f P (restrictCoordSlice k (r - k) E))) →
      sc.ω.ForMostGoodPrimes (Θ ^ (-(A : ℝ))) fun P =>
        ApproxLe (Θ ^ (-(A : ℝ))) (conePrimeEval (w := w) sc.n (IsSaturated2.shiftMonomialRows r k (IsSaturated2.totalDegreeCutoffMonomialTable r (r - k) k (gridWeightSum g f))) P)
          (hkLe4 sc.n ϖ r 0 g f P) := by
  obtain ⟨cS, hSplitNodeCompat⟩ := split_node_family_compat
  obtain ⟨relationDegreeBound, hSB⟩ := exists_split_node_approx
  obtain ⟨cH, hSingleWeightCompat⟩ := single_weight_family_compat
  refine ⟨cS + relationDegreeBound + cH, fun ce _ A => ?_⟩
  obtain ⟨modulusExponent, K, -, hModulusParameters⟩ := ModulusExistence.exists_parameters_with_log_bounds hBandApprox ce
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = cS + relationDegreeBound + cH + modulusExponent + 729 * (A + 5) + 1000000 * (K + 2) + 20 * ce + 10000 :=
    ⟨_, rfl⟩
  refine ⟨A + 5, c, ?_⟩
  intro w sc g hR hW hG hT hΛ he Θ r k h1 hk hrn hrLeTheta hHundredLeTheta hThetaPow hNormY hβ hη ϖ i₀ hK hϖ f hf ht hRestrictedApprox
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hThetaPos : (0 : ℝ) < Θ := by linarith
  have hOneLeBeta : (1 : ℝ) ≤ g.β := (one_le_pow₀ hOneLeT).trans hW.2.2.1
  have hOneLeBetaMulT : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeT
  have hOneLeG : (1 : ℝ) ≤ sc.G := (one_le_pow₀ hOneLeBetaMulT).trans hG
  have hGridParametersOfLe : ∀ c' : ℕ, c' ≤ c → GridParameters c' sc g sc.T := fun c' h => GridParameters.antitone_exponent2 hW hOneLeT h
  have mG : ∀ c' : ℕ, c' ≤ c → (g.β * sc.T) ^ c' ≤ sc.G := fun c' h => (pow_le_pow_right₀ hOneLeBetaMulT h).trans hG
  have hGPowLeLambdaMono : ∀ c' : ℕ, c' ≤ c → sc.G ^ c' ≤ sc.ω.Λ := fun c' h => (pow_le_pow_right₀ hOneLeG h).trans hΛ
  have mΘ : ∀ c' : ℕ, c' ≤ c → Θ ^ c' ≤ sc.T := fun c' h => (pow_le_pow_right₀ hOneLeTheta h).trans hThetaPow
  have hRS : ScaleConditions2 cS sc g := ScaleConditions2.mono (by omega) hR
  have hScaleRelation : ScaleConditions2 relationDegreeBound sc g := ScaleConditions2.mono (by omega) hR
  have hScaleHigh : ScaleConditions2 cH sc g := ScaleConditions2.mono (by omega) hR
  have hSubAddCancel : r - k + k = r := Nat.sub_add_cancel hk
  have hThetaLeT : Θ ≤ sc.T := by simpa using mΘ 1 (by omega)
  obtain ⟨q', q, Q', Q, q₀, _, _, _, _, _, hTauQPrimeLower, hqAux, hqScaleBound, hQq, hQQ', hq₀, hqZeroAux, lq, hScaleLower3, hScaleIntermediate, hScaleUpper2, ⟨J⟩, ⟨J₁⟩,
      ⟨splitNodeFamily⟩, ⟨J'⟩⟩ := hModulusParameters w sc g hR.1.2 (hGridParametersOfLe modulusExponent (by omega)) (mG modulusExponent (by omega)) hT he Θ r k h1 hk hrn hrLeTheta hHundredLeTheta
    (mΘ modulusExponent (by omega)) hNormY hβ f hf
  have hKLeThetaPow : (K : ℝ) ≤ Θ ^ K := by
    calc (K : ℝ) ≤ 2 ^ K := by exact_mod_cast Nat.lt_two_pow_self.le
      _ ≤ Θ ^ K := pow_le_pow_left₀ (by norm_num) (by linarith) K
  have hK0 : (0 : ℝ) ≤ K * Θ := mul_nonneg (Nat.cast_nonneg K) hThetaPos.le
  obtain ⟨Z, hZDef⟩ : ∃ Z : ℝ, Z = Θ ^ (K + 2) := ⟨_, rfl⟩
  have hTwoKThetaLeZ : 2 * K * Θ ≤ Z := by
    have h2 : (2 : ℝ) * K ≤ Θ * Θ ^ K := mul_le_mul (by linarith) hKLeThetaPow (Nat.cast_nonneg K) hThetaPos.le
    calc 2 * K * Θ ≤ Θ * Θ ^ K * Θ := mul_le_mul_of_nonneg_right h2 hThetaPos.le
      _ = Z := by rw [hZDef]; ring
  have hThetaSqLeZ : Θ ^ 2 ≤ Z := hZDef ▸ pow_le_pow_right₀ hOneLeTheta (by omega)
  have hHundredThetaLeSq : 100 * Θ ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hHundredLeTheta hThetaPos.le
  have hHundredLeZ : 100 ≤ Z := by linarith
  have hZPowLeT : Z ^ 1000000 ≤ sc.T := by rw [hZDef, ← pow_mul]; exact mΘ _ (by omega)
  have hZLeTRoot : Z ≤ sc.T ^ (1 / 1000 : ℝ) :=
    GradedTransfer.le_rpow_of_pow_le_of_inv_le (N := 1000) (by norm_num) (by linarith) hOneLeT
      (by rw [hZDef, ← pow_mul]; exact mΘ _ (by omega)) (by norm_num)
  have hLeZOfLeKTheta : ∀ x : ℝ, x ≤ K * Θ → x ≤ Z := fun x hx => by linarith
  have hLogSmallQSum : Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hLogLargeQSum : Real.log Q + Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hLogQZero : Real.log q₀ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hrLeZ : (r : ℝ) ≤ Z := by linarith
  have hrAddFourLeTRoot : (r : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hσ : (Fintype.card (Unit × Fin (r + 1)) : ℝ) = r + 1 := by simp
  have hnm : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [hσ]; linarith
  have hCardLeZ : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ Z := by rw [hσ]; linarith
  have hc' : ((10 * r : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by push_cast; linarith
  have hnLogYLeZ : sc.n * Real.log sc.Y ≤ Z := by linarith
  have hGPowLeLambda : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ := hGPowLeLambdaMono _ (by omega)
  have hGHundredLeLambda : sc.G ^ 100 ≤ sc.ω.Λ := hGPowLeLambdaMono _ (by omega)
  obtain ⟨hTLeVarpi, hVarpiLe, R, hR1, hSqBound⟩ := ScaleParameterBounds2.window_scale_bounds_exist_R hW (by omega) hG hK hϖ
  have hGoodPrimeExceedsR := ScaleParameterBounds2.good_primes_exceed_r hW (by omega) (hrLeTheta.trans hThetaLeT)
  let saturatedEval : ∀ P : Nat.Primes, (SampleDomain → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F :=
    fun P E => if r < (P : ℕ) then hkLe4 sc.n ϖ (r - k) k g f P (restrictCoordSlice k (r - k) E) else 0
  have hyS : ∀ P ∈ sc.ω.S, saturatedEval P = fun E => hkLe4 sc.n ϖ (r - k) k g f P (restrictCoordSlice k (r - k) E) := by
    intro P hP
    funext E
    simp only [saturatedEval, if_pos (hGoodPrimeExceedsR P hP)]
  have hSpanLinesEqv : ∀ P, Eqv (saturatedEval P) := by
    intro P
    by_cases hP : r < (P : ℕ)
    · have hy : saturatedEval P = fun E => hkLe4 sc.n ϖ (r - k) k g f P (restrictCoordSlice k (r - k) E) := by
        funext E
        simp only [saturatedEval, if_pos hP]
      rw [hy]
      exact CoordinateSlicing.saturatedEval_eqv sc.n ϖ hSubAddCancel g hf P hP
    · have hy : saturatedEval P = fun _ => 0 := by
        funext E
        simp only [saturatedEval, if_neg hP]
      rw [hy]
      intro γ E _
      exact action_zero γ
  have hτ1 : sc.τ ≤ 1 := by
    have he1 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one hTPos]
      have := sc.power_bound
      have : 1 / sc.T ≤ 1 := by rw [div_le_one hTPos]; exact hOneLeT
      linarith
    exact sc.tauBound2.trans (pow_le_one₀ (div_nonneg sc.tPowInvPos.le hTPos.le) he1)
  have hTauPos := sc.tauPos
  have hqPrimeLeQPrime : (q' : ℝ) ≤ Q' := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hOneLeT)) hqScaleBound
  have hTauQPrimeBound : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' := hTauQPrimeLower.trans (mul_le_mul_of_nonneg_left hqPrimeLeQPrime hTauPos.le)
  have hTauQZero : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q₀ := by
    have hQPrimeLeMulT : (Q' : ℝ) ≤ Q' * sc.T := le_mul_of_one_le_right (by positivity) hOneLeT
    have hTauMulQPrimeLe : sc.τ * Q' ≤ Q' := mul_le_of_le_one_left (by positivity) hτ1
    linarith
  have hTauDivTPos : 0 < sc.τ / sc.T := div_pos hTauPos hTPos
  have hTauDivTLeTau : sc.τ / sc.T ≤ sc.τ := div_le_self hTauPos.le hOneLeT
  have hLeTauDivTMul : ∀ x y : ℝ, x * sc.T ≤ sc.τ * y → x ≤ sc.τ / sc.T * y := fun x y h => by
    rw [div_mul_eq_mul_div, le_div_iff₀ hTPos]
    exact h
  have hLowDigitSumNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 6 := by unfold PrimePowerApproximation.lowDigitSum; positivity
  obtain ⟨hFlagBound, hConstructionSpec⟩ := GradedFlag.Approximation15.scaled_stack_full_regime_cert (Φ := Unit) (r := r) hT q₀ (10 * r) hc'
    (ShiftedGridProfiles.isDecreasingProfile_normalizedShifted k g hf) (ShiftedGridProfiles.normalizedShiftedProfile_le_one h1 hk g f) J' hnm hTauQZero
    (fun _ => hLogQZero)
  have hScaledFamily : HasPrimewiseApproximation sc (sc.τ / sc.T) (StructuralData.smul (10 * r : ℝ≥0) (StructuralData.stack fun α => (J' α).toRationalApproximantFamily.toStructuralData))
      (conePrimeEval (w := w) sc.n (IsSaturated2.shiftMonomialRows r k (IsSaturated2.totalDegreeCutoffMonomialTable r (r - k) k (gridWeightSum g f)))) (20 * PrimePowerApproximation.lowDigitSum sc 6) :=
    ScaleParameterBounds2.finite_place_valuation_ring_mono (ScaleParameterBounds2.approx_congr_on_nondegenerate hFlagBound fun P E hE =>
      ShiftedGridProfiles.scaled_nodeFrameSum_normalizedShifted h1 hk g hf P hE) (by linarith)
  have sY := hSplitNodeCompat w sc g hRS (mG cS (by omega)) hT (hGPowLeLambdaMono cS (by omega)) Θ r (r - k) k h1 hSubAddCancel hrn hrLeTheta hHundredLeTheta
    (mΘ cS (by omega)) hNormY hβ hη ϖ i₀ hK hϖ f hf ht R hR1 hSqBound Q Q' hQQ' hLogLargeQSum hTauQPrimeBound J₁ splitNodeFamily
  have hYSpec4 := ScaleParameterBounds2.approx_congr_on_good_primes sY hyS
  have hSingleWeightSpecialized := hSingleWeightCompat w sc g hScaleHigh (mG cH (by omega)) hT (hGPowLeLambdaMono cH (by omega)) Θ r r 0 h1 (by omega) hrn hrLeTheta hHundredLeTheta
    (mΘ cH (by omega)) hNormY hβ hη ϖ i₀ hK hϖ f hf ht R hR1 hSqBound q q' hqAux hLogSmallQSum hTauQPrimeLower J
  obtain ⟨hScaleLower, hScaleUpper, hScaleAux4⟩ := ScaleParameterBounds2.errLevel_five_bounds hT
  have hGrowthMono := TransferCertificate.pathApprox_mono hConstructionSpec (pow_le_pow_right₀ hOneLeG (by norm_num : 4 ≤ 5))
    (pow_le_pow_right₀ hOneLeG (by norm_num : 30 ≤ 31)) hScaleAux4
  have hSplitNodeRegularityEstimate := (split_node_family_regularity hT hf hrAddFourLeTRoot J₁ splitNodeFamily (by linarith [hQQ']) hLogLargeQSum hTauQPrimeBound hGHundredLeLambda hTLeVarpi hVarpiLe hR1 hSqBound).1
  have hZeroIndexEstimate := (single_node_family_regularity hT (m := r) (k := 0) (by rw [Nat.cast_zero, add_zero]; exact hrAddFourLeTRoot)
    (ShiftedGridProfiles.isDecreasingProfile_bandIndicator g hf) (ShiftedGridProfiles.grid_indicator_le_one g f) J (by linarith [hqAux]) hLogSmallQSum
    hTauQPrimeLower hGHundredLeLambda hTLeVarpi hVarpiLe hR1 hSqBound).1
  have hLowDigitSumLeThetaPow : PrimePowerApproximation.lowDigitSum sc 6 ≤ Θ ^ (-((A + 5 : ℕ) : ℝ)) := ScaleParameterBounds2.errLevel_six_le_theta_pow hOneLeTheta (mΘ _ (by omega))
  obtain ⟨hvu, hu1⟩ := ScaleParameterBounds2.theta_pow_neg_gap_bounds hHundredLeTheta A
  have hThetaNegPowNonneg : 0 ≤ Θ ^ (-((A + 5 : ℕ) : ℝ)) := by positivity
  have hD : sc.ω.ForMostGoodPrimes (1 / 4) fun P => ApproxLe (Θ ^ (-((A + 5 : ℕ) : ℝ)))
      (conePrimeEval (w := w) sc.n (IsSaturated2.shiftMonomialRows r k (IsSaturated2.totalDegreeCutoffMonomialTable r (r - k) k (gridWeightSum g f))) P) (saturatedEval P) :=
    PrimeWeights2.ForMostGoodPrimes.mono sc.ω hRestrictedApprox (by linarith) fun P hP h => by
      rw [hyS P hP]
      exact h
  have hUp := GradedTransfer.up (σ := Unit × Fin (r + 1)) (Q := fun _ => q₀) (q := fun _ => Q') hT he hGPowLeLambda hHundredLeZ hZPowLeT hnLogYLeZ
    hTauDivTPos hTauDivTLeTau hCardLeZ (fun _ => hLeTauDivTMul _ _ (by linarith)) (fun _ => hLeZOfLeKTheta _ hScaleLower3) (fun _ => hLeTauDivTMul _ _ hq₀)
    (fun _ => hLeZOfLeKTheta _ hScaleUpper2) (by linarith) hScaleLower hGrowthMono hSplitNodeRegularityEstimate
    (fun P => ShiftedGridProfiles.conePrimeEval_equivariant g hf P) hSpanLinesEqv hScaledFamily hYSpec4 hD
  have hSub := hSB w sc g hScaleRelation (mG relationDegreeBound (by omega)) hT (hGPowLeLambdaMono relationDegreeBound (by omega)) Θ r (r - k) k h1 hSubAddCancel hrn hrLeTheta hHundredLeTheta
    (mΘ relationDegreeBound (by omega)) hNormY hβ hη ϖ i₀ hK hϖ f hf ht R hR1 hSqBound Q Q' q q' hqScaleBound hQq hQQ' hqAux hLogLargeQSum hLogSmallQSum hTauQPrimeLower
    J₁ splitNodeFamily J
  have hFamilyEstimate := CarryAssociativity.le_triangle_scaled_stack hT hnm hqScaleBound hLogQZero J' (10 * r) hUp hSub
  have hsq : √((Fintype.card (Unit × Fin (r + 1)) : ℝ)) ≤ Z := by
    rw [hσ]
    have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hle : (r : ℝ) + 1 ≤ ((r : ℝ) + 1) ^ 2 := by
      have hOneLeRAddOne : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith
      calc (r : ℝ) + 1 = ((r : ℝ) + 1) * 1 := (mul_one _).symm
        _ ≤ ((r : ℝ) + 1) * ((r : ℝ) + 1) := mul_le_mul_of_nonneg_left hOneLeRAddOne (by linarith)
        _ = ((r : ℝ) + 1) ^ 2 := (sq _).symm
    have hs : √((r : ℝ) + 1) ≤ (r : ℝ) + 1 := (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by linarith))
    linarith
  have hchain := ScaleParameterBounds2.scaled_errLevel_one_le_six hT hZLeTRoot hrLeZ (Real.sqrt_nonneg _) hsq
  have hTransferEstimate := TransferCertificate.le_mono_error2 hFamilyEstimate (show _ ≤ 2 * Θ ^ (-((A + 5 : ℕ) : ℝ)) + 300 * PrimePowerApproximation.lowDigitSum sc 6 by linarith)
  have hDropUnitResult := GradedTransfer.dropUnit (σ := Unit × Fin (r + 1)) (Q := fun _ => q₀) (q := fun _ => q') hT he hGPowLeLambda hHundredLeZ hZPowLeT
    hnLogYLeZ hTauDivTPos hTauDivTLeTau hCardLeZ (fun _ => hLeTauDivTMul _ _ (by linarith)) (fun _ => hLeZOfLeKTheta _ hqZeroAux)
    (fun _ => hLeTauDivTMul _ _ ((mul_le_mul_of_nonneg_right hqPrimeLeQPrime hTPos.le).trans hq₀)) (fun _ => hLeZOfLeKTheta _ hScaleUpper2) hTransferEstimate hScaleLower hGrowthMono hZeroIndexEstimate
    (fun P => ShiftedGridProfiles.conePrimeEval_equivariant g hf P) (fun P => ConeApproximationAssembly.eqv_saturatedPrimeEval sc.n ϖ r 0 g hf P) hScaledFamily hSingleWeightSpecialized
  refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω hDropUnitResult (by linarith) fun P _ hP => ?_
  intro E E' hE
  exact (hP E E' hE).trans (by linarith)

end ZetaTheory.Full2.ConeEvalOrderTheorem
