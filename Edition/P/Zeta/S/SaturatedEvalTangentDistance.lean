/- Reading edition
Assuming the main approximation and band approximant hypotheses, proves that for most
primes the saturated evaluation lies within Θ to the power −A of a tangent-type evaluation
for all nondegenerate inputs.
-/

module
public import P.Zeta.N.NodeGradedFamiliesAndPrimeEvaluations
public import P.Zeta.M.MainApproximationStatement
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.C.ConeEvaluationPolynomialApprox
public import P.Zeta.S.SingleWeightNodeApproximation
public import P.Zeta.N.NodeFamilyRegularityBounds
public import P.Zeta.C.CoarsenedScalingTransferBounds
public import P.Zeta.E.EvaluationEquivarianceFacts
public import P.Zeta.B.BandApproximantsToVanishingWeights
public import P.Zeta.T.TripleGridProfileAndDigitBounds
public import P.Zeta.N.NondegenerateUnitReindexing
public import P.Zeta.G.GridProfileWindowEstimates
public import P.Zeta.D.DominatedWindowModuliExistence
public import P.ZeroEstimates.H.HarmonicBalanceCongruenceLemmas
public import P.ZeroEstimates.B.BandApproximantsYieldVanishingWeights

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2.SaturationEstimates
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.Full2

set_option maxHeartbeats 800000 in
theorem saturatedEval_dist_tangent_bound (hTS : BlockIndex3.MainApproximation) (hRH2 : ZeroEstimates.BandApproximantExists) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ,
    ∃ C c : ℕ, 1 ≤ C ∧ ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c₀ sc g →
    GridParameters c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → PrimePowerApproximation.isAdmissible2 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r : ℕ), 1 ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.schemeTensor i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
      sc.ω.ForMostGoodPrimes (Θ ^ (-(A : ℝ))) fun P =>
        ∀ E : SampleDomain → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n), Uniform2 E →
          dist (hkLe4 (w := w) sc.n ϖ r 0 g f P E) (conePrimeEval (w := w) sc.n (IsSaturated2.columnCutoffMonomialTable r (gridWeightSum g f)) P E) ≤
            Θ ^ (-(A : ℝ)) := by
  obtain ⟨cP, hPBound⟩ := conePrimeEval_approx_theta_power hTS hRH2
  obtain ⟨cS, hSSpec⟩ := single_weight_family_compat
  refine ⟨cP + cS, fun ce hce A => ?_⟩
  obtain ⟨tailSum, tailDepth, hTail⟩ := hPBound ce (by omega) (2 * A + 10)
  obtain ⟨cF, hF⟩ := ZetaTheory.WeightedStepFiberCompatibility.GridBandApproximation.vanishing_weights_of_band_approximants hRH2 ce
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = tailDepth + cS + cF + (10000 + 20 * ce) + 2000000 + 1000 * (cF + 31) +
      729 * (2 * A + 10) := ⟨_, rfl⟩
  refine ⟨tailSum + 1, c, by omega, ?_⟩
  intro w sc g hBalance hValid hBetaTPowLeG hScaleOk hGPowLeLambda4 he Θ r hr1 hrn hrAux3 hΘ hThetaPowLeT hNormY hEtaBound2 hη ϖ i₀ hi₀ hIZeroBound hϖ f hfSpec hf
  rcases sc.ω.S.eq_empty_or_nonempty with hS | ⟨P₀, hP₀⟩
  · refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.for_most_good_primes_of_forall_mem sc.ω (Q := fun _ => False) fun P hP => ?_)
      (Real.rpow_nonneg (by linarith) _) fun _ _ h => h.elim
    rw [hS] at hP
    exact absurd hP (Finset.notMem_empty P)
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos : 0 < sc.T := by linarith
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hThetaPos : 0 < Θ := by linarith
  have hOneLeG : (1 : ℝ) ≤ sc.G := hOneLeT.trans sc.threshold_le_half
  have hHundredLeG : (100 : ℝ) ≤ sc.G := sc.hundred_le_T.trans sc.threshold_le_half
  obtain ⟨-, hExp, hTPowLeBeta, hBetaTPowLeLo, -, -, -, -⟩ := id hValid
  have hBetaPos : 0 < g.β := g.betaPos
  have hTSqLeBeta : sc.T ^ 2 ≤ g.β := (pow_le_pow_right₀ hOneLeT (by omega)).trans hTPowLeBeta
  have hHundredTLeTSq : 100 * sc.T ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right sc.hundred_le_T hTPos.le
  have hHundredLeBeta : 100 ≤ g.β := by linarith [sc.hundred_le_T]
  have hHundredLeBetaT : 100 ≤ g.β * sc.T := hHundredLeBeta.trans (le_mul_of_one_le_right hBetaPos.le hOneLeT)
  have hTLeBetaT : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left hTPos.le (by linarith)
  have hOneLeBetaT : (1 : ℝ) ≤ g.β * sc.T := by linarith
  have hTenBetaTLeSq : 10 * (g.β * sc.T) ≤ (g.β * sc.T) ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hBetaTSqLeLo : (g.β * sc.T) ^ 2 ≤ sc.lo := (pow_le_pow_right₀ hOneLeBetaT (by omega)).trans hBetaTPowLeLo
  have hBetaTLeG : g.β * sc.T ≤ sc.G :=
    (le_self_pow₀ hOneLeBetaT (by omega : c ≠ 0)).trans hBetaTPowLeG
  have hThetaLeT2 : Θ ≤ sc.T := (le_self_pow₀ hOneLeTheta (by omega)).trans hThetaPowLeT
  have hI0LeK : i₀ ≤ g.K := by omega
  have hOneLeExpIndexEta : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.etaPos.le)
  have hExpLeT : Real.exp (i₀ * g.η) ≤ sc.T :=
    le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hI0LeK) g.etaPos.le)) hExp
  have hBetaLeMulExp : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right hBetaPos.le hOneLeExpIndexEta
  have hMulExpLeBetaT : g.β * Real.exp (i₀ * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hExpLeT hBetaPos.le
  have hTLeVarpi : sc.T ≤ (ϖ : ℝ) := by rw [hϖ]; linarith
  have hVarpiLeG : (ϖ : ℝ) ≤ sc.G := by rw [hϖ]; linarith
  have hVarpiPosReal : (0 : ℝ) < ϖ := by linarith
  have hVarpiPos : 0 < ϖ := by exact_mod_cast hVarpiPosReal
  have hPrimeProps : ∀ P ∈ sc.ω.S, 7 ≤ (P : ℕ) ∧ r < (P : ℕ) ∧ 4 * (ϖ : ℝ) < ((P : ℕ) : ℝ) ∧
      ((P : ℕ) : ℝ) ≤ sc.Y := by
    intro P hP
    have hw := sc.bounded2 P hP
    have h4 : 4 * (ϖ : ℝ) < sc.lo := by rw [hϖ]; linarith
    have hrLtLo : (r : ℝ) < sc.lo := by linarith
    have h7 : (7 : ℝ) ≤ sc.lo := by linarith
    refine ⟨by exact_mod_cast h7.trans hw.1, by exact_mod_cast hrLtLo.trans_le hw.1, by linarith [hw.1], hw.2⟩
  have hSevenLeY : (7 : ℝ) ≤ sc.Y := by
    have h := hPrimeProps P₀ hP₀
    have : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast h.1
    linarith [h.2.2.2]
  have hOneLeY : (1 : ℝ) ≤ sc.Y := by linarith
  have hOneLeYPow : (1 : ℝ) ≤ sc.Y ^ sc.n := one_le_pow₀ hOneLeY
  have hLogYNonneg : 0 ≤ Real.log sc.Y := Real.log_nonneg hOneLeY
  have hNLogYNonneg : 0 ≤ sc.n * Real.log sc.Y := mul_nonneg (Nat.cast_nonneg _) hLogYNonneg
  have hLogBetaTNonneg : 0 ≤ Real.log (g.β * sc.T) := Real.log_nonneg hOneLeBetaT
  have hYPowNeZero : sc.Y ^ sc.n ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos hOneLeYPow)
  have hBetaTNeZero : g.β * sc.T ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos hOneLeBetaT)
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hThetaPowLeRoot : ∀ k m : ℕ, 0 < m → k * m ≤ c → Θ ^ k ≤ sc.T ^ (1 / (m : ℝ)) := fun k m hm hKMLeC =>
    WindowAuxLemmas.pow_le_rpow_inv hOneLeTheta hThetaPowLeT (by exact_mod_cast hm) (by exact_mod_cast hKMLeC)
  have hThetaSqLeRoot : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h := hThetaPowLeRoot 2 1000 (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  have hHundredThetaLeThetaSq : 100 * Θ ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hΘ hThetaPos.le
  have hcF : cF ≤ c := by omega
  have hLogYPowLeTheta : Real.log (sc.Y ^ sc.n) ≤ Θ := by rw [Real.log_pow]; exact hNormY
  have hThetaCFLeRoot : Θ ^ (cF + 31) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h := hThetaPowLeRoot (cF + 31) 1000 (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  obtain ⟨q, q', hqPos, hqPrimePos, hqSpec, hYPowMulLe, hqAux, hLogEstimate, hTauQPrimeLower⟩ := WindowAuxLemmas.exists_parameters_with_log_bounds (r := r) (c := cF) hOneLeYPow
    hLogYPowLeTheta hHundredLeBetaT hEtaBound2 hOneLeT hTLeBetaT hrAux3 hΘ hThetaCFLeRoot hBetaPos rfl hBalance.1.2
  haveI : NeZero q := ⟨hqPos.ne'⟩
  haveI : NeZero q' := ⟨hqPrimePos.ne'⟩
  have hLogQLeT : Real.log q ≤ sc.T := by
    have hLogQPrimeNonneg : 0 ≤ Real.log q' := Real.log_nonneg (Nat.one_le_cast.2 hqPrimePos)
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
        _ = sc.T := Real.rpow_one _
    linarith
  set R : ℕ := ⌈(ϖ : ℝ) * sc.G ^ 2⌉₊ with hRAux
  have hVarpiGSqLeR : (ϖ : ℝ) * sc.G ^ 2 ≤ R := Nat.le_ceil _
  have hRLeGFour : (R : ℝ) ≤ sc.G ^ 4 := by
    have h1 : (R : ℝ) < (ϖ : ℝ) * sc.G ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (ϖ : ℝ) * sc.G ^ 2 ≤ sc.G * sc.G ^ 2 := mul_le_mul_of_nonneg_right hVarpiLeG (sq_nonneg _)
    have h3 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ hOneLeG
    have h4 : 100 * sc.G ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul_of_nonneg_right hHundredLeG (by linarith)
    have e1 : sc.G * sc.G ^ 2 = sc.G ^ 3 := by ring
    have e2 : sc.G * sc.G ^ 3 = sc.G ^ 4 := by ring
    linarith
  obtain ⟨J⟩ := hF w sc g (GridParameters.antitone_exponent2 hValid hOneLeT hcF) ((pow_le_pow_right₀ hOneLeBetaT hcF).trans hBetaTPowLeG) he hBalance.1.2
    (bandIndicatorProfile2 g f) q (ZetaTheory.TripleGridProfileHelpers.isDecreasingProfile_gridProfile g f hfSpec) (WindowAuxLemmas.isBandConstant_gridProfile g f)
    (WindowAuxLemmas.grid_indicator_le_one g f) hYPowMulLe hLogQLeT
  have hCSLeC : cS ≤ c := by omega
  have hSResult := hSSpec w sc g (ScaleConditions2.mono (by omega) hBalance) ((pow_le_pow_right₀ hOneLeBetaT hCSLeC).trans hBetaTPowLeG) hScaleOk
    ((pow_le_pow_right₀ hOneLeG hCSLeC).trans hGPowLeLambda4) Θ r r 0 hr1 (by simp) hrn hrAux3 hΘ ((pow_le_pow_right₀ hOneLeTheta hCSLeC).trans hThetaPowLeT)
    hNormY hEtaBound2 hη ϖ i₀ hIZeroBound hϖ f hfSpec hf R hVarpiGSqLeR hRLeGFour q q' hqSpec hqAux hTauQPrimeLower J
  have hG100LeLambda : sc.G ^ 100 ≤ sc.ω.Λ := (pow_le_pow_right₀ hOneLeG (by omega)).trans hGPowLeLambda4
  have hRPlusFourLeRoot : (r : ℝ) + ((0 : ℕ) : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by push_cast; linarith
  have hQLowerBound : (3 : ℝ) ^ r * ((r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 10 ≤ (q : ℝ) :=
    le_trans (le_of_eq (by ring)) hqSpec
  have hAuxApplied := (single_node_family_regularity (w := w) hScaleOk hRPlusFourLeRoot (ZetaTheory.TripleGridProfileHelpers.isDecreasingProfile_gridProfile g f hfSpec)
    (WindowAuxLemmas.grid_indicator_le_one g f) J hQLowerBound hqAux hTauQPrimeLower hG100LeLambda hTLeVarpi hVarpiLeG hVarpiGSqLeR hRLeGFour).1
  have hLowDigitFiveLe : 10 * PrimePowerApproximation.lowDigitSum sc 5 ≤ sc.T ^ (-(1 / 400 : ℝ)) := by
    unfold PrimePowerApproximation.lowDigitSum
    exact WindowAuxLemmas.ten_mul_rpow_fifth_le_400 hScaleOk.1
  have hZT : (100 * Θ) ^ 1000000 ≤ sc.T := by
    calc (100 * Θ) ^ 1000000 ≤ (Θ ^ 2) ^ 1000000 := pow_le_pow_left₀ (by positivity) hHundredThetaLeThetaSq _
      _ = Θ ^ 2000000 := by rw [← pow_mul]
      _ ≤ Θ ^ c := pow_le_pow_right₀ hOneLeTheta (by omega)
      _ ≤ sc.T := hThetaPowLeT
  have hτ' : 0 < sc.τ / sc.T := div_pos sc.tauPos hTPos
  have hTauDivLe : sc.τ / sc.T ≤ sc.τ := div_le_self sc.tauPos.le hOneLeT
  have hcard : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ 100 * Θ := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    linarith
  have hYPowLeTauQ : 10 * sc.Y ^ sc.n ≤ sc.τ / sc.T * q' := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hTPos]
    linarith
  have hGPowLeLambda : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ := (pow_le_pow_right₀ hOneLeG (by omega)).trans hGPowLeLambda4
  have M2 := GradedTransfer.norm_fixedProj_le_for_most_primes hScaleOk he hGPowLeLambda (by linarith : (100 : ℝ) ≤ 100 * Θ) hZT (by linarith) hτ' hTauDivLe hcard
    (q := fun _ : Unit × Fin (r + 1) => q') (fun _ => hYPowLeTauQ) (fun _ => by linarith) hLowDigitFiveLe hAuxApplied
    (fun P => ConeApproximationAssembly.eqv_saturatedPrimeEval sc.n ϖ r 0 g hfSpec P) hSResult
  have hTailDepthLeC : tailDepth ≤ c := by omega
  have hCeilLeIota : ⌈(tailSum : ℝ) * Real.log Θ / g.η⌉₊ ≤ i₀ := by
    refine le_trans (Nat.ceil_mono ?_) hi₀
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg hOneLeTheta)) g.etaPos.le
    push_cast
    linarith
  have hSumBound := PrimeWeights2.forMostGoodPrimes_finset_conj sc.ω (Finset.range (r + 1)) (fun _ => Θ ^ (-((2 * A + 10 : ℕ) : ℝ)))
    (fun k P => ApproxLe (Θ ^ (-((2 * A + 10 : ℕ) : ℝ)))
      (conePrimeEval (w := w) sc.n (IsSaturated2.shiftMonomialRows r k (IsSaturated2.totalDegreeCutoffMonomialTable r (r - k) k (gridWeightSum g f))) P) (hkLe4 sc.n ϖ r 0 g f P))
    (fun k hk => hTail w sc g (ScaleConditions2.mono (by omega) hBalance) (GridParameters.antitone_exponent2 hValid hOneLeT hTailDepthLeC)
      ((pow_le_pow_right₀ hOneLeBetaT hTailDepthLeC).trans hBetaTPowLeG) hScaleOk ((pow_le_pow_right₀ hOneLeG hTailDepthLeC).trans hGPowLeLambda4) he Θ r k hr1
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hrn hrAux3 hΘ ((pow_le_pow_right₀ hOneLeTheta hTailDepthLeC).trans hThetaPowLeT) hNormY hEtaBound2 hη
      ϖ i₀ hCeilLeIota hIZeroBound hϖ f hfSpec hf)
  set a : ℝ := Θ ^ A with hAEq6
  have ha : 1 ≤ a := one_le_pow₀ hOneLeTheta
  have hThetaPowEq : Θ ^ (2 * A + 10) = a ^ 2 * Θ ^ 10 := by rw [hAEq6]; ring
  have hA' : Θ ^ (-((2 * A + 10 : ℕ) : ℝ)) = (a ^ 2 * Θ ^ 10)⁻¹ := by
    rw [Real.rpow_neg hThetaPos.le, Real.rpow_natCast, hThetaPowEq]
  have hA : Θ ^ (-(A : ℝ)) = a⁻¹ := by rw [Real.rpow_neg hThetaPos.le, Real.rpow_natCast]
  have hInvNonneg : 0 ≤ (a ^ 2 * Θ ^ 10)⁻¹ := by positivity
  have hLowDigitLe : ∀ j ≤ 6, PrimePowerApproximation.lowDigitSum sc j ≤ (a ^ 2 * Θ ^ 10)⁻¹ := by
    intro j hj
    have h1 := WindowAuxLemmas.rpow_neg_third_pow_le_729 hOneLeT hj
    have h2 : Θ ^ (2 * A + 10) ≤ sc.T ^ (1 / 729 : ℝ) := by
      have h := hThetaPowLeRoot (2 * A + 10) 729 (by norm_num) (by omega)
      norm_num at h ⊢
      exact h
    unfold PrimePowerApproximation.lowDigitSum
    refine h1.trans ?_
    rw [Real.rpow_neg hTPos.le, ← hThetaPowEq]
    exact inv_anti₀ (by positivity) h2
  have h5 := hLowDigitLe 5 (by norm_num)
  have hLowDigitSixLe := hLowDigitLe 6 le_rfl
  have hLowFiveNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 5 := Real.rpow_nonneg hTPos.le _
  have hLowDigitNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 6 := Real.rpow_nonneg hTPos.le _
  have hScaledInvLeOne2 : 62 * (a ^ 2 * Θ ^ 10)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    have h1 : (100 : ℝ) ^ 10 ≤ Θ ^ 10 := pow_le_pow_left₀ (by norm_num) hΘ 10
    have h2 : Θ ^ 10 ≤ a ^ 2 * Θ ^ 10 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ ha)
    norm_num at h1
    linarith
  rw [hA]
  refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω hSumBound M2) ?_ fun P hP hQ E hE => ?_
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hA']
    have := WindowAuxLemmas.shifted_error_sum_le_inv hΘ ha hrAux3 hLowDigitNonneg hLowDigitSixLe
    push_cast
    linarith
  · obtain ⟨h7, hrLtP, hFourVarpiLtP, hPLeY⟩ := hPrimeProps P hP
    have hLogRatioLe := WindowAuxLemmas.hasBoundedShift_gridWeightSum w.uniform_zilber_pink_of_reduction g f hfSpec hf P (by linarith) hFourVarpiLtP
    have hSumNonneg : 0 ≤ (a ^ 2 * Θ ^ 10)⁻¹ + (20 * PrimePowerApproximation.lowDigitSum sc 6 + 4 * (10 * PrimePowerApproximation.lowDigitSum sc 5) + PrimePowerApproximation.lowDigitSum sc 6) := by
      linarith
    have hErrorSumLe2 : (a ^ 2 * Θ ^ 10)⁻¹ + (20 * PrimePowerApproximation.lowDigitSum sc 6 + 4 * (10 * PrimePowerApproximation.lowDigitSum sc 5) + PrimePowerApproximation.lowDigitSum sc 6) ≤
        62 * (a ^ 2 * Θ ^ 10)⁻¹ := by linarith
    have hd := WindowAuxLemmas.cone_eval_approx_family_assembly (w := w) hr1 sc.one_le_n hVarpiPos g f P h7 hrLtP hLogRatioLe hSumNonneg (by linarith)
      (fun k hk => by
        intro E₁ E₂ h
        refine (hQ.1 k (Finset.mem_range.2 (by omega)) E₁ E₂ h).trans ?_
        rw [hA']
        linarith)
      (fun E hE => (hQ.2 E hE).trans (by linarith)) hE
    refine hd.trans ?_
    have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
    have hL : ((r : ℝ) + 1) * sc.n * Real.log (P : ℕ) ≤ ((r : ℝ) + 1) * Θ := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 hPLeY) (Nat.cast_nonneg _)) hNormY
    exact WindowAuxLemmas.small_delta_error_le_inv hΘ ha (Nat.cast_nonneg r) hrAux3 hL hSumNonneg hErrorSumLe2

end ZetaTheory.Full2.SaturationEstimates
