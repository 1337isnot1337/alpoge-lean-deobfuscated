/- Reading edition
Under band approximant existence and harmonic balance hypotheses, bounds the sum of
endomorphism orders of a support filtration over residues modulo a prime by an explicit
asymptotic expression in the scale parameters.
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
public import P.Zeta.L.LevelScaleLemmas
public import P.Zeta.S.StandardParameterBounds
public import P.Auxiliary.G.GenericFiberLimitsAndJetPairings

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.FiberNormUpperBound

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta

set_option maxHeartbeats 800000 in
theorem exists_threshold_band_approximation_bound (hS : BandApproximantExists) :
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
      ∀ (ℓ : Nat.Primes) (q : ℕ), ∑ v : ZMod ℓ, filtrationDefect ℓ D.supportFiltration v q ≤
        Θ ^ c * Fintype.card σ * (k * hi * σ' * √(10 * Real.log denominator3 / denominator3) + hi ^ 2 + Fintype.card σ * k ^ 2 * (σ' : ℝ) ^ ((3 : ℝ) / 2) +
          k ^ 2 * (σ' : ℝ) ^ 2 / sc.T) := by
  obtain ⟨cC, hC⟩ := oppositeCell_stable_under_modulus_change hS 1
  obtain ⟨cP, hP⟩ := gram_lower_bound_variant hS 1
  obtain ⟨cI, hI⟩ := gram_lower_bound_assembled hS 1
  obtain ⟨cF, hF⟩ := genericFiber_normFromZero_sq_le hS
  refine ⟨cC + cP + cI + cF + (cF + 2) + 300 * (100 * (cP + cI + 1)) + 10, fun c hc w sc g hR hG Pl Rest σ _ _ _ _ _ e st
    m l L q₀ N Q _ _ H hSetEq8 lo hi hsupp hHiLe6 hlh denominator3 hLiftValid hEval13 Θ hm hQ hNLogYLe hH hOneLeBetaT6 J k ν hν hThreeLeK2 hKBound15 hNuAbsLe2 hNontrivial2 σ' hσ1 hSigmaLeLo hInterp3
    hΛ Z hDataZ D hGEq15 hREq3 hDz ℓ q => ?_⟩
  classical
  obtain ⟨hHundredLeT, hOneLeBetaT, hYNonneg, hThetaSq, hn, hScaleAux⟩ := LevelScaleLemmas.scale_bounds_of_harmonic_balance2 (by omega) hR hσ1 hOneLeBetaT6 hNLogYLe hΛ
  have hBetaTPowLeG : ∀ c' : ℕ, c' ≤ c → (g.β * sc.T) ^ c' ≤ sc.G := fun c' hc' =>
    le_trans (pow_le_pow_right₀ hOneLeBetaT hc') hG
  have hSize2 : ∀ c' : ℕ, c' ≤ c → LevelInductionData c' sc g e st m l L q₀ N Q H := fun c' hc' =>
    LevelScaleLemmas.scale_hypotheses_antitone hc' hHundredLeT hOneLeBetaT hYNonneg hSetEq8
  have hHarmonicBalance : ∀ c' : ℕ, c' ≤ c → ScaleConditions2 c' sc g := fun c' hc' => ScaleConditions2.mono hc' hR
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hHundredLeT
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hM1 : (1 : ℝ) ≤ (Fintype.card σ : ℝ) := by exact_mod_cast Fintype.card_pos
  have hOneLeSigma : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have hOneLeK : (1 : ℝ) ≤ k := by exact_mod_cast (le_trans (by norm_num) hThreeLeK2)
  have hSigmaLeRpow : (σ' : ℝ) ≤ (σ' : ℝ) ^ ((3 : ℝ) / 2) := by
    calc (σ' : ℝ) = (σ' : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (σ' : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hOneLeSigma (by norm_num)
  have hLoPos : (0 : ℝ) < lo := lt_of_lt_of_le zero_lt_one (le_trans hOneLeSigma hSigmaLeLo)
  have hHiNonneg : 0 ≤ hi := le_trans hLoPos.le hlh
  have hThetaNonneg : (0 : ℝ) ≤ Θ := by linarith
  have hOneLeH : (1 : ℝ) ≤ H := hSetEq8.one_le_height_of_totalRadius_pos
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((100 * (cP + cI + 1) : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ, Φ = Θ ^ (cF + 2) := ⟨_, rfl⟩
  have hThetaSqLePhi2 : Θ ^ 2 ≤ Φ := by rw [hΦ]; exact pow_le_pow_right₀ (by linarith) (by omega)
  have hThetaPowLePhi : Θ ^ cF ≤ Φ := by rw [hΦ]; exact pow_le_pow_right₀ (by linarith) (by omega)
  have hPhiFactorNonneg : (0 : ℝ) ≤ Θ ^ cF := pow_nonneg hThetaNonneg _
  have hKP : 16 * (cP : ℝ) + 3 ≤ K := by rw [hK]; push_cast; linarith [(Nat.cast_nonneg cI : (0 : ℝ) ≤ cI)]
  have hKI : 16 * (cI : ℝ) + 3 ≤ K := by rw [hK]; push_cast; linarith [(Nat.cast_nonneg cP : (0 : ℝ) ≤ cP)]
  have hHundredLeK : (100 : ℝ) ≤ K := by rw [hK]; push_cast; linarith [(Nat.cast_nonneg cP : (0 : ℝ) ≤ cP),
    (Nat.cast_nonneg cI : (0 : ℝ) ≤ cI)]
  have hStd : StandardParameterBounds.Std k σ' lo hi (Fintype.card σ) Θ sc.T (√(10 * Real.log denominator3 / denominator3))
      ((σ' : ℝ) ^ ((3 : ℝ) / 2)) Φ K :=
    ⟨hOneLeK, hOneLeSigma, hSigmaLeRpow, hM1, hThetaSq, hHundredLeT, hThetaSqLePhi2, hLoPos, hlh, hInterp3, Real.sqrt_nonneg _, hHundredLeK⟩
  obtain ⟨err, hScaleDef⟩ : ∃ err : ℝ, err = K * Φ * Fintype.card σ *
      StandardParameterBounds.errorSum k σ' hi (Fintype.card σ) sc.T (√(10 * Real.log denominator3 / denominator3)) ((σ' : ℝ) ^ ((3 : ℝ) / 2)) := ⟨_, rfl⟩
  have hStdConsequence := StandardParameterBounds.monoElt_nonneg hStd
  have hErrNonneg : 0 ≤ err := by
    rw [hScaleDef]; exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) hStdConsequence
  obtain ⟨hS0, hSn⟩ := sum_crossEnergy_bounds sc.n st hLoPos hsupp hHiLe6 hSetEq8.le_one
  have hSizeLeCardTheta : totalSelfEnergy sc.n st ≤ Fintype.card σ * Θ :=
    le_trans hSn (mul_le_mul_of_nonneg_left hn (by linarith))
  have hNegCardLe : -(Fintype.card σ * Θ * hi) ≤ levelMassDrop e sc.n st := by
    have h1 := neg_bound_le_profileMomentDiff e sc.n st hLoPos hHiNonneg hsupp hSetEq8.le_one
    have h2 : (Fintype.card σ : ℝ) * sc.n * hi ≤ Fintype.card σ * Θ * hi :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by linarith)) hHiNonneg
    linarith
  obtain ⟨mu2, hMuAux, hMuBound⟩ := totalWeight_decomp_nonneg e sc.n st
  have he₀ : (0 : ℝ) ≤ 2 + (σ' : ℝ) / sc.T ^ 2 := by positivity
  have hTwoLeTwoAdd : (2 : ℝ) ≤ 2 + (σ' : ℝ) / sc.T ^ 2 := le_add_of_nonneg_right (by positivity)
  have hOppositeNormSqLe : ∀ u : ℤ, (|u| : ℝ) ≤ H →
      norm2 ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y Z) ^ 2 ≤ totalSelfEnergy sc.n st + sc.T⁻¹ := by
    intro u hu
    have h := (hC cC le_rfl w sc g (hHarmonicBalance cC (by omega)) (hBetaTPowLeG cC (by omega)) e st m l L q₀ N Q H
      (hSize2 cC (by omega)) J u hu).2.1 Z hDataZ
    rw [pow_one] at h
    linarith [(abs_le.1 h).2]
  obtain ⟨B₀, hB₀⟩ := exists_signedDigitExpansion hDataZ
  have htop : B₀.top w.A.toEquivariantModel = partitionValue w.A.toEquivariantModel Z := hB₀.top
  have hLogNLe : ∀ α, Real.log (N α) ≤ Real.log (Q α) := by
    intro α
    have h1 := hSetEq8.alphaProductBound α
    have h2 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ hOneLeT
    have hNPos : (0 : ℝ) < N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N α))
    exact Real.log_le_log hNPos (le_trans (le_mul_of_one_le_right hNPos.le h2) h1)
  have hlc : Real.log (Fintype.card (WeightedStepFiberCompatibility.Box N)) ≤ Fintype.card σ * Θ :=
    LevelScaleLemmas.log_card_box_le N fun α => (hLogNLe α).trans (hQ α)
  have hLogCardLe2 : Real.log (Fintype.card (WeightedStepFiberCompatibility.Box N)) ≤ sc.T ^ 2 := by
    have h1 := LevelScaleLemmas.log_card_box_le (Θ := sc.T / 100) N fun α => (hLogNLe α).trans (hSetEq8.hLogQLe6 α)
    have h2 : (Fintype.card σ : ℝ) ≤ sc.T :=
      le_trans hSetEq8.card_le (by
        calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
          _ = sc.T := Real.rpow_one _)
    have h3 := mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ sc.T / 100)
    linarith [sq_nonneg sc.T]
  have hTopNormSq : norm2 (B₀.top w.A.toEquivariantModel) ^ 2 ≤ Real.log (Fintype.card (WeightedStepFiberCompatibility.Box N)) := by
    have h := partitionElement_norm_sq_le_log_card w B₀ Z hB₀ hDataZ id
    rw [htop]; exact h
  have hNegNormSq2 : norm2 (B₀.neg2 w.A.toEquivariantModel) ^ 2 ≤ Fintype.card σ * Θ := by
    rw [normFromZero_neg_eq_top]; exact hTopNormSq.trans hlc
  have hPartNormSq : norm2 (partitionValue w.A.toEquivariantModel (restrictLower e Z)) ^ 2 ≤ Fintype.card σ * Θ :=
    (partitionElement_norm_sq_le_log_card w B₀ Z hB₀ hDataZ (fun b x => b (lowerIndex e x))).trans hlc
  have hPartNormSqAll : ∀ v : ℤ, norm2 (partitionValue w.A.toEquivariantModel (shearedUpper e v Z)) ^ 2 ≤ Fintype.card σ * Θ := fun v =>
    (partitionElement_norm_sq_le_log_card w B₀ Z hB₀ hDataZ (fun b π => e.shearMatrix v b (e.up π))).trans hlc
  obtain ⟨R₁, hR₁⟩ := eventually_dist_normalizeTrunc_le_two w (hi.toNNReal • partitionValue w.A.toEquivariantModel (restrictLower e Z))
  obtain ⟨R₂, hR₂⟩ := eventually_dist_normalizeTrunc_le_two w (lo.toNNReal • partitionValue w.A.toEquivariantModel (shearedUpper e ((0 : ℕ) : ℤ) Z))
  obtain ⟨R₃, hRThree⟩ := eventually_dist_normalizeTrunc_le_two w (lo.toNNReal • partitionValue w.A.toEquivariantModel (shearedUpper e ((1 : ℕ) : ℤ) Z))
  obtain ⟨R, hRSum⟩ : ∃ R : ℕ, R = R₁ + R₂ + R₃ := ⟨_, rfl⟩
  have hHiDist : dist (LocalModels.normalizeTrunc R (hi.toNNReal • partitionValue w.A.toEquivariantModel (restrictLower e Z)))
      (hi.toNNReal • partitionValue w.A.toEquivariantModel (restrictLower e Z)) ≤ 2 := by
    rw [dist_comm]; exact hR₁ R (by omega)
  have hxd : ∀ v : Fin 2, dist (LocalModels.normalizeTrunc R (lo.toNNReal • partitionValue w.A.toEquivariantModel (shearedUpper e ((v : ℕ) : ℤ) Z)))
      (lo.toNNReal • partitionValue w.A.toEquivariantModel (shearedUpper e ((v : ℕ) : ℤ) Z)) ≤ 2 := by
    intro v
    rw [dist_comm]
    fin_cases v
    · exact hR₂ R (by omega)
    · exact hRThree R (by omega)
  have hChartDetNeZero : (LocalModels.chartMatrix (OnePoint.infty : OnePoint ℚ)).det ≠ 0 := by
    simp [LocalModels.chartMatrix, Matrix.det_fin_two]
  have hChartNe2 : ∀ u, D.g u 0 0 * LocalModels.chartMatrix (OnePoint.infty : OnePoint ℚ) 0 1 ≠
      D.g u 0 1 * LocalModels.chartMatrix (OnePoint.infty : OnePoint ℚ) 0 0 := by
    intro u; rw [hGEq15 u]; simp [LocalModels.chartMatrix, shear6]
  obtain ⟨extData, hgi, hzi, hRAux, hLastChart, hPlaceBound, hInfiniteBound⟩ := extend2 D (LocalModels.chartMatrix OnePoint.infty) hChartDetNeZero hChartNe2
    (LocalModels.normalizeTrunc R (hi.toNNReal • partitionValue w.A.toEquivariantModel (restrictLower e Z))) R (LocalModels.boundedBy_rounded_truncation R _)
  have hExtendForEach : ∀ v : Fin 2, ∃ D' : LocalModels.Data2 w.A.M (k + 1), (∀ u : Fin k, D'.g u.castSucc = D.g u) ∧
      (∀ u : Fin k, D'.z u.castSucc = D.z u) ∧ (∀ u : Fin k, D'.R u.castSucc = D.R u) ∧
      D'.g (Fin.last k) = shear6 ((v : ℕ) : ℤ) ∧
      D'.z (Fin.last k) = LocalModels.normalizeTrunc R (lo.toNNReal • partitionValue w.A.toEquivariantModel (shearedUpper e ((v : ℕ) : ℤ) Z)) ∧
      D'.R (Fin.last k) = R := by
    intro v
    refine extend2 D (shear6 ((v : ℕ) : ℤ)) (by simp [shear6, Matrix.det_fin_two]) ?_ _ R (LocalModels.boundedBy_rounded_truncation R _)
    intro u
    rw [hGEq15 u]
    have h0 := (hNontrivial2 u).1
    have h1 := (hNontrivial2 u).2
    fin_cases v <;> simp [shear6] <;> first | exact_mod_cast h0 | exact_mod_cast h1 |
      (intro h; exact h0 (by exact_mod_cast h.symm)) | (intro h; exact h1 (by exact_mod_cast h.symm))
  choose dataFamily hFamilyGCastSucc hFamilyZCastSucc hFamilyRCastSucc hgl hLastZEqX hScaledLogLeR using hExtendForEach
  have hZeroOneNeZero : ((0 : ℚ), (1 : ℚ)) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
  have hz : ∀ u, (k : ℝ) ^ 2 * norm2 (D.z u) ^ 2 ≤ (k : ℝ) ^ 2 * ((σ' : ℝ) ^ 2 * totalSelfEnergy sc.n st) + err := by
    intro u
    have hNuNormSqLe := hOppositeNormSqLe (ν u) (hNuAbsLe2 u)
    have hnz : norm2 (D.z u) ≤ (σ' : ℝ) * norm2 ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y Z) +
        (2 + (σ' : ℝ) / sc.T ^ 2) := by
      have h1 := LevelScaleLemmas.norm_le_norm_add_dist2 w (D.z u) (σ' • (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y Z)
      rw [normOf_smul] at h1
      linarith [hDz u]
    rw [hScaleDef]
    exact StandardParameterBounds.sq_norm_bound_le_scaled hStd hS0 hSizeLeCardTheta (normOf_nonneg _) hNuNormSqLe (normOf_nonneg _) hnz
  have hFAtCF := hF cF le_rfl w sc g (hHarmonicBalance cF (by omega)) (hBetaTPowLeG cF (by omega)) e st m l L q₀ N Q H (hSize2 cF (by omega))
    lo hi hsupp hHiLe6 hlh Θ hm hQ hNLogYLe hOneLeBetaT6 J ν hν hThreeLeK2 hKBound15 hNuAbsLe2 (fun u => (hNontrivial2 u).1) σ' hσ1 hSigmaLeLo hInterp3
    (hScaleAux cF (by omega)) Z hDataZ D hGEq15 hREq3 hDz (0, 1) hZeroOneNeZero
  have hh : norm2 (D.supportFiltration.eval2 (0, 1)) ^ 2 ≤ (k : ℝ) ^ 2 * ((σ' : ℝ) ^ 2 * totalSelfEnergy sc.n st) -
      2 * k * ((σ' : ℝ) * levelMassDrop e sc.n st) + err := by
    rw [hScaleDef]; exact StandardParameterBounds.quadratic_upper_bound hStd hPhiFactorNonneg hThetaPowLePhi hFAtCF
  have hδ : 2 * norm2 (D.supportFiltration.eval2 (0, 1)) ≤ err := by
    rw [hScaleDef]; exact StandardParameterBounds.two_mul_le_scaled hStd hS0 hSizeLeCardTheta hNegCardLe hPhiFactorNonneg hThetaPowLePhi (normOf_nonneg _) hFAtCF
  have hinf : (k : ℝ) ^ 2 * ((σ' : ℝ) ^ 2 * totalSelfEnergy sc.n st) + 2 * k * hi * ((σ' : ℝ) * lowerTotalWeight e sc.n st) - err ≤
      norm2 (extData.supportFiltration.eval2 (0, 1)) ^ 2 := by
    have hInd3 := hI cI le_rfl w sc g (hHarmonicBalance cI (by omega)) (hBetaTPowLeG cI (by omega)) e st m l L q₀ N Q H
      (hSize2 cI (by omega)) lo hi hsupp hHiLe6 hlh denominator3 hLiftValid hEval13 Θ hm hQ J ν hν hThreeLeK2 hKBound15 hNuAbsLe2 σ' hσ1 hSigmaLeLo hInterp3
      (hScaleAux cI (by omega)) Z hDataZ (2 + (σ' : ℝ) / sc.T ^ 2) he₀ 0 (by simp; linarith) (fun u h => (hNontrivial2 u).1 h.symm)
      extData (fun u => (hgi u).trans (hGEq15 u)) (fun u => by rw [hzi u]; exact hDz u) hLastChart
      (by rw [hPlaceBound]; exact hHiDist.trans hTwoLeTwoAdd)
    rw [pow_one, Int.cast_zero] at hInd3
    have hPairing8 := LevelScaleLemmas.gram_quadratic_le_norm_sq w (extData.supportFiltration.eval2 (0, 1))
      ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) 0 N).Y Z) (a := k * σ') (by positivity)
    have hDerivEst := StandardParameterBounds.quadratic_lower_bound hStd cI (Nat.cast_nonneg _) hKI (hOppositeNormSqLe 0 (by simp; linarith)) hPairing8 hInd3
    rw [hScaleDef]; linarith
  have hDistinctCases : ∀ v s : ℤ, (v = 0 ∨ v = 1) → (s = 0 ∨ s = 1) → s ≠ v → ∀ datum3 : LocalModels.Data2 w.A.M (k + 1),
      (∀ u : Fin k, datum3.g u.castSucc = D.g u) → (∀ u : Fin k, datum3.z u.castSucc = D.z u) →
      datum3.g (Fin.last k) = shear6 v →
      dist (datum3.z (Fin.last k)) (lo.toNNReal • partitionValue w.A.toEquivariantModel (shearedUpper e v Z)) ≤ 2 →
      (k : ℝ) ^ 2 * ((σ' : ℝ) ^ 2 * totalSelfEnergy sc.n st) - 2 * k * ((σ' : ℝ) * levelMassDrop e sc.n st) +
        2 * k * lo * ((σ' : ℝ) * upperTotalWeight e sc.n st) - err ≤ norm2 (datum3.supportFiltration.eval2 (0, 1)) ^ 2 := by
    intro v s hOr2 hsZeroOrOne hsNeV datum3 hSign hInput hgLast hSmall
    have hsNeNu : ∀ u, s ≠ ν u := fun u h => by
      rcases hsZeroOrOne with h0 | h0
      · exact (hNontrivial2 u).1 (h.symm.trans h0)
      · exact (hNontrivial2 u).2 (h.symm.trans h0)
    have hNuNeV : ∀ u, ν u ≠ v := fun u h => by
      rcases hOr2 with h0 | h0
      · exact (hNontrivial2 u).1 (h.trans h0)
      · exact (hNontrivial2 u).2 (h.trans h0)
    have hAbsSLeH : (|s| : ℝ) ≤ H := by
      rcases hsZeroOrOne with h0 | h0 <;> subst h0 <;> simp <;> linarith
    have hPAtCP := hP cP le_rfl w sc g (hHarmonicBalance cP (by omega)) (hBetaTPowLeG cP (by omega)) e st m l L q₀ N Q H
      (hSize2 cP (by omega)) lo hi hsupp hHiLe6 hlh denominator3 hLiftValid hEval13 Θ hm hQ J ν hν hThreeLeK2 hKBound15 hNuAbsLe2 σ' hσ1 hSigmaLeLo hInterp3
      (hScaleAux cP (by omega)) Z hDataZ (2 + (σ' : ℝ) / sc.T ^ 2) he₀ s hAbsSLeH hsNeNu v hOr2 hNuNeV hsNeV datum3
      (fun u => (hSign u).trans (hGEq15 u)) (fun u => by rw [hInput u]; exact hDz u) hgLast (hSmall.trans hTwoLeTwoAdd)
    rw [pow_one] at hPAtCP
    have hPairing8 := LevelScaleLemmas.gram_quadratic_le_norm_sq w (datum3.supportFiltration.eval2 ((s : ℚ), 1))
      ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s N).Y Z) (a := k * σ') (by positivity)
    have hDerivEst := StandardParameterBounds.quadratic_lower_bound hStd cP (Nat.cast_nonneg _) hKP (hOppositeNormSqLe s hAbsSLeH) hPairing8
      (auxiliary_structure_of_components := -levelMassDrop e sc.n st + lo * upperTotalWeight e sc.n st) (by linarith)
    have hps : ((s : ℚ), (1 : ℚ)) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
    have hfeq : norm2 (datum3.supportFiltration.eval2 ((s : ℚ), 1)) = norm2 (datum3.supportFiltration.eval2 (0, 1)) := by
      rw [datum3.supportFiltration.norm_genericFiber_eq_sqrt_pairing hps, datum3.supportFiltration.norm_genericFiber_eq_sqrt_pairing hZeroOneNeZero]
    rw [← hfeq, hScaleDef]; linarith
  have hQuadraticBound : ∀ v : Fin 2, (k : ℝ) ^ 2 * ((σ' : ℝ) ^ 2 * totalSelfEnergy sc.n st) - 2 * k * ((σ' : ℝ) * levelMassDrop e sc.n st) +
      2 * k * lo * ((σ' : ℝ) * upperTotalWeight e sc.n st) - err ≤ norm2 ((dataFamily v).supportFiltration.eval2 (0, 1)) ^ 2 := by
    intro v
    fin_cases v
    · exact hDistinctCases _ 1 (Or.inl rfl) (Or.inr rfl) (by decide) (dataFamily 0) (hFamilyGCastSucc 0) (hFamilyZCastSucc 0) (hgl 0)
        (by rw [hLastZEqX 0]; exact hxd 0)
    · exact hDistinctCases _ 0 (Or.inr rfl) (Or.inl rfl) (by decide) (dataFamily 1) (hFamilyGCastSucc 1) (hFamilyZCastSucc 1) (hgl 1)
        (by rw [hLastZEqX 1]; exact hxd 1)
  have hPointwiseLower : ∀ u : Fin k, -((σ' : ℝ) * ((∑ α, totalWeight5 sc.n (st α)) + sc.T⁻¹)) -
      (2 + (σ' : ℝ) / sc.T ^ 2) * norm2 (B₀.neg2 w.A.toEquivariantModel) ≤ pairing2 (D.z u) (B₀.neg2 w.A.toEquivariantModel) := by
    intro u
    have hc3 := (hC cC le_rfl w sc g (hHarmonicBalance cC (by omega)) (hBetaTPowLeG cC (by omega)) e st m l L q₀ N Q H
      (hSize2 cC (by omega)) J (ν u) (hNuAbsLe2 u)).2.2.1 Z hDataZ B₀ hB₀ (hTopNormSq.trans hLogCardLe2)
    rw [pow_one] at hc3
    have h1 := abs_inner_sub_le_norm_mul_dist (B₀.neg2 w.A.toEquivariantModel) (D.z u)
      (σ' • (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y Z)
    have h2 := (abs_le.1 h1).1
    have e1 : pairing2 (B₀.neg2 w.A.toEquivariantModel) (D.z u) = pairing2 (D.z u) (B₀.neg2 w.A.toEquivariantModel) := inner_comm _ _
    have e2 : pairing2 (B₀.neg2 w.A.toEquivariantModel) (σ' • (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y Z) =
        (σ' : ℝ) * pairing2 ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y Z) (B₀.neg2 w.A.toEquivariantModel) := by
      rw [inner_smul_right2, inner_comm]
    have h3 := mul_le_mul_of_nonneg_left (hDz u) (normOf_nonneg (B₀.neg2 w.A.toEquivariantModel))
    have h4 := mul_le_mul_of_nonneg_left hc3 (by positivity : (0 : ℝ) ≤ σ')
    linarith
  have hsum : (k : ℝ) * (-((σ' : ℝ) * ((∑ α, totalWeight5 sc.n (st α)) + sc.T⁻¹)) -
      (2 + (σ' : ℝ) / sc.T ^ 2) * norm2 (B₀.neg2 w.A.toEquivariantModel)) ≤ ∑ u, pairing2 (D.z u) (B₀.neg2 w.A.toEquivariantModel) := by
    calc (k : ℝ) * (-((σ' : ℝ) * ((∑ α, totalWeight5 sc.n (st α)) + sc.T⁻¹)) -
          (2 + (σ' : ℝ) / sc.T ^ 2) * norm2 (B₀.neg2 w.A.toEquivariantModel)) =
        ∑ _u : Fin k, (-((σ' : ℝ) * ((∑ α, totalWeight5 sc.n (st α)) + sc.T⁻¹)) -
          (2 + (σ' : ℝ) / sc.T ^ 2) * norm2 (B₀.neg2 w.A.toEquivariantModel)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ u, pairing2 (D.z u) (B₀.neg2 w.A.toEquivariantModel) := Finset.sum_le_sum fun u _ => hPointwiseLower u
  have hb := StandardParameterBounds.mass_lower_bound hStd hMuBound (by linarith) (normOf_nonneg _) hNegNormSq2 hsum
  have hny : norm2 (LocalModels.normalizeTrunc R (hi.toNNReal • partitionValue w.A.toEquivariantModel (restrictLower e Z))) ≤
      hi * norm2 (partitionValue w.A.toEquivariantModel (restrictLower e Z)) + 2 := by
    have h1 := LevelScaleLemmas.norm_le_norm_add_dist2 w (LocalModels.normalizeTrunc R (hi.toNNReal • partitionValue w.A.toEquivariantModel (restrictLower e Z)))
      (hi.toNNReal • partitionValue w.A.toEquivariantModel (restrictLower e Z))
    rw [normOf_smul, Real.coe_toNNReal _ hHiNonneg] at h1
    linarith
  have hStdNormBound := StandardParameterBounds.sq_norm_le_scaled hStd (normOf_nonneg _) hny (normOf_nonneg _) hPartNormSq
  have hxn : ∀ v : Fin 2, norm2 (LocalModels.normalizeTrunc R (lo.toNNReal • partitionValue w.A.toEquivariantModel (shearedUpper e ((v : ℕ) : ℤ) Z))) ^ 2 ≤
      err := by
    intro v
    have h1 := LevelScaleLemmas.norm_le_norm_add_dist2 w (LocalModels.normalizeTrunc R (lo.toNNReal • partitionValue w.A.toEquivariantModel (shearedUpper e ((v : ℕ) : ℤ) Z)))
      (lo.toNNReal • partitionValue w.A.toEquivariantModel (shearedUpper e ((v : ℕ) : ℤ) Z))
    rw [normOf_smul, Real.coe_toNNReal _ hLoPos.le] at h1
    have h2 := mul_le_mul_of_nonneg_right hlh (normOf_nonneg (partitionValue w.A.toEquivariantModel (shearedUpper e ((v : ℕ) : ℤ) Z)))
    rw [hScaleDef]
    exact StandardParameterBounds.sq_norm_le_scaled hStd (normOf_nonneg _) (by linarith [hxd v]) (normOf_nonneg _) (hPartNormSqAll _)
  have hPartitionPair : ∀ v : Fin 2, w.A.restrictValue ℓ (partitionValue w.A.toEquivariantModel (restrictLower e Z)) ⊞₂
      w.A.restrictValue ℓ (partitionValue w.A.toEquivariantModel (shearedUpper e ((v : ℕ) : ℤ) Z)) = w.A.restrictValue ℓ (B₀.top w.A.toEquivariantModel) := by
    intro v; rw [htop]; exact reduce_partition_split e ℓ ((v : ℕ) : ℤ) Z hDataZ
  have hHiDivLoLe : ((hi.toNNReal / lo.toNNReal : ℝ≥0) : ℝ) ≤ 19 / 10 := by
    rw [NNReal.coe_div, Real.coe_toNNReal _ hHiNonneg, Real.coe_toNNReal _ hLoPos.le, div_le_iff₀ hLoPos]; linarith
  have hHiCoe : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ hHiNonneg
  have hLoCast : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ hLoPos.le
  have key := endomorphismOrders_sum_le_err ℓ (by omega) D extData dataFamily hgi hzi hRAux hFamilyGCastSucc hFamilyZCastSucc hFamilyRCastSucc (Real.toNNReal_pos.mpr hLoPos)
    (Real.toNNReal_le_toNNReal hlh) (by simpa using hHiDivLoLe) (fun v : Fin 2 => partitionValue w.A.toEquivariantModel (shearedUpper e ((v : ℕ) : ℤ) Z))
    (reduceFiltration_top_box_neg w ℓ B₀) hPartitionPair (le_max_right q (2 * R))
    (fun v : Fin 2 => LocalModels.normalizeTrunc R (lo.toNNReal • partitionValue w.A.toEquivariantModel (shearedUpper e ((v : ℕ) : ℤ) Z)))
    (LocalModels.boundedBy_rounded_truncation R _) (fun v => LocalModels.boundedBy_rounded_truncation R _) hLastChart hPlaceBound hInfiniteBound hgl hLastZEqX hScaledLogLeR hHiDist hxd hErrNonneg hz hh
    (by rw [hHiCoe]; exact hinf) (by intro v; rw [hLoCast]; exact hQuadraticBound v) (by rw [hHiCoe, hScaleDef]; linarith)
    (by rw [hScaleDef]; exact hStdNormBound) hxn (by linarith)
  have hcc : cF + 2 + 300 * (100 * (cP + cI + 1)) ≤ c := by linarith
  have habs := LevelScaleLemmas.nat_cast_mul_pow_le_pow_of_add_le (K := 300 * (100 * (cP + cI + 1))) (a := cF + 2) (c := c) hcc hThetaSq
  push_cast at habs hK
  have hErrorEq : StandardParameterBounds.errorSum k σ' hi (Fintype.card σ) sc.T (√(10 * Real.log denominator3 / denominator3)) ((σ' : ℝ) ^ ((3 : ℝ) / 2)) =
      k * hi * σ' * √(10 * Real.log denominator3 / denominator3) + hi ^ 2 + Fintype.card σ * k ^ 2 * (σ' : ℝ) ^ ((3 : ℝ) / 2) +
        k ^ 2 * (σ' : ℝ) ^ 2 / sc.T := rfl
  have hMb : 0 ≤ (Fintype.card σ : ℝ) * StandardParameterBounds.errorSum k σ' hi (Fintype.card σ) sc.T (√(10 * Real.log denominator3 / denominator3))
      ((σ' : ℝ) ^ ((3 : ℝ) / 2)) := mul_nonneg (by linarith) hStdConsequence
  have hfin : 300 * err ≤ Θ ^ c * Fintype.card σ * StandardParameterBounds.errorSum k σ' hi (Fintype.card σ) sc.T
      (√(10 * Real.log denominator3 / denominator3)) ((σ' : ℝ) ^ ((3 : ℝ) / 2)) := by
    rw [hScaleDef, hK, hΦ]
    have := mul_le_mul_of_nonneg_right habs hMb
    linarith
  rw [← hErrorEq]
  calc ∑ v : ZMod ℓ, filtrationDefect ℓ D.supportFiltration v q ≤ ∑ v : ZMod ℓ, filtrationDefect ℓ D.supportFiltration v (max q (2 * R)) :=
        Finset.sum_le_sum fun v _ => monotone_integratedDefect ℓ D.supportFiltration v (le_max_left _ _)
    _ ≤ 300 * err := key
    _ ≤ _ := hfin

end ZetaTheory.IsAdmissibleZeta.FiberNormUpperBound
