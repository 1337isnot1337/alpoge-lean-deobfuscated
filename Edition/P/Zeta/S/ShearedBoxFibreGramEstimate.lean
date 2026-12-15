/- Reading edition
Bounds the Gram pairing of a generic fibre with a sheared family evaluated on added box
coordinates, including a logarithmic square root error.
-/

module

public import P.Zeta.O.OppositeCellStability
public import P.Zeta.E.EndomorphismOrderSumBounds
public import P.Zeta.R.ReweightedShearedBoxFamily
public import P.Zeta.T.ThreeBranchReductionGram
public import P.Zeta.I.InnerProductBoundArithmetic
public import P.Zeta.E.ExceptionalPrimeWeightBudget
public import P.Zeta.T.TranslationChartGenericFibreBounds
public import P.Zeta.F.FiniteBasicGradedDataApproximation
public import P.Zeta.P.PairedBoxPartitionBounds
public import P.Analytic.M.MeasureTheoryPublicExports
public import P.Zeta.O.OppositeCellNormAndGramBounds
public import P.Zeta.P.ProfileEnergyBounds
public import P.Zeta.C.CombinedScaleAndTailBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.GradedFamilies2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta

open Classical ZeroEstimates.EvaluationPoints in
set_option maxHeartbeats 800000 in
theorem sheared_box_fibre_gram_lower (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (denominator3 : ℝ), 2 ≤ denominator3 → scaleGap e N 1 denominator3 → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : SampleDomain → Box Q) (Z : SampleDomain → Box N), Uniform2 (pair2 B' Z) → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ v : ℤ, (v = 0 ∨ v = 1) → (∀ u, ν u ≠ v) → s ≠ v →
    ∀ D : LocalModels.Data2 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = shear6 (ν u)) → (∀ u, D.R u = R) →
      (∀ u : Fin k, D.z u.castSucc = LocalModels.normalizeTrunc R (σ' • (reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y (pair2 B' Z))) →
      D.g (Fin.last k) = shear6 v →
      D.z (Fin.last k) = LocalModels.normalizeTrunc R (lo.toNNReal • partitionValue w.A.toEquivariantModel (shearedUpper e v Z) ⊞₂
        lo.toNNReal • partitionValue w.A.toEquivariantModel (shearedUpper e v B')) →
      k * σ' * totalSelfEnergy sc.n st - levelMassDrop e sc.n st + lo * upperTotalWeight e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log denominator3 / denominator3) + k)) / 2 + k * σ' * (sc.T ^ c₁)⁻¹) ≤
        pairing2 (D.supportFiltration.eval2 ((s : ℚ), 1)) ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s).Y (fun o => liftAdd (B' o) (Z o))) := by
  obtain ⟨cM, hM⟩ := ThreeBranchReduction.three_branch_reduced_gram_lower hS (c₁ + 10)
  obtain ⟨cA, hA⟩ := WittInputsSetup.sheared_witt_inputs hS (c₁ + 10)
  obtain ⟨cB, hB⟩ := WittInputsSetup.opposite_witt_inputs hS (c₁ + 10)
  obtain ⟨cN, hN⟩ := PairedBoxPartitionBounds.shifted_pair_partition_norm_bounds hS (c₁ + 10)
  obtain ⟨cU, hU⟩ := PairedBoxPartitionBounds.shifted_pair_partition_path_approx
  refine ⟨cM + cA + cB + cN + cU + 10 * c₁ + 400, ?_⟩
  intro c hc w sc g hBalance hG Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hLevelSet lo hi hsupp hhi hlh denominator3 hParamBound hGapLe Θ hmLeTheta hΘ
    J k ν hNuInj hk hKBound15 hNuAbsLe2 σ' hσ1 hSigmaLeLo hKSigmaPrimeNonneg hΛ R hR1 hRLower5 hRLeGPow2 B' Z hNondegPair11 s hSLe5 hSNotNu v hWitness hNuNeV hSNe2 D hGEq15 hREq3 hDz hTransferAux2 hPartitionAux2
  have hT := sc.hundred_le_T
  have hScaleBound := sc.threshold_le_half
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hOneLeG : (1 : ℝ) ≤ sc.G := by linarith
  have hOneLeSigmaPrime : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have hThreeLeK : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hOneLeK : (1 : ℝ) ≤ k := by linarith
  have hOneAddTLeSq : 1 + sc.T ≤ sc.T ^ 2 := by nlinarith
  have hkLeT2 : (k : ℝ) ≤ sc.T := hKBound15.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have hTwoKPlusTwoLeT : 2 * (k : ℝ) + 2 ≤ sc.T := by
    have h1 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
    have h2 : sc.T ^ ((1 : ℝ) / 2) = √sc.T := (Real.sqrt_eq_rpow sc.T).symm
    have h3 : √sc.T * √sc.T = sc.T := Real.mul_self_sqrt (by linarith)
    have h4 : (10 : ℝ) ≤ √sc.T := by
      rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hT
    have h5 : (k : ℝ) ≤ √sc.T := by rw [← h2]; exact hKBound15.trans h1
    nlinarith
  have hUX : Uniform2 fun o => liftAdd (B' o) (Z o) := Uniform2.comp hNondegPair11 shiftAdd_isBalanced
  set J' := fun α => (J α).toRationalApproximantFamily.toStructuralData with hJ'
  set y := (shearedFamily e J' s).Y (fun o => liftAdd (B' o) (Z o)) with hyDef2
  set X : Fin k → w.A.M.F := fun u => (reweightedShearedFamily e J' (ν u) N).Y (pair2 B' Z) with hXDef5
  set X₀ : w.A.M.F := partitionValue w.A.toEquivariantModel (pair2 (shearedUpper e v Z) (shearedUpper e v B')) with hXZeroEq
  set o : ℝ := (sc.T ^ (c₁ + 10))⁻¹ with hyDef3
  set g₄ : ℝ := (sc.G ^ 4)⁻¹ with hScaleEq3
  have hoPos : 0 < o := inv_pos.2 (pow_pos (by linarith) _)
  have hoLeOne : o ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeT)
  have hoMulPowLeInv : o * sc.T ^ 10 ≤ (sc.T ^ c₁)⁻¹ := by
    have hTNeZero : sc.T ≠ 0 := by positivity
    rw [hyDef3, pow_add]
    field_simp
    rfl
  have hg0 : 0 ≤ g₄ := by positivity
  have hOneLeBeta : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ hOneLeT) hBalance.2.2.2.1
  have hTPowLeG : sc.T ^ c ≤ sc.G := le_trans (pow_le_pow_left₀ (by linarith) (by nlinarith) c) hG
  have hgFourLeO : g₄ ≤ o := by
    rw [hScaleEq3, hyDef3]
    refine inv_anti₀ (pow_pos (by linarith) _) ?_
    calc sc.T ^ (c₁ + 10) ≤ sc.T ^ c := pow_le_pow_right₀ hOneLeT (by omega)
      _ ≤ sc.G := hTPowLeG
      _ ≤ sc.G ^ 4 := le_self_pow₀ hOneLeG (by norm_num)
  have hSqrtNonneg : 0 ≤ √(10 * Real.log denominator3 / denominator3) := Real.sqrt_nonneg _
  have hw0 : 0 ≤ hi * √(10 * Real.log denominator3 / denominator3) := mul_nonneg (by linarith) hSqrtNonneg
  have hOneLeLo : (1 : ℝ) ≤ lo := hOneLeSigmaPrime.trans hSigmaLeLo
  have hLoNonneg : (0 : ℝ) ≤ lo := by linarith
  have hLoCoe : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ hLoNonneg
  have hFourLoLeKSigma : 4 * lo ≤ k * σ' := by linarith
  have hPathApproxX : ∀ u, w.PathApproximation (X u) (sc.G ^ 4) (sc.G ^ 20) o := fun u =>
    hB c (by omega) w sc g hBalance hG e st m l L q₀ N Q H hLevelSet J (ν u) (hNuAbsLe2 u) _ hNondegPair11
  obtain ⟨hULower3, hUUpper2⟩ := hU c (by omega) w sc g hBalance hG e st m l L q₀ N Q H hLevelSet B' Z hNondegPair11 v hWitness lo.toNNReal
  let xExt : Fin (k + 1) → w.A.M.F := Fin.snoc (α := fun _ => w.A.M.F) X X₀
  let sigmaExt : Fin (k + 1) → ℝ≥0 := Fin.snoc (α := fun _ => ℝ≥0) (fun _ => σ') lo.toNNReal
  let gLowExt : Fin (k + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) (fun _ => sc.G ^ 4) (sc.G / 2)
  let gHighExt : Fin (k + 1) → ℝ := fun _ => sc.G ^ 20
  let oExt : Fin (k + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) (fun _ => o) g₄
  have hXs : ∀ u, w.PathApproximation (xExt u) (gLowExt u) (gHighExt u) (oExt u) := by
    intro u
    induction u using Fin.lastCases with
    | last => simpa [xExt, gLowExt, gHighExt, oExt] using hUUpper2
    | cast u => simpa [xExt, gLowExt, gHighExt, oExt] using hPathApproxX u
  have hOneLeScale : ∀ u, 1 ≤ sigmaExt u := by
    intro u
    induction u using Fin.lastCases with
    | last =>
      simp only [sigmaExt, Fin.snoc_last]
      rw [← NNReal.coe_le_coe, hLoCoe]; exact_mod_cast hOneLeLo
    | cast u => simpa [sigmaExt] using hσ1
  have hg1 : g₄ ≤ 1 := hgFourLeO.trans hoLeOne
  have hBoundLeR : ∀ u, (sigmaExt u : ℝ) * (gLowExt u + oExt u) + 4 ≤ R := by
    intro u
    induction u using Fin.lastCases with
    | last =>
      simp only [sigmaExt, gLowExt, oExt, Fin.snoc_last, hLoCoe]
      have h1 : lo * (sc.G / 2 + g₄) ≤ lo * (sc.G / 2 + 1) := by gcongr
      have h2 : (2 : ℝ) ≤ σ' * sc.G := by nlinarith
      nlinarith
    | cast u =>
      simp only [sigmaExt, gLowExt, oExt, Fin.snoc_castSucc]
      have h1 : (σ' : ℝ) * (sc.G ^ 4 + o) ≤ σ' * (sc.G ^ 4 + 1) := by gcongr
      have h2 : sc.G ^ 4 * 99 ≤ sc.G ^ 5 := by
        have : sc.G ^ 5 = sc.G ^ 4 * sc.G := by ring
        rw [this]; gcongr; linarith
      have h3 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ hOneLeG
      nlinarith
  have hzs : ∀ u, D.z u = LocalModels.normalizeTrunc R (sigmaExt u • xExt u) := by
    intro u
    induction u using Fin.lastCases with
    | last => simp only [sigmaExt, xExt, Fin.snoc_last]; rw [hPartitionAux2, hULower3]
    | cast u => simp only [sigmaExt, xExt, Fin.snoc_castSucc]; exact hDz u
  obtain ⟨D', hDValid, hRadiusEq, hfin, hDegreeLe, hDistApprox, hFiberSum⟩ :=
    FiniteBasicApproximation.exists_finite_basic_graded_approx w D R hREq3 xExt sigmaExt hOneLeScale gLowExt gHighExt oExt hXs hBoundLeR hzs
  have hg' : ∀ u, D'.g u = shear6 (SupportFiberLimitTransfer.threeBranchMatrices ν v u) := by
    intro u
    rw [hDValid]
    induction u using Fin.lastCases with
    | last => rw [SupportFiberLimitTransfer.appendNode_last]; exact hTransferAux2
    | cast u => rw [SupportFiberLimitTransfer.appendNode_castSucc]; exact hGEq15 u
  have hDistCastSucc : ∀ u : Fin k, dist (D'.z u.castSucc) (σ' • X u) ≤ σ' * o + 4 := fun u => by
    have := hDistApprox u.castSucc; simpa [sigmaExt, xExt, oExt] using this
  have hDistLast : dist (D'.z (Fin.last k)) (lo.toNNReal • X₀) ≤ lo * g₄ + 4 := by
    have := hDistApprox (Fin.last k); simpa [sigmaExt, xExt, oExt, hLoCoe] using this
  have hCombNonneg : 0 ≤ σ' * o + 4 + lo * g₄ := by positivity
  have hSigmaONonneg : 0 ≤ (σ' : ℝ) * o := by positivity
  have hLoGapNonneg : 0 ≤ lo * g₄ := by positivity
  have hMBound := hM c (by omega) w sc g hBalance hG e st m l L q₀ N Q H hLevelSet lo hi hsupp hhi hlh denominator3 hParamBound hGapLe Θ hΘ J ν
    hNuInj hk hKBound15 hNuAbsLe2 σ' hσ1 hSigmaLeLo hKSigmaPrimeNonneg hΛ B' Z hNondegPair11 s hSLe5 hSNotNu v hWitness hNuNeV hSNe2 D' (σ' * o + 4 + lo * g₄) hCombNonneg
    (fun u => (hDistCastSucc u).trans (by linarith)) (hDistLast.trans (by linarith))
  rw [← hyDef3] at hMBound
  have hNBound := fun (u : ℤ) (hu : (|u| : ℝ) ≤ H) =>
    hN c (by omega) w sc g hBalance hG e st m l L q₀ N Q H hLevelSet J u hu B' Z hNondegPair11
  have hNormYSqLe : norm2 y ^ 2 ≤ totalSelfEnergy sc.n st + o := by rw [hyDef3]; exact (hNBound s hSLe5).1
  have hNormXSqLe : ∀ u, norm2 (X u) ^ 2 ≤ 2 * totalSelfEnergy sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * o := fun u => by
    rw [hyDef3]; exact (hNBound (ν u) (hNuAbsLe2 u)).2.1
  have hNormXZeroSqLe : norm2 X₀ ^ 2 ≤ 2 * ∑ α, Real.log (Q α) := by
    rcases hWitness with rfl | rfl
    · exact (hNBound s hSLe5).2.2.1
    · exact (hNBound s hSLe5).2.2.2
  obtain ⟨hsq, -, hPl, hTailBound⟩ := EnergyBounds.level_data_energy_bounds (by omega : 1 ≤ c) hLevelSet hsupp hOneLeLo hhi
  have hCardLeT : (Fintype.card σ : ℝ) ≤ sc.T := hLevelSet.card_le.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have hSumLogQLe : ∑ α, Real.log (Q α) ≤ Fintype.card σ * (sc.T / 100) := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hLevelSet.hLogQLe6 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
  have hLogTwoGt : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hSumLogQNonneg : 0 ≤ ∑ α, Real.log (Q α) := Finset.sum_nonneg fun α _ =>
    (add_nonneg (mul_nonneg hm0 (Real.log_nonneg one_le_two)) zero_le_one).trans (hTailBound α)
  have hCardZeroOrBound : (Fintype.card σ : ℝ) = 0 ∨ (1 ≤ (Fintype.card σ : ℝ) ∧ 1 ≤ Θ ∧ (m : ℝ) ≤ sc.T / 69) := by
    rcases isEmpty_or_nonempty σ with hIsEmpty | ⟨⟨α₀⟩⟩
    · left; simp
    · right
      have h1 := (hTailBound α₀).trans (hLevelSet.hLogQLe6 α₀)
      have h2 : (m : ℝ) * 0.69 ≤ (m : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left hLogTwoGt.le hm0
      refine ⟨by exact_mod_cast Fintype.card_pos_iff.2 ⟨α₀⟩, ?_, by linarith⟩
      have h3 := (hTailBound α₀).trans (hΘ α₀)
      have h4 : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg hm0 (Real.log_nonneg one_le_two)
      linarith
  have hTSqEq : sc.T ^ 2 = sc.T * sc.T := by ring
  have hTLeSq : sc.T * 100 ≤ sc.T * sc.T := mul_le_mul_of_nonneg_left hT (by linarith)
  have hSumCardLeTSq : totalSelfEnergy sc.n st + Fintype.card σ ≤ sc.T ^ 2 / 4 := by
    rcases hCardZeroOrBound with h0 | ⟨h1, -, hm⟩
    · rw [h0] at hsq ⊢; simp only [zero_mul] at hsq; linarith
    · have h2 : (Fintype.card σ : ℝ) * m ≤ sc.T * (sc.T / 69) :=
        mul_le_mul hCardLeT hm hm0 (by linarith)
      have h3 : sc.T * (sc.T / 69) = sc.T ^ 2 / 69 := by ring
      linarith
  have hSqrtLeOfLeSq : ∀ a b : ℝ, 0 ≤ b → a ≤ b ^ 2 → √a ≤ b := fun a b hb h =>
    (Real.sqrt_le_sqrt h).trans (le_of_eq (Real.sqrt_sq hb))
  set yNormBound := √(totalSelfEnergy sc.n st + Fintype.card σ) with hTwoYLe
  set xNormBase := √(2 * totalSelfEnergy sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) with hNormBoundEq
  set xNormBound := √(2 * totalSelfEnergy sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ + 2) with hRootBound5
  set ConstantTermAdicSumBound := √(2 * ∑ α, Real.log (Q α)) with hRL
  have hBaseNonneg : 0 ≤ totalSelfEnergy sc.n st := by
    unfold totalSelfEnergy crossEnergy
    refine Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun j _ => setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    have : (0 : ℝ) < μ := hμ
    positivity
  have hNormYLe : norm2 y ≤ yNormBound := by
    rcases isEmpty_or_nonempty σ with hIsEmpty | hSigmaAux6
    · have hy0 : y = 0 := by
        show StructuralData.lowerProfile J' _ = 0
        simp [StructuralData.lowerProfile, coneSum, Finset.univ_eq_empty]
      rw [hy0, normOf_zero]; exact Real.sqrt_nonneg _
    · have h1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
      exact Real.le_sqrt_of_sq_le (by linarith)
  have hyBoundLeT : yNormBound ≤ sc.T := hSqrtLeOfLeSq _ _ (by linarith) (by linarith)
  have hxBoundLeT : xNormBound ≤ sc.T := by
    apply hSqrtLeOfLeSq _ _ (by linarith)
    have h1 : ∑ α, Real.log (Q α) ≤ sc.T * (sc.T / 100) :=
      hSumLogQLe.trans (mul_le_mul_of_nonneg_right hCardLeT (by positivity))
    have h3 : sc.T * (sc.T / 100) = sc.T ^ 2 / 100 := by ring
    linarith
  have hXZeroBoundLeT : ConstantTermAdicSumBound ≤ sc.T := by
    apply hSqrtLeOfLeSq _ _ (by linarith)
    have h1 : ∑ α, Real.log (Q α) ≤ sc.T * (sc.T / 100) :=
      hSumLogQLe.trans (mul_le_mul_of_nonneg_right hCardLeT (by positivity))
    have h3 : sc.T * (sc.T / 100) = sc.T ^ 2 / 100 := by ring
    linarith
  have hNormUpperLe : xNormBase ≤ xNormBound := Real.sqrt_le_sqrt (by linarith)
  have hNormXLe : ∀ u, norm2 (X u) ≤ xNormBound := fun u => Real.le_sqrt_of_sq_le (by
    have := hNormXSqLe u
    have : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    linarith)
  have hNormXZeroLe : norm2 X₀ ≤ ConstantTermAdicSumBound := Real.le_sqrt_of_sq_le hNormXZeroSqLe
  have hYBoundSqLe : yNormBound ^ 2 ≤ 2 * Fintype.card σ * Θ := by
    rw [hTwoYLe, Real.sq_sqrt (by positivity)]
    rcases hCardZeroOrBound with h0 | ⟨h1, hOneLeTheta5, -⟩
    · rw [h0] at hsq ⊢; simp only [zero_mul] at hsq ⊢; linarith
    · have h2 : (Fintype.card σ : ℝ) * m ≤ Fintype.card σ * Θ := mul_le_mul_of_nonneg_left hmLeTheta (by linarith)
      have h5 : (Fintype.card σ : ℝ) ≤ Fintype.card σ * Θ := le_mul_of_one_le_right (by linarith) hOneLeTheta5
      linarith
  set fiberAtS := D'.supportFiltration.eval2 ((s : ℚ), 1) with hDataSpec
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := by simp [Prod.ext_iff]
  have hNF : norm2 fiberAtS ≤ k * (σ' * xNormBound + σ' * o + 4) + (lo * ConstantTermAdicSumBound + lo * g₄ + 4) := by
    refine (OppositeCellBounds.generic_fiber_norm_le_sum D' hp0).trans ?_
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ u : Fin k, norm2 (D'.z u.castSucc) ≤ k * (σ' * xNormBound + σ' * o + 4) := by
      calc ∑ u : Fin k, norm2 (D'.z u.castSucc) ≤ ∑ _u : Fin k, (σ' * o + 4 + σ' * xNormBound) :=
            Finset.sum_le_sum fun u _ => OppositeCellBounds.norm_le_of_dist_smul_le (hDistCastSucc u) (hNormXLe u)
        _ = k * (σ' * xNormBound + σ' * o + 4) := by simp; ring
    have h2 := OppositeCellBounds.norm_le_of_dist_smul_le hDistLast hNormXZeroLe
    rw [hLoCoe] at h2
    linarith
  have hLoLeQuarter : lo ≤ k * σ' / 4 := by linarith
  have hNormFiberLe : norm2 fiberAtS ≤ (2 * k + 2) * (σ' * sc.T + σ' + 4) :=
    CombinedScaleBounds.nf_le_of_parameter_bounds (by linarith) (by positivity) (by linarith) hxBoundLeT (Real.sqrt_nonneg _) hXZeroBoundLeT hoLeOne hg0 hg1 hLoNonneg
      hLoLeQuarter hNF
  have hyMeanZero : y.mean2 = 0 := (shearedFamily e J' s).mean _ hUX
  have hyA : w.PathApproximation y (sc.G ^ 4) (sc.G ^ 20) o :=
    hA c (by omega) w sc g hBalance hG e st m l L q₀ N Q H hLevelSet J s hSLe5 _ hUX
  have hHBound := hLevelSet.one_le_height_of_totalRadius_pos
  have hLogTwoHLe : Real.log (2 * H) ≤ 1 + sc.T := by
    have h2 : Real.log (2 * H) = Real.log 2 + Real.log H := Real.log_mul (by norm_num) (by linarith)
    have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have h4 : Real.log H ≤ sc.T := hLevelSet.hLogHLe2.trans (by
      calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
        _ = sc.T := Real.rpow_one _)
    linarith
  have hLogTwoHNonneg : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hLogOneAddAbsLe : ∀ x : ℝ, |x| ≤ H → Real.log (1 + |x|) ≤ sc.T ^ 2 := by
    intro x hx
    have h1 : Real.log (1 + |x|) ≤ Real.log (2 * H) := Real.log_le_log (by positivity) (by linarith)
    exact h1.trans (hLogTwoHLe.trans hOneAddTLeSq)
  have hLogBranchLe : ∀ u, Real.log (1 + |((SupportFiberLimitTransfer.threeBranchMatrices ν v u : ℤ) : ℝ)|) ≤ sc.T ^ 2 := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [SupportFiberLimitTransfer.appendNode_last]; exact hLogOneAddAbsLe _ (by rcases hWitness with rfl | rfl <;> simp <;> linarith)
    | cast u => rw [SupportFiberLimitTransfer.appendNode_castSucc]; exact hLogOneAddAbsLe _ (hNuAbsLe2 u)
  have hs' : ∀ u, s ≠ SupportFiberLimitTransfer.threeBranchMatrices ν v u := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [SupportFiberLimitTransfer.appendNode_last]; exact hSNe2
    | cast u => rw [SupportFiberLimitTransfer.appendNode_castSucc]; exact hSNotNu u
  set degree2 : ℝ := (D'.degree2 : ℝ) with hTotalRadiusDef
  set S : ℝ := degree2 + norm2 fiberAtS + sc.G ^ 4 + 2 with hSEq3
  set K : ℝ := o ^ 2 / (8 * S + 4 * degree2 + 1) with hKEq
  have hRadiusNonneg : 0 ≤ degree2 := Nat.cast_nonneg _
  have hGPowNonneg : 0 ≤ sc.G ^ 4 := by positivity
  have hS2 : 2 ≤ S := by have := normOf_nonneg fiberAtS; linarith
  have hden : 0 < 8 * S + 4 * degree2 + 1 := by linarith
  have hK : 0 < K := div_pos (by positivity) hden
  have hoSqEq : o ^ 2 = 8 * (S * K) + 4 * (degree2 * K) + K := by
    have : K * (8 * S + 4 * degree2 + 1) = o ^ 2 := div_mul_cancel₀ _ hden.ne'
    rw [← this]; ring
  have hS : degree2 + |fiberAtS.mean2| + 2 * o ≤ S := by
    have := Filtration2.abs_firstMoment_le_norm_of_mass_one (mass_sub_eq_one w.A) fiberAtS
    linarith
  have hS' : sc.G ^ 4 + 2 * o ≤ S := by linarith [normOf_nonneg fiberAtS]
  have hTotalRadiusLe : degree2 ≤ sc.T * sc.G ^ 7 := by
    have h1 : D'.degree2 ≤ (k + 1) * R := by
      unfold LocalModels.Data2.degree2
      calc ∑ u, D'.R u ≤ ∑ _u : Fin (k + 1), R := Finset.sum_le_sum fun u _ => by rw [hRadiusEq]; exact (hREq3 u).le
        _ = (k + 1) * R := by simp
    have h2 : degree2 ≤ ((k : ℝ) + 1) * R := by rw [hTotalRadiusDef]; exact_mod_cast h1
    exact h2.trans (mul_le_mul (by linarith) hRLeGPow2 (Nat.cast_nonneg _) (by linarith))
  have hSumDNonneg : 0 ≤ ∑ u, w.d.D (D'.z u) := Finset.sum_nonneg fun u _ => DegreeTheory.D_nonneg w.d (hfin u)
  have hSumDLe2 : ∑ u, w.d.D (D'.z u) ≤ (2 * k + 2) * (σ' * sc.G ^ 20) := by
    rw [Fin.sum_univ_castSucc]
    refine CombinedScaleBounds.add_le_of_lower_scale_le_quarter (by linarith) (by positivity) (by positivity) hLoLeQuarter ?_ ?_
    · calc ∑ u : Fin k, w.d.D (D'.z u.castSucc) ≤ ∑ _u : Fin k, (σ' : ℝ) * sc.G ^ 20 :=
            Finset.sum_le_sum fun u _ => by have := hDegreeLe u.castSucc; simpa [sigmaExt, gHighExt] using this
        _ = k * (σ' * sc.G ^ 20) := by simp
    · have := hDegreeLe (Fin.last k); simpa [sigmaExt, gHighExt, hLoCoe] using this
  have hLambdaPos : 0 < sc.ω.Λ := sc.ω.lambda_pos2
  have hErrDivLambdaLe : o + ((k : ℝ) + 2) ^ 2 * Real.log (2 * H) / sc.ω.Λ ≤
      (sc.T ^ (c₁ + 10))⁻¹ + (sc.T + 1) ^ 2 * (1 + sc.T) / sc.ω.Λ :=
    CombinedScaleBounds.lower_tail_factor_le_two_div_pow (by linarith) (by linarith) hLogTwoHNonneg hLogTwoHLe hLambdaPos
  have hε := ExceptionalPrimeWeightBounds.total_exceptional_weight_lt_one (o := o) (T := sc.T) (G := sc.G) (σ' := σ') (k := 2 * k + 2) (degree2 := degree2)
    (NF := norm2 fiberAtS) (S := S) (K := K) (Λ := sc.ω.Λ) (degreeSum3 := ∑ u, w.d.D (D'.z u)) (shiftComplexityBound := isPadicScaling.shiftComplexityBound w D' sc.T)
    (errorTerm14 := isPadicScaling.translationFibreHeightBound w D' sc.T) c₁ c hT hScaleBound hOneLeSigmaPrime (by positivity) hTwoKPlusTwoLeT hyDef3 hRadiusNonneg hTotalRadiusLe (normOf_nonneg _) hNormFiberLe
    rfl rfl hSumDNonneg hSumDLe2 rfl rfl (by omega) hΛ hErrDivLambdaLe
  have hBranchEstimate := InterpolationGramBounds.generic_fibre_gram_lower_of_path w sc.ω D' (SupportFiberLimitTransfer.threeBranchMatrices ν v) hg' hfin hLogBranchLe s hs' (hLogOneAddAbsLe _ hSLe5) hyMeanZero hyA hoPos
    hS hS' hK hMBound hε
  rw [← hTotalRadiusDef, ← hDataSpec] at hBranchEstimate
  clear_value K S degree2
  have hr : √(4 * degree2 * K) ≤ o := by
    apply hSqrtLeOfLeSq _ _ hoPos.le
    have : 0 ≤ S * K := by positivity
    linarith [hK.le]
  have he₀ : 2 * (o + 4 * o) + √(8 * S * K) ≤ 11 * o := by
    have : √(8 * S * K) ≤ o := by
      apply hSqrtLeOfLeSq _ _ hoPos.le
      have : 0 ≤ degree2 * K := by positivity
      linarith [hK.le]
    linarith
  have hdist : dist (D.supportFiltration.eval2 ((s : ℚ), 1)) fiberAtS ≤ k * (3 * (σ' * o) + 10) + (3 * (lo * g₄) + 10) := by
    have h := hFiberSum ((s : ℚ), 1) hp0
    rw [Fin.sum_univ_castSucc] at h
    simp [sigmaExt, oExt, hLoCoe] at h
    exact h.trans (le_of_eq (by ring))
  have hI : pairing2 fiberAtS y - (k * (3 * (σ' * o) + 10) + (3 * (lo * g₄) + 10)) * norm2 y ≤ pairing2 (D.supportFiltration.eval2 ((s : ℚ), 1)) y := by
    have h1 := abs_inner_sub_le_norm_mul_dist y (D.supportFiltration.eval2 ((s : ℚ), 1)) fiberAtS
    rw [inner_comm y, inner_comm y] at h1
    have h2 := (abs_le.mp h1).1
    have h3 := mul_le_mul_of_nonneg_left hdist (normOf_nonneg y)
    linarith
  have hCombineBound := InnerBoundArithmetic.inner_lower_bound_assembly (k := k) (σ' := σ') (Y := norm2 y) (yNormBound := yNormBound) (xNormBound := xNormBound) (xNormBase := xNormBase)
    (xZeroBound := ConstantTermAdicSumBound) (NF := norm2 fiberAtS) (o := o) (ε := (sc.T ^ c₁)⁻¹) (T := sc.T) (M := Fintype.card σ) (Θ := Θ) (c := c)
    (Pl := Fintype.card Pl) (lo := lo) (hi := hi) (ϖ := √(10 * Real.log denominator3 / denominator3))
    (q := √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log denominator3 / denominator3)) (g := g₄) (SubmoduleSequence := totalSelfEnergy sc.n st)
    (Dg := levelMassDrop e sc.n st - lo * upperTotalWeight e sc.n st) (I := pairing2 (D.supportFiltration.eval2 ((s : ℚ), 1)) y) (I' := pairing2 fiberAtS y)
    (r := √(4 * degree2 * K)) (e₀ := 2 * (o + 4 * o) + √(8 * S * K))
    hThreeLeK hkLeT2 hOneLeSigmaPrime hT hoPos.le hoLeOne hoMulPowLeInv (normOf_nonneg _) hNormYLe hyBoundLeT (Real.sqrt_nonneg _) hxBoundLeT (Real.sqrt_nonneg _) hNormUpperLe
    (Real.sqrt_nonneg _) hXZeroBoundLeT (hCardZeroOrBound.imp id fun h => ⟨h.1, h.2.1⟩) hYBoundSqLe (Nat.cast_nonneg _) hPl
    (by exact_mod_cast (by omega : 200 ≤ c)) hSqrtNonneg hOneLeLo hlh hFourLoLeKSigma rfl hg0 hgFourLeO (normOf_nonneg _) hNF (Real.sqrt_nonneg _) hr
    (by positivity) he₀ (by ring_nf; ring_nf at hBranchEstimate; linarith) hI
  linarith

end ZetaTheory.IsAdmissibleZeta.GradedFamilies2
