/- Reading edition
Establishes a generic fibre Gram lower bound for shifted approximants on added box
coordinates with logarithmic and inverse power error terms.
-/

module

public import P.Zeta.O.OppositeCellStability
public import P.Zeta.E.EndomorphismOrderSumBounds
public import P.Zeta.R.ReweightedShearedBoxFamily
public import P.Zeta.P.PrimeReductionGramBound
public import P.Zeta.E.ExtensionLogErrorAbsorption
public import P.Zeta.E.ExceptionalPrimeWeightBudget
public import P.Zeta.T.TranslationChartGenericFibreBounds
public import P.Zeta.F.FiniteBasicGradedDataApproximation
public import P.Zeta.P.PairedBoxPartitionBounds
public import P.Analytic.M.MeasureTheoryPublicExports
public import P.Zeta.O.OppositeCellNormAndGramBounds
public import P.Zeta.P.ProfileEnergyBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.GradedFamilies2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta

set_option maxHeartbeats 800000 in
theorem shifted_family_gram_lower_log_error (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (denominator3 : ℝ), 2 ≤ denominator3 → scaleGap e N 1 denominator3 → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : SampleDomain → Box Q) (Z : SampleDomain → Box N), Uniform2 (pair2 B' Z) → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : LocalModels.Data2 w.A.M k, (∀ u, D.g u = shear6 (ν u)) → (∀ u, D.R u = R) →
      (∀ u, D.z u = LocalModels.normalizeTrunc R (σ' • (reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y (pair2 B' Z))) →
      k * σ' * totalSelfEnergy sc.n st - levelMassDrop e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log denominator3 / denominator3) + k)) / 2 + k * σ' * (sc.T ^ c₁)⁻¹) ≤
        pairing2 (D.supportFiltration.eval2 ((s : ℚ), 1)) ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s).Y (fun o => liftAdd (B' o) (Z o))) := by
  obtain ⟨cM, hM⟩ := PrimeReductionGram.reduced_sheared_gram_lower hS (c₁ + 10)
  obtain ⟨cA, hA⟩ := WittInputsSetup.sheared_witt_inputs hS (c₁ + 10)
  obtain ⟨cB, hB⟩ := WittInputsSetup.opposite_witt_inputs hS (c₁ + 10)
  obtain ⟨cN, hN⟩ := PairedBoxPartitionBounds.shifted_pair_partition_norm_bounds hS (c₁ + 10)
  refine ⟨cM + cA + cB + cN + 10 * c₁ + 400, ?_⟩
  intro c hc w sc g hBalance hG Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hLevelSet lo hi hsupp hhi hlh denominator3 hTwoLeDenominator hGapLe Θ hmLeTheta hΘ
    J k ν hInj8 hk hKBound15 hNuAbsLe2 σ' hσ1 hSigmaLeLo hFourHiLeKSigmaPrime hΛ R hR1 hRLower5 hRLeGPow2 B' Z hUniformPair s hSLe5 hSNotNu D hGEq15 hREq3 hDz
  have hT := sc.hundred_le_T
  have hScaleBound := sc.threshold_le_half
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hOneLeG : (1 : ℝ) ≤ sc.G := by linarith
  have hOneLeSigma : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have hOneLeKCast : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hkLeT2 : (k : ℝ) ≤ sc.T := hKBound15.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have hUX : Uniform2 fun o => liftAdd (B' o) (Z o) := Uniform2.comp hUniformPair shiftAdd_isBalanced
  set J' := fun α => (J α).toRationalApproximantFamily.toStructuralData with hJ'
  set y := (shearedFamily e J' s).Y (fun o => liftAdd (B' o) (Z o)) with hyDef2
  set X : Fin k → w.A.M.F := fun u => (reweightedShearedFamily e J' (ν u) N).Y (pair2 B' Z) with hXDef5
  set o : ℝ := (sc.T ^ (c₁ + 10))⁻¹ with hoDef
  have hoPos : 0 < o := inv_pos.2 (pow_pos (by linarith) _)
  have hoLeOne : o ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeT)
  have hoMulPowLeInv : o * sc.T ^ 10 ≤ (sc.T ^ c₁)⁻¹ := by
    have hTNeZero : sc.T ≠ 0 := by positivity
    rw [hoDef, pow_add]
    field_simp
    rfl
  have hw0 : 0 ≤ hi * √(10 * Real.log denominator3 / denominator3) := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hPathApproxX : ∀ u, w.PathApproximation (X u) (sc.G ^ 4) (sc.G ^ 20) o := fun u =>
    hB c (by omega) w sc g hBalance hG e st m l L q₀ N Q H hLevelSet J (ν u) (hNuAbsLe2 u) _ hUniformPair
  have hEachLe : ∀ u : Fin k, ((fun _ => σ') u : ℝ) * ((fun _ => sc.G ^ 4) u + (fun _ => o) u) + 4 ≤ R := by
    intro u
    have h1 : (σ' : ℝ) * (sc.G ^ 4 + o) ≤ σ' * (sc.G ^ 4 + 1) := by gcongr
    have h2 : sc.G ^ 4 * 99 ≤ sc.G ^ 5 := by
      have : sc.G ^ 5 = sc.G ^ 4 * sc.G := by ring
      rw [this]; gcongr; linarith
    have h3 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ hOneLeG
    show (σ' : ℝ) * (sc.G ^ 4 + o) + 4 ≤ R
    nlinarith
  obtain ⟨D', hDValid, hRadiusEq, hfin, hDegreeLe, hDistApprox, hFiberSum⟩ :=
    FiniteBasicApproximation.exists_finite_basic_graded_approx w D R hREq3 X (fun _ => σ') (fun _ => hσ1) (fun _ => sc.G ^ 4) (fun _ => sc.G ^ 20)
      (fun _ => o) hPathApproxX hEachLe hDz
  have hg' : ∀ u, D'.g u = shear6 (ν u) := fun u => by rw [hDValid]; exact hGEq15 u
  have hDistScaled : ∀ u, dist (D'.z u) (σ' • X u) ≤ σ' * o + 4 := fun u => hDistApprox u
  have hSigmaONonneg : (0 : ℝ) ≤ σ' * o + 4 := by positivity
  have hMApplied := hM c (by omega) w sc g hBalance hG e st m l L q₀ N Q H hLevelSet lo hi hsupp hhi hlh J ν hInj8 hKBound15 hNuAbsLe2
    σ' hσ1 hSigmaLeLo hFourHiLeKSigmaPrime hΛ B' Z hUniformPair s hSLe5 hSNotNu D' (σ' * o + 4) hSigmaONonneg hDistScaled
  rw [← hoDef] at hMApplied
  have hNBound := fun (u : ℤ) (hu : (|u| : ℝ) ≤ H) =>
    hN c (by omega) w sc g hBalance hG e st m l L q₀ N Q H hLevelSet J u hu B' Z hUniformPair
  have hNormYSqLe : norm2 y ^ 2 ≤ totalSelfEnergy sc.n st + o := by rw [hoDef]; exact (hNBound s hSLe5).1
  have hNormXSqLe : ∀ u, norm2 (X u) ^ 2 ≤ 2 * totalSelfEnergy sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * o := fun u => by
    rw [hoDef]; exact (hNBound (ν u) (hNuAbsLe2 u)).2.1
  have hOneLeLo : (1 : ℝ) ≤ lo := hOneLeSigma.trans hSigmaLeLo
  obtain ⟨hsq, -, hPl, hTailBound⟩ := EnergyBounds.level_data_energy_bounds (by omega : 1 ≤ c) hLevelSet hsupp hOneLeLo hhi
  have hCardLeT : (Fintype.card σ : ℝ) ≤ sc.T := hLevelSet.card_le.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have hSumLogQLe : ∑ α, Real.log (Q α) ≤ Fintype.card σ * (sc.T / 100) := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hLevelSet.hLogQLe6 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
  have hLogTwoGt : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hCardZeroOrBound : (Fintype.card σ : ℝ) = 0 ∨ (1 ≤ (Fintype.card σ : ℝ) ∧ 1 ≤ Θ ∧ (m : ℝ) ≤ sc.T / 69) := by
    rcases isEmpty_or_nonempty σ with hSigmaEmpty | ⟨⟨α₀⟩⟩
    · left; simp
    · right
      have h1 := (hTailBound α₀).trans (hLevelSet.hLogQLe6 α₀)
      have h2 : (m : ℝ) * 0.69 ≤ (m : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left hLogTwoGt.le hm0
      refine ⟨by exact_mod_cast Fintype.card_pos_iff.2 ⟨α₀⟩, ?_, by linarith⟩
      have h3 := (hTailBound α₀).trans (hΘ α₀)
      have h4 : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg hm0 (Real.log_nonneg one_le_two)
      linarith
  have hTLeTSqDiv : sc.T ≤ sc.T ^ 2 / 100 := by nlinarith
  have hTSqNonneg : 0 ≤ sc.T ^ 2 := sq_nonneg _
  have hSumCardLeTSq : totalSelfEnergy sc.n st + Fintype.card σ ≤ sc.T ^ 2 / 4 := by
    rcases hCardZeroOrBound with h0 | ⟨h1, -, hm⟩
    · rw [h0] at hsq ⊢; simp only [zero_mul] at hsq; linarith
    · have h2 : (Fintype.card σ : ℝ) * m ≤ sc.T * (sc.T / 69) :=
        mul_le_mul hCardLeT hm hm0 (by linarith)
      have h3 : sc.T * (sc.T / 69) = sc.T ^ 2 / 69 := by ring
      linarith
  have hSqrtLeOfLeSq : ∀ a b : ℝ, 0 ≤ b → a ≤ b ^ 2 → √a ≤ b := fun a b hb h =>
    (Real.sqrt_le_sqrt h).trans (le_of_eq (Real.sqrt_sq hb))
  set yNormBound := √(totalSelfEnergy sc.n st + Fintype.card σ) with hyNormBoundDef
  set xNormBase := √(2 * totalSelfEnergy sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) with hNormBoundEq
  set xNormBound := √(2 * totalSelfEnergy sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ + 2) with hBAux2
  have hNormYLe : norm2 y ≤ yNormBound := by
    rcases isEmpty_or_nonempty σ with hSigmaEmpty | hSigmaAux6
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
  have hNormUpperLe : xNormBase ≤ xNormBound := Real.sqrt_le_sqrt (by linarith)
  have hNormXLe : ∀ u, norm2 (X u) ≤ xNormBound := fun u => Real.le_sqrt_of_sq_le (by
    have := hNormXSqLe u
    have : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    linarith)
  have hYUpper : yNormBound ≤ 2 * Fintype.card σ * Θ := by
    rcases hCardZeroOrBound with h0 | ⟨h1, hOneLeTheta5, -⟩
    · have hs0 : totalSelfEnergy sc.n st ≤ 0 := by rw [h0] at hsq; simpa using hsq
      rw [h0]; simp only [mul_zero, zero_mul]
      rw [hyNormBoundDef, h0, add_zero]
      exact Real.sqrt_eq_zero'.2 hs0 |>.le
    · apply hSqrtLeOfLeSq _ _ (by positivity)
      have h2 : (Fintype.card σ : ℝ) * m ≤ Fintype.card σ * Θ := mul_le_mul_of_nonneg_left hmLeTheta (by linarith)
      have h3 : (1 : ℝ) ≤ 2 * Fintype.card σ * Θ := by
        have := one_le_mul_of_one_le_of_one_le h1 hOneLeTheta5
        linarith
      have h4 : 2 * Fintype.card σ * Θ ≤ (2 * Fintype.card σ * Θ) ^ 2 := le_self_pow₀ h3 (by norm_num)
      have h5 : (Fintype.card σ : ℝ) ≤ Fintype.card σ * Θ := le_mul_of_one_le_right (by linarith) hOneLeTheta5
      linarith
  set fiberAtS := D'.supportFiltration.eval2 ((s : ℚ), 1) with hDataSpec
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := by simp [Prod.ext_iff]
  have hNF : norm2 fiberAtS ≤ k * (σ' * xNormBound + σ' * o + 4) := by
    refine (OppositeCellBounds.generic_fiber_norm_le_sum D' hp0).trans ?_
    calc ∑ v, norm2 (D'.z v) ≤ ∑ _v : Fin k, (σ' * o + 4 + σ' * xNormBound) :=
          Finset.sum_le_sum fun v _ => OppositeCellBounds.norm_le_of_dist_smul_le (hDistScaled v) (hNormXLe v)
      _ = k * (σ' * xNormBound + σ' * o + 4) := by simp; ring
  have hNormLe : norm2 fiberAtS ≤ k * (σ' * sc.T + σ' + 4) := by
    refine hNF.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have h1 : (σ' : ℝ) * xNormBound ≤ σ' * sc.T := mul_le_mul_of_nonneg_left hxBoundLeT (by positivity)
    have h2 : (σ' : ℝ) * o ≤ σ' := by
      have := mul_le_mul_of_nonneg_left hoLeOne (by positivity : (0 : ℝ) ≤ σ'); simpa using this
    linarith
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
    have h1 : Real.log (1 + |x|) ≤ Real.log (2 * H) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith
  have hLogNuLe : ∀ v, Real.log (1 + |(ν v : ℝ)|) ≤ sc.T ^ 2 := fun v => hLogOneAddAbsLe _ (hNuAbsLe2 v)
  set degree2 : ℝ := (D'.degree2 : ℝ) with hDegreeDef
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
  have hHeightLe : degree2 ≤ sc.T * sc.G ^ 7 := by
    have h1 : D'.degree2 ≤ k * R := by
      unfold LocalModels.Data2.degree2
      calc ∑ v, D'.R v ≤ ∑ _v : Fin k, R := Finset.sum_le_sum fun v _ => by rw [hRadiusEq]; exact (hREq3 v).le
        _ = k * R := by simp
    have h2 : degree2 ≤ (k : ℝ) * R := by rw [hDegreeDef]; exact_mod_cast h1
    exact h2.trans (mul_le_mul hkLeT2 hRLeGPow2 (Nat.cast_nonneg _) (by linarith))
  have hDSumNonneg : 0 ≤ ∑ v, w.d.D (D'.z v) := Finset.sum_nonneg fun v _ => DegreeTheory.D_nonneg w.d (hfin v)
  have hDSumLe : ∑ v, w.d.D (D'.z v) ≤ k * (σ' * sc.G ^ 20) := by
    calc ∑ v, w.d.D (D'.z v) ≤ ∑ _v : Fin k, (σ' : ℝ) * sc.G ^ 20 := Finset.sum_le_sum fun v _ => hDegreeLe v
      _ = k * (σ' * sc.G ^ 20) := by simp
  have hLambdaPos : 0 < sc.ω.Λ := sc.ω.lambda_pos2
  have hFormula : o + ((k : ℝ) + 1) ^ 2 * Real.log (2 * H) / sc.ω.Λ ≤
      (sc.T ^ (c₁ + 10))⁻¹ + (sc.T + 1) ^ 2 * (1 + sc.T) / sc.ω.Λ := by
    rw [← hoDef]
    have h1 : ((k : ℝ) + 1) ^ 2 ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : ((k : ℝ) + 1) ^ 2 * Real.log (2 * H) ≤ (sc.T + 1) ^ 2 * (1 + sc.T) :=
      mul_le_mul h1 hLogTwoHLe hLogTwoHNonneg (by positivity)
    have h3 := div_le_div_of_nonneg_right h2 hLambdaPos.le
    linarith
  have hε := ExceptionalPrimeWeightBounds.total_exceptional_weight_lt_one (o := o) (T := sc.T) (G := sc.G) (σ' := σ') (k := k) (degree2 := degree2) (NF := norm2 fiberAtS)
    (S := S) (K := K) (Λ := sc.ω.Λ) (degreeSum3 := ∑ v, w.d.D (D'.z v)) (shiftComplexityBound := isPadicScaling.shiftComplexityBound w D' sc.T)
    (errorTerm14 := isPadicScaling.translationFibreHeightBound w D' sc.T) c₁ c hT hScaleBound hOneLeSigma (Nat.cast_nonneg _) hkLeT2 hoDef hRadiusNonneg hHeightLe (normOf_nonneg _) hNormLe
    rfl rfl hDSumNonneg hDSumLe rfl rfl (by omega) hΛ hFormula
  have hFinal := InterpolationGramBounds.generic_fibre_gram_lower_of_path w sc.ω D' ν hg' hfin hLogNuLe s hSNotNu (hLogOneAddAbsLe _ hSLe5) hyMeanZero hyA hoPos hS hS' hK hMApplied hε
  clear_value K S degree2
  rw [← hDegreeDef, ← hDataSpec] at hFinal
  have hr : √(4 * degree2 * K) ≤ o := by
    apply hSqrtLeOfLeSq _ _ hoPos.le
    have : 0 ≤ S * K := by positivity
    linarith [hK.le]
  have he₀ : 2 * (o + 4 * o) + √(8 * S * K) ≤ 11 * o := by
    have : √(8 * S * K) ≤ o := by
      apply hSqrtLeOfLeSq _ _ hoPos.le
      have : 0 ≤ degree2 * K := by positivity
      linarith [hK.le]
    linarith only [this]
  have hdist : dist (D.supportFiltration.eval2 ((s : ℚ), 1)) fiberAtS ≤ k * (3 * (σ' * o) + 10) := by
    have h := hFiberSum ((s : ℚ), 1) hp0
    beta_reduce at h
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact h
  have hI : pairing2 fiberAtS y - k * (3 * (σ' * o) + 10) * norm2 y ≤ pairing2 (D.supportFiltration.eval2 ((s : ℚ), 1)) y := by
    have h1 := abs_inner_sub_le_norm_mul_dist y (D.supportFiltration.eval2 ((s : ℚ), 1)) fiberAtS
    rw [inner_comm y, inner_comm y] at h1
    have h2 := (abs_le.mp h1).1
    have h3 : norm2 y * dist (D.supportFiltration.eval2 ((s : ℚ), 1)) fiberAtS ≤ norm2 y * (k * (3 * (σ' * o) + 10)) :=
      mul_le_mul_of_nonneg_left hdist (normOf_nonneg _)
    linarith only [h2, h3]
  exact ExtensionLogEstimates.scaled_main_term_sub_error_le (k := k) (σ' := σ') (Y := norm2 y) (yNormBound := yNormBound) (xNormBound := xNormBound) (NF := norm2 fiberAtS) (o := o)
    (T := sc.T) (M := Fintype.card σ) (Θ := Θ) (c := c) (Pl := Fintype.card Pl)
    (hw := hi * √(10 * Real.log denominator3 / denominator3)) (SubmoduleSequence := totalSelfEnergy sc.n st) (Dg := levelMassDrop e sc.n st) (xNormBase := xNormBase)
    hOneLeKCast hOneLeSigma hT hoPos.le hoLeOne hoMulPowLeInv (normOf_nonneg _) hNormYLe hyBoundLeT (Real.sqrt_nonneg _) hxBoundLeT (Real.sqrt_nonneg _) hNormUpperLe
    (hCardZeroOrBound.imp id fun h => ⟨h.1, h.2.1⟩) hYUpper (Nat.cast_nonneg _) hPl (by exact_mod_cast (by omega : 60 ≤ c)) hw0
    (normOf_nonneg _) hNF (Real.sqrt_nonneg _) hr (by positivity) he₀ hFinal hI

end ZetaTheory.IsAdmissibleZeta.GradedFamilies2
