/- Reading edition
Proves a filtering estimate for dominated moduli families in the regime T ≤ ϖ ≤ βT with
truncation radius between ϖG² and G⁴, using an auxiliary truncation lemma.
-/

module
public import P.Zeta.P.ProfileControlledApproxEstimate
public import P.Zeta.W.WeightedPathApproximationBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.UniformProfileFilter

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter
open ZetaTheory.WeightedPathApproximation

private theorem truncation_aux_bound {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {Θ : ℝ} {κ m : ℕ} {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] {a : ℕ → ℝ → ℝ≥0} (J : ∀ i, w.VanishingWeights sc (Q i) a) (B : SampleDomain → ResidueBox (κ := κ) Q)
    (hB : Uniform2 B) (hΘ : 100 ≤ Θ) (hPowLeT4 : Θ ^ 40 ≤ sc.T) (hMLe15 : (m : ℝ) ≤ Θ)
    (hN1 : (1 : ℝ) ≤ ((Fintype.card (CoordIndex2 κ m) + 1 : ℕ) : ℝ))
    (hNBound20 : ((Fintype.card (CoordIndex2 κ m) + 1 : ℕ) : ℝ) ≤ 3 * Θ ^ 2) (he : sc.e ≤ (sc.T ^ 2)⁻¹)
    (hΛ : sc.G ^ 14 ≤ sc.ω.Λ) :
    w.PathApproximation ((StructuralData.smul ((5 * m : ℕ) : ℝ≥0)
        (StructuralData.stack fun α : CoordIndex2 κ m => (J α.2).toRationalApproximantFamily.toStructuralData)).Y B) (sc.G ^ 10) (sc.G ^ 10) (100 / sc.T) := by
  have hOneLeTheta10 : (1 : ℝ) ≤ Θ := by linarith
  have hTLeG : sc.T ≤ sc.G := sc.threshold_le_half
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos4 : 0 < sc.T := by linarith
  have hOneLeG5 : (1 : ℝ) ≤ sc.G := by linarith
  have hThetaLeG2 : Θ ≤ sc.G := by
    have : Θ ≤ Θ ^ 40 := le_self_pow₀ hOneLeTheta10 (by norm_num)
    linarith
  have he₀ : 0 < (sc.T ^ 2)⁻¹ := by positivity
  have hNondegenerate12 : ∀ α, Uniform2 (fun o => B o α) := ZeroEstimates.nondegenerate_component3 (X := fun α o => B o α) hB
  obtain ⟨hMeanAux, hS1, hOneLeH, hLambdaLower, he1, hLambdaBound⟩ := parameter_bounds_of_pow_le (K := ((1 : ℝ≥0) : ℝ)) hΘ hPowLeT4 hTLeG hN1 hNBound20
    (by simp) (by simpa using hOneLeTheta10)
  have hP := pathApproximation_weighted_sum (fun α : CoordIndex2 κ m => (J α.2).Y fun o => B o α) (fun _ => 1) 1 le_rfl
    (fun _ => le_rfl) sc.ω hOneLeG5 he₀ hMeanAux (fun α => (J α.2).mean _ (hNondegenerate12 α))
    (fun α => Setup2.PathApproximation.mono w ((J α.2).approx _ (hNondegenerate12 α)) le_rfl le_rfl he) (hLambdaLower.trans hΛ)
  simp only [one_smul] at hP
  have hFiveMulMEstimate := pathApproximation_smul2 hP ((5 * m : ℕ) : ℝ≥0)
  have h5 : (((5 * m : ℕ) : ℝ≥0) : ℝ) ≤ 5 * Θ := by push_cast; linarith
  have hFiveMulMNonneg : (0 : ℝ) ≤ (((5 * m : ℕ) : ℝ≥0) : ℝ) := by positivity
  have hGPowMono : ∀ j k : ℕ, j ≤ k → sc.G ^ j ≤ sc.G ^ k := fun j k h => pow_le_pow_right₀ hOneLeG5 h
  have hS0 : 0 ≤ 2 * (((Fintype.card (CoordIndex2 κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * sc.G + 2)) := by positivity
  refine Setup2.PathApproximation.mono w hFiveMulMEstimate ?_ ?_ ?_
  · calc (((5 * m : ℕ) : ℝ≥0) : ℝ) * (2 * (((Fintype.card (CoordIndex2 κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * sc.G + 2)))
        ≤ (5 * Θ) * (2 * (sc.G ^ 2 / 100)) := by gcongr
      _ ≤ sc.G * sc.G ^ 2 := by nlinarith
      _ = sc.G ^ 3 := by ring
      _ ≤ sc.G ^ 10 := hGPowMono 3 10 (by norm_num)
  · have hCardSumNonneg : 0 ≤ ((Fintype.card (CoordIndex2 κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * sc.G) +
        2000 * ((Fintype.card (CoordIndex2 κ m) + 1 : ℕ) : ℝ) *
        (((Fintype.card (CoordIndex2 κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * sc.G + 2)) *
        Real.log (2 * (((Fintype.card (CoordIndex2 κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * sc.G + 2)) /
          (((1 : ℝ≥0) : ℝ) * (sc.T ^ 2)⁻¹)) := by
      positivity
    calc _ ≤ (5 * Θ) * sc.G ^ 8 := mul_le_mul h5 hOneLeH hCardSumNonneg (by positivity)
      _ ≤ sc.G ^ 2 * sc.G ^ 8 := by
          gcongr
          nlinarith
      _ = sc.G ^ 10 := by ring
  · calc (((5 * m : ℕ) : ℝ≥0) : ℝ) * (20 * ((Fintype.card (CoordIndex2 κ m) + 1 : ℕ) : ℝ) *
          (((1 : ℝ≥0) : ℝ) * (sc.T ^ 2)⁻¹))
        ≤ (5 * Θ) * (20 * ((Fintype.card (CoordIndex2 κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * (sc.T ^ 2)⁻¹)) := by
          gcongr
      _ = 100 * Θ * ((Fintype.card (CoordIndex2 κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * (sc.T ^ 2)⁻¹) := by ring
      _ ≤ 1 / sc.T := he1
      _ ≤ 100 / sc.T := by gcongr; norm_num

private theorem residue_box_vanishing_weights_bound {factor4 : ℝ} {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {Θ : ℝ} {κ m : ℕ} {ϖ : ℝ≥0} {R : ℕ}
    {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] {a : ℕ → ℝ → ℝ≥0} (J : ∀ i, w.VanishingWeights sc (Q i) a)
    (B : SampleDomain → ResidueBox (κ := κ) Q) (hB : Uniform2 B)
    (hCf : ∀ (vectors : Fin 3 → w.A.M.F) (R₀ : ℕ) (hz : ∀ v, LocalModels.IsIntegerStep (vectors v) R₀), (∀ v, w.A.isFiniteBasic (vectors v)) →
      1 ≤ R₀ →
      w.d.D ((TransferCertificate.chartData three_injective vectors R₀ hz).supportFiltration.eval2 ((((1, 0) : ℤ × ℤ).1 : ℚ), (((1, 0) : ℤ × ℤ).2 : ℚ))) ≤
        ∑ v, w.d.D (vectors v) + factor4 * (R₀ : ℝ) ^ 2)
    (hConstant : 0 ≤ factor4) (hSquareSiteLeG : factor4 ≤ sc.G) (hΘ : 100 ≤ Θ) (hPowLeT4 : Θ ^ 40 ≤ sc.T) (hm : 1 ≤ m)
    (hMLe15 : (m : ℝ) ≤ Θ) (hN1 : (1 : ℝ) ≤ ((Fintype.card (CoordIndex2 κ m) + 1 : ℕ) : ℝ))
    (hNBound20 : ((Fintype.card (CoordIndex2 κ m) + 1 : ℕ) : ℝ) ≤ 3 * Θ ^ 2) (he : sc.e ≤ (sc.T ^ 2)⁻¹)
    (hΛ : sc.G ^ 14 ≤ sc.ω.Λ) (hTLeVarpi : sc.T ≤ ϖ) (hRLower2 : (ϖ : ℝ) * sc.G ^ 2 ≤ R) (hRLe18 : (R : ℝ) ≤ sc.G ^ 4) :
    w.PathApproximation ((combineNodes ϖ R fun v => placeModFamily (κ := κ) J v).Y B) (sc.G ^ 10) (sc.G ^ 10) (100 / sc.T) := by
  have hOneLeTheta10 : (1 : ℝ) ≤ Θ := by linarith
  have hTLeG : sc.T ≤ sc.G := sc.threshold_le_half
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos4 : 0 < sc.T := by linarith
  have hOneLeG5 : (1 : ℝ) ≤ sc.G := by linarith
  have hGPos8 : 0 < sc.G := by linarith
  have hHundredLeGSq : 100 ≤ sc.G ^ 2 := by nlinarith
  have he₀ : 0 < (sc.T ^ 2)⁻¹ := by positivity
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨hWeightBound8, hS2, hEntropyLe, hPowLeLambda, hESq, hLogTwo⟩ := parameter_bounds_of_pow_le (K := ((m : ℝ≥0) : ℝ)) hΘ hPowLeT4 hTLeG hN1 hNBound20
    (by simpa using hm1) (by simpa using hMLe15)
  have hK : (1 : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast hm
  have hfin := pathApproximation_vanishing_sum (σ := CoordIndex2 κ m) (q := fun α => Q α.2) (fun α => J α.2)
    (fun α => (m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) (m : ℝ≥0) hK (fun α => tsub_le_self) he₀ he hWeightBound8 (hPowLeLambda.trans hΛ)
  have hinf := pathApproximation_vanishing_sum (σ := CoordIndex2 κ m) (q := fun α => Q (Fin.rev α.2)) (fun α => J (Fin.rev α.2))
    (fun α => (m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) (m : ℝ≥0) hK (fun α => tsub_le_self) he₀ he hWeightBound8 (hPowLeLambda.trans hΛ)
  set N₁ : ℝ := ((Fintype.card (CoordIndex2 κ m) + 1 : ℕ) : ℝ) with hN₁
  set K₁ : ℝ := ((m : ℝ≥0) : ℝ) with hK₁
  set doubleScaledCount : ℝ := 2 * (N₁ * (K₁ * sc.G + 2)) with hNetDef
  set combinedScale : ℝ := N₁ * (K₁ * sc.G) + 2000 * N₁ * (N₁ * (K₁ * sc.G + 2)) *
    Real.log (2 * (N₁ * (K₁ * sc.G + 2)) / (K₁ * (sc.T ^ 2)⁻¹)) with hDCondition
  set op : ℝ := 20 * N₁ * (K₁ * (sc.T ^ 2)⁻¹) with hab2
  have hNodeInputs : ∀ v : IntegralProjectivePoint, TransferCertificate.HasUniformPathApproximation (placeModFamily (κ := κ) J v) doubleScaledCount combinedScale op := by
    intro v
    cases v with
    | none => exact TransferCertificate.pathApprox_comap (is_balanced_map_of_bijective revModVector_bijective) hinf
    | some b => exact TransferCertificate.pathApprox_comap (is_balanced_map_of_bijective (binomial_shear_bijective b)) hfin
  have hK0 : 0 ≤ K₁ := by positivity
  have hFirstParamNonneg : 0 ≤ doubleScaledCount := by positivity
  have hSecondParamNonneg : 0 ≤ combinedScale := by positivity
  have hOpNonneg : 0 ≤ op := by positivity
  have hz : ∀ i : Fin 3, TransferCertificate.HasUniformPathApproximation (StructuralData.smul (nodeWeight (nodeChoices i)) (placeModFamily (κ := κ) J (nodeChoices i)))
      (4 * doubleScaledCount) (4 * combinedScale) (4 * op) := by
    intro i X hX
    have h := pathApproximation_smul2 (hNodeInputs (nodeChoices i) X hX) (nodeWeight (nodeChoices i))
    have hCeilDivLeFour : ((nodeWeight (nodeChoices i) : ℝ≥0) : ℝ) ≤ 4 := by
      fin_cases i <;> simp [nodeWeight, nodeChoices] <;> norm_num
    exact Setup2.PathApproximation.mono w h (by gcongr) (by gcongr) (by gcongr)
  have hOneLeVarpiReal : (1 : ℝ) ≤ ϖ := by linarith
  have hOneLeVarpi : (1 : ℝ≥0) ≤ ϖ := by exact_mod_cast hOneLeVarpiReal
  have hVarpiPos : (0 : ℝ) < ϖ := by linarith
  have hFourOpLeInvT : 4 * op ≤ 1 / sc.T := by
    have hx : 0 ≤ N₁ * (K₁ * (sc.T ^ 2)⁻¹) := by positivity
    have e1 : 4 * op = 80 * (N₁ * (K₁ * (sc.T ^ 2)⁻¹)) := by rw [hab2]; ring
    have e2 : 100 * Θ * N₁ * (K₁ * (sc.T ^ 2)⁻¹) = (100 * Θ) * (N₁ * (K₁ * (sc.T ^ 2)⁻¹)) := by ring
    have h3 : 80 * (N₁ * (K₁ * (sc.T ^ 2)⁻¹)) ≤ (100 * Θ) * (N₁ * (K₁ * (sc.T ^ 2)⁻¹)) :=
      mul_le_mul_of_nonneg_right (by linarith) hx
    linarith
  have hOneDivTLeOne : 1 / sc.T ≤ 1 := by rw [div_le_one hTPos4]; linarith
  have hWeightedLeR : (ϖ : ℝ) * (4 * doubleScaledCount + 4 * op) + 4 ≤ R := by
    have h1 : 4 * doubleScaledCount + 4 * op + 4 ≤ sc.G ^ 2 := by
      have : 4 * doubleScaledCount = 8 * (N₁ * (K₁ * sc.G + 2)) := by rw [hNetDef]; ring
      linarith
    have h2 : (ϖ : ℝ) * (4 * doubleScaledCount + 4 * op + 4) ≤ ϖ * sc.G ^ 2 := mul_le_mul_of_nonneg_left h1 hVarpiPos.le
    have e : (ϖ : ℝ) * (4 * doubleScaledCount + 4 * op + 4) = ϖ * (4 * doubleScaledCount + 4 * op) + 4 * ϖ := by ring
    linarith
  obtain ⟨vectors, hzI, hZSpec, hDNe, -, hReduction⟩ := TransferCertificate.exists_saturated_approx_inputs (k := 3) (by norm_num) three_injective hOneLeVarpi
    (R₀ := R) (z := fun i => StructuralData.smul (nodeWeight (nodeChoices i)) (placeModFamily (κ := κ) J (nodeChoices i))) hz hWeightedLeR B hB
  have hCert : TransferCertificate.admissiblePoint (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by norm_num, fun v => by simp⟩
  have hA := hReduction (1, 0) hCert B hB
  have hAAtThree := pathApproximation_smul2 hA 3
  have hR1 : 1 ≤ R := by
    have : (1 : ℝ) ≤ R := le_trans (one_le_mul_of_one_le_of_one_le hOneLeVarpiReal (by linarith)) hRLower2
    exact_mod_cast this
  have hCfAtR := hCf vectors R hzI hZSpec hR1
  have hCoeThree : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  refine Setup2.PathApproximation.mono w hAAtThree ?_ ?_ ?_
  · have h1 : (R : ℝ) / ϖ ≤ R := div_le_self (by positivity) hOneLeVarpiReal
    have h2 : (5 : ℝ) / ϖ ≤ 5 := div_le_self (by norm_num) hOneLeVarpiReal
    have h4 : 100 * sc.G ^ 4 ≤ sc.G * sc.G ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h5 : sc.G ^ 5 ≤ sc.G ^ 10 := pow_le_pow_right₀ hOneLeG5 (by norm_num)
    have hGFifthEq : sc.G ^ 5 = sc.G * sc.G ^ 4 := by ring
    have hG4One : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ hOneLeG5
    rw [hCoeThree]
    linarith
  · have hsum : ∑ v, w.d.D (vectors v) ≤ 3 * (ϖ * (4 * combinedScale)) := by
      rw [Fin.sum_univ_three]
      linarith [hDNe 0, hDNe 1, hDNe 2]
    have hRNonneg : (0 : ℝ) ≤ R := by positivity
    have hScaledRSqLeGNinth : factor4 * (R : ℝ) ^ 2 ≤ sc.G ^ 9 := by
      have hRSqLeGEighth : (R : ℝ) ^ 2 ≤ sc.G ^ 8 := by
        calc (R : ℝ) ^ 2 ≤ (sc.G ^ 4) ^ 2 := pow_le_pow_left₀ hRNonneg hRLe18 2
          _ = sc.G ^ 8 := by ring
      calc factor4 * (R : ℝ) ^ 2 ≤ sc.G * sc.G ^ 8 := mul_le_mul hSquareSiteLeG hRSqLeGEighth (by positivity) hGPos8.le
        _ = sc.G ^ 9 := by ring
    have e : ((3 : ℝ≥0) : ℝ) * (w.d.D ((TransferCertificate.chartData three_injective vectors R hzI).supportFiltration.eval2
        ((((1, 0) : ℤ × ℤ).1 : ℚ), (((1, 0) : ℤ × ℤ).2 : ℚ))) / (((3 : ℕ) : ℝ) * ϖ)) =
        w.d.D ((TransferCertificate.chartData three_injective vectors R hzI).supportFiltration.eval2
        ((((1, 0) : ℤ × ℤ).1 : ℚ), (((1, 0) : ℤ × ℤ).2 : ℚ))) / ϖ := by
      rw [hCoeThree]
      push_cast
      field_simp
    rw [e, div_le_iff₀ hVarpiPos]
    have a1 : (ϖ : ℝ) * (4 * combinedScale) ≤ ϖ * (4 * sc.G ^ 8) := mul_le_mul_of_nonneg_left (by linarith) hVarpiPos.le
    have a2 : sc.G ^ 9 ≤ ϖ * sc.G ^ 9 := le_mul_of_one_le_left (by positivity) hOneLeVarpiReal
    have a3 : 12 * sc.G ^ 8 + sc.G ^ 9 ≤ sc.G ^ 10 := by
      have hHundredMulGEighthLe : 100 * sc.G ^ 8 ≤ sc.G * sc.G ^ 8 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hHundredMulGNinthLe : 100 * sc.G ^ 9 ≤ sc.G * sc.G ^ 9 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hGNinthEq : sc.G ^ 9 = sc.G * sc.G ^ 8 := by ring
      have hGTenthEq : sc.G ^ 10 = sc.G * sc.G ^ 9 := by ring
      have hGEighthNonneg : 0 ≤ sc.G ^ 8 := by positivity
      linarith
    have hVarpiMulSumLe : (ϖ : ℝ) * (12 * sc.G ^ 8 + sc.G ^ 9) ≤ ϖ * sc.G ^ 10 := mul_le_mul_of_nonneg_left a3 hVarpiPos.le
    have e2 : 3 * ((ϖ : ℝ) * (4 * sc.G ^ 8)) + ϖ * sc.G ^ 9 = ϖ * (12 * sc.G ^ 8 + sc.G ^ 9) := by ring
    have hGTenthMulVarpi : sc.G ^ 10 * (ϖ : ℝ) = ϖ * sc.G ^ 10 := by ring
    linarith
  · have h1 : (10 : ℝ) / ϖ ≤ 10 / sc.T := div_le_div_of_nonneg_left (by norm_num) hTPos4 hTLeVarpi
    have h2 : 3 * (1 / sc.T + 10 / sc.T) = 33 / sc.T := by ring
    have h3 : 33 / sc.T ≤ 100 / sc.T := div_le_div_of_nonneg_right (by norm_num) hTPos4.le
    rw [hCoeThree]
    linarith

theorem exists_truncated_dominated_filter : ∃ c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (ϖ : ℝ≥0) (R : ℕ), sc.T ≤ ϖ → (ϖ : ℝ) ≤ g.β * sc.T → (ϖ : ℝ) * sc.G ^ 2 ≤ R →
      (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], isModuliDominated ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (J : ∀ i, w.VanishingWeights sc (Q i) a) (B : SampleDomain → ResidueBox (κ := κ) Q), Uniform2 B →
      w.PathApproximation ((combineNodes ϖ R fun v => placeModFamily (κ := κ) J v).Y B) (sc.G ^ 10) (sc.G ^ 10) (100 / sc.T) ∧
      w.PathApproximation ((StructuralData.smul ((5 * m : ℕ) : ℝ≥0)
        (StructuralData.stack fun α : CoordIndex2 κ m => (J α.2).toRationalApproximantFamily.toStructuralData)).Y B) (sc.G ^ 10) (sc.G ^ 10) (100 / sc.T) := by
  obtain ⟨factor4, hConstant, hCf⟩ := exists_triple_quad_bound
  refine ⟨40 + ⌈factor4⌉₊, ?_⟩
  intro w sc g hScaleBound Θ hΘ hThetaLeT κ m hm hMLe15 hKappaLe ϖ R hTLeVarpi hVarpiBound hRLower2 hRLe18 Q _ hQ hLogTheta a J B hB
  have hOneLeTheta10 : (1 : ℝ) ≤ Θ := by linarith
  have hPowLeT4 : Θ ^ 40 ≤ sc.T := (pow_le_pow_right₀ hOneLeTheta10 (by omega)).trans hThetaLeT
  have hTLeG : sc.T ≤ sc.G := sc.threshold_le_half
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos4 : 0 < sc.T := by linarith
  have hOneLeG5 : (1 : ℝ) ≤ sc.G := by linarith
  have hGPos8 : 0 < sc.G := by linarith
  have hThetaLeG2 : Θ ≤ sc.G := by
    have : Θ ≤ Θ ^ 40 := le_self_pow₀ hOneLeTheta10 (by norm_num)
    linarith
  have hSquareSiteLeG : factor4 ≤ sc.G := by
    have h1 : factor4 ≤ ((40 + ⌈factor4⌉₊ : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil factor4]
    have h2 : ((40 + ⌈factor4⌉₊ : ℕ) : ℝ) ≤ (100 : ℝ) ^ (40 + ⌈factor4⌉₊) := by
      exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 100) : 40 + ⌈factor4⌉₊ < 100 ^ (40 + ⌈factor4⌉₊)).le
    have h3 : (100 : ℝ) ^ (40 + ⌈factor4⌉₊) ≤ Θ ^ (40 + ⌈factor4⌉₊) := pow_le_pow_left₀ (by norm_num) hΘ _
    linarith
  have he : sc.e ≤ (sc.T ^ 2)⁻¹ := by
    have h1 := hScaleBound.width_params_exist.1.1
    have h2 : sc.T ^ 2 ≤ sc.T ^ (40 + ⌈factor4⌉₊) := pow_le_pow_right₀ (by linarith) (by omega)
    exact h1.trans (inv_anti₀ (by positivity) h2)
  have he₀ : 0 < (sc.T ^ 2)⁻¹ := by positivity
  have hΛ : sc.G ^ 14 ≤ sc.ω.Λ := (pow_le_pow_right₀ hOneLeG5 (by omega)).trans hScaleBound.lambdaLe
  have hcard : ((Fintype.card (CoordIndex2 κ m) + 1 : ℕ) : ℝ) = κ * (m + 1) + 1 := by
    simp [CoordIndex2, Fintype.card_prod, Fintype.card_fin]
  have hN1 : (1 : ℝ) ≤ ((Fintype.card (CoordIndex2 κ m) + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_left 1 _
  have hNBound20 : ((Fintype.card (CoordIndex2 κ m) + 1 : ℕ) : ℝ) ≤ 3 * Θ ^ 2 := by
    rw [hcard]
    have hKappaNonneg : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    nlinarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hNondegenerate12 : ∀ α, Uniform2 (fun o => B o α) := ZeroEstimates.nondegenerate_component3 (X := fun α o => B o α) hB
  exact ⟨residue_box_vanishing_weights_bound J B hB (hCf w) hConstant hSquareSiteLeG hΘ hPowLeT4 hm hMLe15 hN1 hNBound20 he hΛ hTLeVarpi hRLower2 hRLe18,
    truncation_aux_bound J B hB hΘ hPowLeT4 hMLe15 hN1 hNBound20 he hΛ⟩

end ZetaTheory.Filter.UniformProfileFilter
