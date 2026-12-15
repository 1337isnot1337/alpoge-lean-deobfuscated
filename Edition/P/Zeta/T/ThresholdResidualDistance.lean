/- Reading edition
Computes the cross energy between min(a, θ) and the residual and shows that the two
weights sum to a. Approximates Gram pairings by cross energy and combines these into a
squared distance bound for residual families.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.R.RegularGramCrossEnergy
public import P.Auxiliary.C.ConeMetricInnerProductLemmas
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements
public import P.PrimeCoordinates.S.ScaleBudgetsAndStabilizerApproximation
public import P.PrimeCoordinates.R.RenamingGroupStabilizerProjections
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.Auxiliary.F.FiniteRangeFiltrationIntegrals
public import P.Auxiliary.J.JointMeasureTranslationAndIndicators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation.ProductInterpolation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
  {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

private theorem crossEnergy_min_residual_eq (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (θ : ℝ≥0) :
    crossEnergy n (fun m μ => min (a m μ) θ) (fun m μ => a m μ - θ) =
      θ * totalWeight5 n (fun m μ => a m μ - θ) := by
  unfold crossEnergy totalWeight5
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← MeasureTheory.integral_const_mul]
  congr 1
  funext μ
  dsimp only
  rcases le_total (a m μ) θ with h | h
  · rw [tsub_eq_zero_of_le h]
    simp
  · rw [min_eq_right h]
    ring

private theorem min_add_residual_eq (a : ℕ → ℝ → ℝ≥0) (θ : ℝ≥0) :
    (fun m μ => min (a m μ) θ) + (fun m μ => a m μ - θ) = a := by
  funext m μ
  simp only [Pi.add_apply]
  rcases le_total (a m μ) θ with h | h
  · rw [tsub_eq_zero_of_le h, min_eq_left h, add_zero]
  · rw [min_eq_right h, add_tsub_cancel_of_le h]

private theorem gram_approx_crossEnergy {Q : ℕ} [NeZero Q] {a b c : ℕ → ℝ → ℝ≥0} (habc : a + b = c)
    (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hLogQBound4 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : isAdmissible2 sc)
    (ballData : w.VanishingWeights sc Q a) (hVanishingB : w.VanishingWeights sc Q b) (hHalfCVanish : w.VanishingWeights sc Q ((1 / 2 : ℝ≥0) • c))
    {zeta6 : CellStableFamily w sc q ((1 / 2 : ℝ≥0) • c)} (hHalfApprox : CellApproximationBounds zeta6) {ζ : CellStableFamily w sc q a} {ζ' : CellStableFamily w sc q b}
    (hζ : CellApproximationBounds ζ) (hζ' : CellApproximationBounds ζ') {X : SampleDomain → ZMod q} (hX : Uniform2 X) :
    |pairing2 (ζ.Y X) (ζ'.Y X) - crossEnergy sc.n a b| ≤ lowDigitSum sc 2 ^ 2 / 100 := by
  subst habc
  exact ZetaTheory.PrimePowerApproximation.gram_regular_near_crossEnergy hQ hLogQBound4 hT ballData hVanishingB hHalfCVanish hHalfApprox hζ hζ' hX

private theorem error_le_rpow_mul_low_digit_sum (hT : isAdmissible2 sc) :
    6 * (1 / sc.T) + lowDigitSum sc 2 ^ 2 / 50 ≤ sc.T ^ (1 / 100 : ℝ) * lowDigitSum sc 2 := by
  have hTenPowFourLeT : (10 : ℝ) ^ 4 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  norm_num at hTenPowFourLeT
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hTenPowFourLeT
  have hTPos : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos hOneLeT5
  set x := sc.T ^ (1 / 9 : ℝ) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos hTPos _
  have hXPowNineEqT : x ^ 9 = sc.T := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
    norm_num
  have hE : lowDigitSum sc 2 = x⁻¹ := by
    unfold lowDigitSum
    rw [hx, ← Real.rpow_neg hTPos.le]
    norm_num
  have hx2 : 2 ≤ x := by
    by_contra h
    push Not at h
    have hNinthPowLt := pow_lt_pow_left₀ h hx0.le (by norm_num : (9 : ℕ) ≠ 0)
    rw [hXPowNineEqT] at hNinthPowLt
    norm_num at hNinthPowLt
    linarith
  have hXPowEightGeTwoFiveSix : (256 : ℝ) ≤ x ^ 8 := by
    have := pow_le_pow_left₀ (by norm_num) hx2 8
    norm_num at this
    linarith
  have hHundredXLeXPowNine : 100 * x ≤ x ^ 9 := by
    have : x ^ 9 = x * x ^ 8 := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left hXPowEightGeTwoFiveSix hx0.le]
  have hInvTLeInvXDivHundred : 1 / sc.T ≤ x⁻¹ / 100 := by
    rw [← hXPowNineEqT, div_le_div_iff₀ (by positivity) (by norm_num), inv_mul_eq_div, one_mul,
      le_div_iff₀ hx0]
    linarith
  have hInvXLeOne : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hInvXNonneg : 0 ≤ x⁻¹ := inv_nonneg.2 hx0.le
  have hsq : x⁻¹ ^ 2 ≤ x⁻¹ := by nlinarith
  have hTRpowGeOne : 1 ≤ sc.T ^ (1 / 100 : ℝ) := Real.one_le_rpow hOneLeT5 (by norm_num)
  rw [hE]
  nlinarith

theorem dist_sq_residual_threshold_le (hθ : sc.T⁻¹ ≤ θ) (hThetaLeOne : θ ≤ 1) (hT : isAdmissible2 sc) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hLogQBound4 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q)
    (hAVanish : w.VanishingWeights sc Q a) (hMinVanish : w.VanishingWeights sc Q (fun m μ => min (a m μ) θ)) (hSubVanish : w.VanishingWeights sc Q (fun m μ => a m μ - θ))
    (hVanishingHalf : w.VanishingWeights sc Q ((1 / 2 : ℝ≥0) • a)) (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂)
    (hLogQTwoLe : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ)) (hMinVanishQTwo : w.VanishingWeights sc Q₂ (fun m μ => min (a m μ) θ))
    {hLower7 : CellStableFamily w sc q (fun m μ => min (a m μ) θ)} {residualFamily : CellStableFamily w sc q (fun m μ => a m μ - θ)} {upperFamily : CellStableFamily w sc q' (fun m μ => a m μ - θ)}
    {hFamilyLeft : CellStableFamily w sc q ((1 / 2 : ℝ≥0) • a)} (hLowerApprox2 : CellApproximationBounds hLower7) (hResidualFamily : CellApproximationBounds residualFamily) (hRangeAux3 : CellApproximationBounds upperFamily)
    (hFamilyBound4 : CellApproximationBounds hFamilyLeft) {Z : SampleDomain → ZMod q} {X' : SampleDomain → ZMod q'} (hIndep : Uniform2 fun o => (Z o, X' o)) :
    dist (hLower7.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ θ • partitionValue w.A.toEquivariantModel X') (residualFamily.Y (fun o => Z o + ((X' o).val : ZMod q))) ^ 2 ≤
      dist (hLower7.Y Z ⊞₂ θ • partitionValue w.A.toEquivariantModel X') (upperFamily.Y X') ^ 2 + sc.T ^ (1 / 100 : ℝ) * lowDigitSum sc 2 := by
  set W := w.A.toEquivariantModel with hW
  set D : SampleDomain → ZMod q := fun o => Z o + ((X' o).val : ZMod q) with hD
  have hZNondegenerate : Uniform2 Z := Locality.nondegenerate_fst_of_pair hIndep
  have hX' : Uniform2 X' := Locality.nondegenerate_snd_of_pair hIndep
  have hZIndepXPrime : Indep Z X' := ((nondegenerate_pair_iff).1 hIndep).2.2
  have hShiftedIndepSpec := Indep.shearMatrix hZNondegenerate hZIndepXPrime fun x : ZMod q' => Equiv.addRight ((x.val : ℕ) : ZMod q)
  have hDNondegenerate : Uniform2 D := hShiftedIndepSpec.1
  have hDX : Indep D X' := hShiftedIndepSpec.2
  have hScaledFixedByXPrime : Invariant2 X' (θ • partitionValue W X') := EquivariantPartitions.fixed_smul (partitionElement_fixedByStabilizer hX'.1) θ
  have hYFixedByD : Invariant2 D (hLower7.Y D) := hLower7.fix D hDNondegenerate
  have hOtherFixedD : Invariant2 D (residualFamily.Y D) := residualFamily.fix D hDNondegenerate
  have hLowerFixedZ : Invariant2 Z (hLower7.Y Z) := hLower7.fix Z hZNondegenerate
  have hUpperFixedX : Invariant2 X' (upperFamily.Y X') := upperFamily.fix X' hX'
  have nN : ∀ y : w.A.M.F, y.mean2 = 0 → InFixedPolar y := fun y h => polar_of_firstMoment_eq_zero h
  have hLowerMeanD := hLower7.mean D hDNondegenerate
  have hOtherMeanD := residualFamily.mean D hDNondegenerate
  have hLowerMeanZ := hLower7.mean Z hZNondegenerate
  have hLowerPolarD := nN _ hLowerMeanD
  have index_inr_definable := nN _ hOtherMeanD
  have hLowerPolarZ := nN _ hLowerMeanZ
  have i0 : InFixedPolar (0 : w.A.M.F) := nN _ (by rw [Filtration2.first_moment_eq_zero2])
  have hBoxPolarD : InFixedPolar (hLower7.Y D ⊞₂ residualFamily.Y D) := nN _ (by rw [Filtration2.degree_box, hLowerMeanD, hOtherMeanD]; ring)
  have hBoxZeroPolarD : InFixedPolar (hLower7.Y D ⊞₂ 0) := by rw [box_zero]; exact hLowerPolarD
  have hBoxZeroPolarZ : InFixedPolar (hLower7.Y Z ⊞₂ 0) := by rw [box_zero]; exact hLowerPolarZ
  have hDXProductFormula := (indep_product_formulas (W := W) hDX hLowerPolarD index_inr_definable hBoxPolarD hYFixedByD hOtherFixedD hScaledFixedByXPrime (ImportedChain.fixedByStabilizer_zero X')).2.1
  have N2 := (indep_product_formulas (W := W) hDX hLowerPolarD i0 hBoxZeroPolarD hYFixedByD (ImportedChain.fixedByStabilizer_zero D) (ImportedChain.fixedByStabilizer_zero X') hScaledFixedByXPrime).2.1
  have hZXMiddleFormula := (indep_product_formulas (W := W) hZIndepXPrime hLowerPolarZ i0 hBoxZeroPolarZ hLowerFixedZ (ImportedChain.fixedByStabilizer_zero Z) hScaledFixedByXPrime hUpperFixedX).2.1
  have hZXLastFormula := (indep_product_formulas (W := W) hZIndepXPrime hLowerPolarZ i0 hBoxZeroPolarZ hLowerFixedZ (ImportedChain.fixedByStabilizer_zero Z) (ImportedChain.fixedByStabilizer_zero X') hScaledFixedByXPrime).2.1
  simp only [box_zero, zero_box, gram_zero_left4, inner_zero_right2, add_zero, zero_add] at hDXProductFormula N2 hZXMiddleFormula hZXLastFormula
  have dotProduct_mul_transpose_self := hLowerApprox2.norm_sq_eq_weighted_step_sum D hDNondegenerate
  have hNormSqZ := hLowerApprox2.norm_sq_eq_weighted_step_sum Z hZNondegenerate
  have hNormSqD := hResidualFamily.norm_sq_eq_weighted_step_sum D hDNondegenerate
  have hNormSqX := hRangeAux3.norm_sq_eq_weighted_step_sum X' hX'
  have hpa := hRangeAux3.hGramClose X' hX'
  have hCombinedEstimate := gram_approx_crossEnergy (min_add_residual_eq a θ) hQ hLogQBound4 hT hMinVanish hSubVanish hVanishingHalf hFamilyBound4 hLowerApprox2 hResidualFamily hDNondegenerate
  have hg := crossEnergy_min_residual_eq sc.n a θ
  have hGramSmulComm : pairing2 (θ • partitionValue W X') (upperFamily.Y X') = θ * pairing2 (upperFamily.Y X') (partitionValue W X') := by
    rw [inner_smul_left2, inner_comm (partitionValue W X')]
  have du := dist_sq_eq_norm_sq_sub_inner (hLower7.Y D ⊞₂ θ • partitionValue W X') (residualFamily.Y D)
  have hPairingAdd := dist_sq_eq_norm_sq_sub_inner (hLower7.Y Z ⊞₂ θ • partitionValue W X') (upperFamily.Y X')
  have nu := normOf_box_sq (hLower7.Y D) (θ • partitionValue W X')
  have hSumBound := normOf_box_sq (hLower7.Y Z) (θ • partitionValue W X')
  have hs := error_le_rpow_mul_low_digit_sum hT
  have hThetaLeOne2 : (θ : ℝ) ≤ 1 := by exact_mod_cast hThetaLeOne
  have hThetaNonneg : (0 : ℝ) ≤ θ := θ.2
  rw [abs_le] at dotProduct_mul_transpose_self hNormSqZ hNormSqD hNormSqX hpa hCombinedEstimate
  have hOneLeT5 : (0 : ℝ) ≤ 1 / sc.T := by
    have : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT.1
    positivity
  have hThetaInvTLe : (θ : ℝ) * (1 / sc.T) ≤ 1 / sc.T := mul_le_of_le_one_left hOneLeT5 hThetaLeOne2
  have hThetaGramLe : (θ : ℝ) * pairing2 (upperFamily.Y X') (partitionValue W X') ≤
      θ * totalWeight5 sc.n (fun m μ => a m μ - θ) + θ * (1 / sc.T) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [hpa.2]) hThetaNonneg
  rw [du, hPairingAdd, nu, hSumBound, hDXProductFormula, hZXMiddleFormula, N2, hZXLastFormula, hGramSmulComm]
  rw [hg] at hCombinedEstimate
  linarith only [dotProduct_mul_transpose_self.1, dotProduct_mul_transpose_self.2, hNormSqZ.1, hNormSqZ.2, hNormSqD.1, hNormSqD.2, hNormSqX.1, hNormSqX.2, hCombinedEstimate.1, hCombinedEstimate.2, hThetaGramLe, hThetaInvTLe, hs, hOneLeT5]

end ZetaTheory.PrimePowerApproximation.ProductInterpolation
