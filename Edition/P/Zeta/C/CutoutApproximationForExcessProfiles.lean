/- Reading edition
Combines a scalar squared distance estimate with modulus separation and cell approximation
hypotheses to approximate the excess profile family by a threshold cutout.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.D.DistanceViaEnergyDiscrepancy
public import P.ZeroEstimates.S.ScalingParameterInequalities
public import P.Zeta.E.EnergyOfMinTruncation
public import P.Zeta.C.CutResidualEnergySplit
public import P.Zeta.S.SmallnessOfCutFamilies

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling}

theorem sq_distance_le_fourth_tolerance_sq {T g v s p : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hg : g ≤ T ^ (1 / 1000 : ℝ))
    (hs : |s ^ 2 - g| ≤ 1 / T) (hNz2 : 0 ≤ v)
    (hWitness : v ≤ √g + √(2 / T + (T ^ (-((1 / 3 : ℝ) ^ 2))) ^ 2 / 50) + T ^ (-(1 / 20 : ℝ)))
    (hp : g - T ^ (-((1 / 3 : ℝ) ^ 2)) ≤ p) :
    v ^ 2 + s ^ 2 - 2 * p ≤ (T ^ (-((1 / 3 : ℝ) ^ 4))) ^ 2 := by
  have hNineteenPowLeT : (19 : ℝ) ^ (100 : ℕ) ≤ T :=
    ((show (19 : ℝ) ^ (100 : ℕ) ≤ 10 ^ (200 : ℕ) by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans hT
  have hOneLeT : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  clear hT
  have hTPos : (0 : ℝ) < T := lt_of_lt_of_le one_pos hOneLeT
  have hNineteenLeTRpow : (19 : ℝ) ≤ T ^ (1 / 100 : ℝ) := by
    have h : ((19 : ℝ) ^ (100 : ℕ)) ^ (1 / 100 : ℝ) ≤ T ^ (1 / 100 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hNineteenPowLeT (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h
    norm_num at h
    exact h
  clear hNineteenPowLeT
  set t := T ^ (-(1 / 20 : ℝ)) with ht
  set P := T ^ (1 / 2000 : ℝ) with hP
  set e := T ^ (-((1 / 3 : ℝ) ^ 2)) with he
  have htNonneg : 0 ≤ t := by positivity
  have hP1 : 1 ≤ P := Real.one_le_rpow hOneLeT (by norm_num)
  have he0 : 0 ≤ e := by positivity
  have het : e ≤ t := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have htLeOne : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hOneLeT (by norm_num)
  have hinv : 1 / T ≤ t ^ 2 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have htSqLeT : t ^ 2 ≤ t := by nlinarith
  have hSqrtLeTwoT : √(2 / T + e ^ 2 / 50) ≤ 2 * t := by
    rw [Real.sqrt_le_left (by positivity)]
    have h2 : 2 / T = 2 * (1 / T) := by ring
    have heSqLeTSq : e ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ he0 het 2
    nlinarith
  have hsg : √g ≤ P := by
    refine (Real.sqrt_le_sqrt hg).trans (le_of_eq ?_)
    rw [hP, Real.sqrt_eq_rpow, ← Real.rpow_mul hTPos.le]
    norm_num
  have habs := abs_le.mp hs
  have hOneDivTPos : 0 < 1 / T := one_div_pos.mpr hTPos
  have hgg : √g ^ 2 ≤ g + 1 / T := by
    by_cases hStepAux5 : 0 ≤ g
    · rw [Real.sq_sqrt hStepAux5]
      linarith
    · rw [Real.sqrt_eq_zero'.mpr (by linarith)]
      nlinarith [sq_nonneg s]
  have hv' : v ≤ √g + 3 * t := by linarith
  have h1 : v ^ 2 ≤ √g ^ 2 + 6 * (√g * t) + 9 * t ^ 2 := by
    calc v ^ 2 ≤ (√g + 3 * t) ^ 2 := pow_le_pow_left₀ hNz2 hv' 2
      _ = √g ^ 2 + 6 * (√g * t) + 9 * t ^ 2 := by ring
  have h2 : √g * t ≤ P * t := mul_le_mul_of_nonneg_right hsg htNonneg
  have h3 : t ≤ P * t := le_mul_of_one_le_left htNonneg hP1
  have hsum : v ^ 2 + s ^ 2 - 2 * p ≤ 19 * (P * t) := by linarith
  have hPtNonneg : 0 ≤ P * t := by positivity
  have hfin : T ^ (1 / 100 : ℝ) * (P * t) ≤ (T ^ (-((1 / 3 : ℝ) ^ 4))) ^ 2 := by
    rw [hP, ht, ← Real.rpow_add hTPos, ← Real.rpow_add hTPos, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  nlinarith

theorem controlled_approx_cutout_excess : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {q q' Q : ℕ} [NeZero q] [NeZero q'] [NeZero Q]
    {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}, isAdmissible2 sc → θ ≤ 1 → q' ∣ q → (q' : ℝ) * sc.T ^ c ≤ q →
    (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (w.VanishingWeights sc Q a) → Nonempty (w.VanishingWeights sc Q fun m μ => min (a m μ) θ) →
    Nonempty (w.VanishingWeights sc Q fun m μ => a m μ - θ) →
    (∃ ζ' : CellStableFamily w sc q' (fun m μ => min (a m μ) θ), CellApproximationBounds ζ') →
    ∀ {Q₂ : ℕ} [NeZero Q₂], (Q : ℝ) * sc.T ^ 10 ≤ Q₂ → Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (w.VanishingWeights sc Q₂ a) → Nonempty (w.VanishingWeights sc Q₂ fun m μ => min (a m μ) θ) →
    Nonempty (w.VanishingWeights sc Q ((1 / 2 : ℝ≥0) • (a + fun m μ => min (a m μ) θ))) →
    (∃ averagedWeights : CellStableFamily w sc q ((1 / 2 : ℝ≥0) • (a + fun m μ => min (a m μ) θ)), CellApproximationBounds averagedWeights) →
    ∀ {ζ : CellStableFamily w sc q a} {auxFamily : CellStableFamily w sc q fun m μ => min (a m μ) θ}
      {upperFamily : CellStableFamily w sc q fun m μ => a m μ - θ}, CellApproximationBounds ζ → CellApproximationBounds auxFamily → CellApproximationBounds upperFamily →
    ControlledApprox (cutOutInWeight θ ζ.toStructuralData) upperFamily.toStructuralData (lowDigitSum sc 4) := by
  obtain ⟨c, hc⟩ := CutResidualEnergy.exists_exponent_cut_norm_small
  refine ⟨c, ?_⟩
  rintro w sc q q' Q _ _ _ a θ hT hθ hdvd hq' hQ hLogQ ⟨thetaTorsionRealization⟩ ⟨gate⟩ ⟨hQApprox⟩ hζ' Q₂ _ hQ₂ hLogQTwoLe ⟨hQAux10⟩ ⟨hScaledApprox⟩ ⟨hQTwoApprox⟩
    ⟨averagedWeights, hMatrixSpec10⟩ ζ auxFamily upperFamily hζ hZetaSpec11 hRangeAux3
  intro X hX
  have hMinApprox := hc (b := fun m μ => min (a m μ) θ) hT hθ (fun m μ => min_le_right _ _) hdvd hq' hQ hLogQ hQ₂
    hLogQTwoLe ⟨gate⟩ ⟨hScaledApprox⟩ hζ' hZetaSpec11 X hX
  have hAuxFamilySpec := CutResidualEnergy.gram_cut_residual_lower hT hθ hQ hLogQ hQ₂ hLogQTwoLe thetaTorsionRealization hQApprox hQAux10 hζ hRangeAux3 hX
  have hControlledApprox : ControlledApprox ζ.toStructuralData auxFamily.toStructuralData
      (√(energyDistanceSq2 sc.n a fun m μ => min (a m μ) θ) + √(2 / sc.T + lowDigitSum sc 2 ^ 2 / 50)) :=
    fun Y hY => dist_approximants_le_sqrt_energy hQ hLogQ hT thetaTorsionRealization gate hQTwoApprox hMatrixSpec10 hζ hZetaSpec11 hY
  rw [CutResidualEnergy.energy_min_eq_residual_energy thetaTorsionRealization θ] at hControlledApprox
  have hZeroSetApprox := ControlledApprox.cutOutInWeight θ hControlledApprox X hX
  have hWitness : norm2 ((cutOutInWeight θ ζ.toStructuralData).Y X) ≤ √(crossEnergy sc.n (fun m μ => a m μ - θ) fun m μ => a m μ - θ) +
      √(2 / sc.T + lowDigitSum sc 2 ^ 2 / 50) + sc.T ^ (-(1 / 20 : ℝ)) := by
    have hNormLeDistAdd : norm2 ((cutOutInWeight θ ζ.toStructuralData).Y X) ≤ dist ((cutOutInWeight θ ζ.toStructuralData).Y X) ((cutOutInWeight θ auxFamily.toStructuralData).Y X) +
        norm2 ((cutOutInWeight θ auxFamily.toStructuralData).Y X) := dist_triangle _ _ _
    linarith
  have hg : crossEnergy sc.n (fun m μ => a m μ - θ) (fun m μ => a m μ - θ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hOneLeY : 1 ≤ sc.Y := by linarith [sc.seven_le_Y]
    have hs : ∀ m μ, (fun m μ => a m μ - θ) m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h =>
      ⟨(hQApprox.supp m μ h).1, lt_of_lt_of_le (hQApprox.supp m μ h).2 sc.lo_le_Y⟩
    exact (crossEnergy_le_log_Y hQApprox.toBoundedStep.1 hQApprox.le_one hOneLeY hs).trans hT.2.1
  have hsq := sq_distance_le_fourth_tolerance_sq hT.1 hg (hRangeAux3.norm_sq_eq_weighted_step_sum X hX) (normOf_nonneg _) hWitness hAuxFamilySpec
  have hd : dist ((cutOutInWeight θ ζ.toStructuralData).Y X) (upperFamily.Y X) ^ 2 ≤ lowDigitSum sc 4 ^ 2 := by
    rw [dist_sq_eq_norm_sq_sub_inner]
    exact hsq
  have hDistNonneg := dist_nonneg (x := (cutOutInWeight θ ζ.toStructuralData).Y X) (y := upperFamily.Y X)
  have he0 : 0 ≤ lowDigitSum sc 4 := Real.rpow_nonneg (le_trans (by positivity) hT.1) _
  nlinarith

end ZetaTheory.PrimePowerApproximation
