/- Reading edition
Proves integrability of bounded supported weights divided by μ and splits cross energy
against the residual (a−θ)⁺. Gives a scale inequality and a lower bound for the Gram
pairing of the cut family with residual approximants.
-/

module
public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.P.PointwiseWeightOrdering
public import P.Zeta.G.GramLowerBoundsFromShiftData
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.ZeroEstimates.S.ScalingParameterInequalities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation.CutResidualEnergy

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling}

private theorem integrableOn_div_of_bounded_support {f : ℝ → ℝ} (hf : Measurable f) (h0 : ∀ μ, 0 ≤ f μ)
    (h1 : ∀ μ, f μ ≤ 1) {Y : ℝ} (hs : ∀ μ, f μ ≠ 0 → 1 < μ ∧ μ < Y) :
    IntegrableOn (fun μ => f μ / μ) (Set.Ioi 0) := by
  have hg : Integrable ((Set.Ioo (1 : ℝ) Y).indicator fun μ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
    refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioo).restrict
    exact ((continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc (1 : ℝ) Y) =>
      (ne_of_gt (by linarith [hμ.1]))).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  refine Integrable.mono' hg (hf.div measurable_id).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
  have hμ0 : (0 : ℝ) < μ := hμ
  by_cases h : f μ = 0
  · simp only [h, zero_div, norm_zero]
    exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (le_of_lt (zero_lt_one.trans hx.1))) μ
  · rw [Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) Y from hs μ h), Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (h0 μ) hμ0.le), div_eq_mul_inv]
    calc f μ * μ⁻¹ ≤ 1 * μ⁻¹ := by gcongr; exact h1 μ
      _ = μ⁻¹ := one_mul _

private theorem crossEnergy_residual_split (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (θ : ℝ≥0)
    (hi1 : ∀ m, IntegrableOn (fun μ => ((a m μ - θ : ℝ≥0) : ℝ) * (a m μ - θ : ℝ≥0) / μ) (Set.Ioi 0))
    (hIntegrable20 : ∀ m, IntegrableOn (fun μ => ((a m μ - θ : ℝ≥0) : ℝ) / μ) (Set.Ioi 0)) :
    crossEnergy n a (fun m μ => a m μ - θ) =
      crossEnergy n (fun m μ => a m μ - θ) (fun m μ => a m μ - θ) + θ * totalWeight5 n (fun m μ => a m μ - θ) := by
  unfold crossEnergy totalWeight5
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul, ← integral_add (hi1 m) ((hIntegrable20 m).const_mul _)]
  refine setIntegral_congr_fun measurableSet_Ioi fun μ _ => ?_
  rcases le_total θ (a m μ) with h | h
  · simp only [NNReal.coe_sub h]
    ring
  · simp only [tsub_eq_zero_of_le h, NNReal.coe_zero]
    ring

private theorem level_sum_le_next_level {T N θ : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hN : N ≤ T ^ (1 / 2000 : ℝ))
    (hThetaNonneg16 : 0 ≤ θ) (hθ : θ ≤ 1) :
    T ^ (-((1 / 3 : ℝ) ^ 1)) + 10 * T ^ (-((1 / 3 : ℝ) ^ 1)) * N + θ * (1 / T) ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) := by
  have hOneLeT5 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hTPos4 : (0 : ℝ) < T := lt_of_lt_of_le one_pos hOneLeT5
  set s := T ^ (-(1 / 3 : ℝ) + 1 / 2000) with hs
  have hs0 : 0 ≤ s := by positivity
  have he1 : T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ s := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  have he0 : 0 ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by positivity
  have heN : T ^ (-((1 / 3 : ℝ) ^ 1)) * N ≤ s := by
    have hN' : N ≤ T ^ (1 / 2000 : ℝ) := hN
    calc T ^ (-((1 / 3 : ℝ) ^ 1)) * N ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) * T ^ (1 / 2000 : ℝ) :=
          mul_le_mul_of_nonneg_left hN' he0
      _ = s := by rw [hs, ← Real.rpow_add hTPos4]; norm_num
  have hinv : 1 / T ≤ s := by
    rw [hs, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  have hThetaDivTLeS : θ * (1 / T) ≤ s := by
    have : 0 ≤ 1 / T := by positivity
    nlinarith
  have h12 : (12 : ℝ) ≤ T ^ (1 / 100 : ℝ) := by
    have h : (12 : ℝ) ^ (100 : ℝ) ≤ T := by
      rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      refine le_trans ?_ hT
      calc (12 : ℝ) ^ (100 : ℕ) ≤ (10 : ℝ) ^ (200 : ℕ) := by norm_num
        _ ≤ (10 : ℝ) ^ (5000 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
    calc (12 : ℝ) = ((12 : ℝ) ^ (100 : ℝ)) ^ (1 / 100 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num), show (100 : ℝ) * (1 / 100) = 1 by norm_num, Real.rpow_one]
      _ ≤ T ^ (1 / 100 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)
  have hfin : T ^ (1 / 100 : ℝ) * s ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) := by
    rw [hs, ← Real.rpow_add hTPos4]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  nlinarith

theorem gram_cut_residual_lower (hT : isAdmissible2 sc) {θ : ℝ≥0} (hθ : θ ≤ 1) {q Q Q₂ : ℕ} [NeZero q] [NeZero Q] [NeZero Q₂]
    (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hLogQBound4 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (hLogQTwoLe : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ)) {a : ℕ → ℝ → ℝ≥0}
    (hVanishA2 : w.VanishingWeights sc Q a) (hVanishShift2 : w.VanishingWeights sc Q fun m μ => a m μ - θ) (hVanishingQTwo : w.VanishingWeights sc Q₂ a)
    {ζ : CellStableFamily w sc q a} {upperFamily : CellStableFamily w sc q fun m μ => a m μ - θ} (hζ : CellApproximationBounds ζ) (hRangeAux3 : CellApproximationBounds upperFamily)
    {X : SampleDomain → ZMod q} (hX : Uniform2 X) :
    crossEnergy sc.n (fun m μ => a m μ - θ) (fun m μ => a m μ - θ) - lowDigitSum sc 2 ≤
      pairing2 ((cutOutInWeight θ ζ.toStructuralData).Y X) (upperFamily.Y X) := by
  classical
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hOneLeY : 1 ≤ sc.Y := by linarith [sc.seven_le_Y]
  set tRpow : ℝ := sc.T ^ (1 / 2000 : ℝ) with hSqrtEq
  have hOneLeTRpow : 1 ≤ tRpow := Real.one_le_rpow hOneLeT5 (by norm_num)
  have hSqrtBoundLe : tRpow ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  have hTRpowSq : tRpow ^ 2 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [hSqrtEq, ← Real.rpow_natCast, ← Real.rpow_mul hTPos4.le]; norm_num
  have hSelfPairLe : ∀ {c : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc Q c), crossEnergy sc.n c c ≤ tRpow ^ 2 := by
    intro c J
    have hs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h =>
      ⟨(J.supp m μ h).1, lt_of_lt_of_le (J.supp m μ h).2 sc.lo_le_Y⟩
    rw [hTRpowSq]
    exact (crossEnergy_le_log_Y J.toBoundedStep.1 J.le_one hOneLeY hs).trans hT.2.1
  have hga := hSelfPairLe hVanishA2
  have hgr := hSelfPairLe hVanishShift2
  have hle : Le (addLiftedResidue Q q) hVanishA2.toRationalApproximantFamily.toStructuralData ζ.toStructuralData (lowDigitSum sc 1) :=
    le_regular_of_le (fun m μ => le_refl (a m μ)) hVanishA2 hVanishA2 hQ₂ hLogQTwoLe hVanishingQTwo hζ hQ hLogQBound4 hT
  have hy : ∀ X : SampleDomain → ZMod q, Uniform2 X → norm2 (ζ.toStructuralData.Y X) ≤ sc.T ^ (1 / 2 : ℝ) := by
    intro X' hX'
    have h1 := (abs_le.mp (hζ.norm_sq_eq_weighted_step_sum X' hX')).2
    have hsq : (sc.T ^ (1 / 2 : ℝ)) ^ 2 = sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hTPos4.le]; norm_num
    have hSqLeTSubOne : tRpow ^ 2 ≤ sc.T - 1 := by
      rw [hTRpowSq]
      have : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
      have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := by
        have h : (2 : ℝ) ^ (2 : ℝ) ≤ sc.T := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact le_trans (le_trans (by norm_num : ((2 : ℕ) : ℝ) ^ (2 : ℕ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hT.1
        calc (2 : ℝ) = ((2 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_mul (by norm_num), show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
          _ ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)
      nlinarith
    have hinv : 1 / sc.T ≤ 1 := by rw [div_le_one hTPos4]; exact hOneLeT5
    have hn2 : norm2 (ζ.toStructuralData.Y X') ^ 2 ≤ (sc.T ^ (1 / 2 : ℝ)) ^ 2 := by
      show norm2 (ζ.Y X') ^ 2 ≤ _
      rw [hsq]; linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hn2
  have hip := gram_lower_bound_of_le hT hOneLeTRpow hSqrtBoundLe hga hgr (id : ZMod q → ZMod q)
    (by simpa using TransferCertificate.uniform_fibers_equiv (Equiv.refl (ZMod q))) hVanishA2 ζ.toStructuralData hy hle hQ hLogQBound4 hVanishShift2 hRangeAux3 hX
  obtain ⟨E, -, hEqE⟩ := exists_nondegenerate_indep Unit hX.1
  obtain ⟨B, hB, -⟩ := Uniform2.exists_representative_of_blocks hX hEqE.symm
  have hfix : Invariant2 X (ζ.Y X) := ζ.fix X hX
  have hfr : Invariant2 X (upperFamily.Y X) := upperFamily.fix X hX
  have hShiftYEq : (cutOutInWeight θ ζ.toStructuralData).Y X = stabilizerProj X (ζ.Y X ⊞₂ θ • B.neg2 w.A.toEquivariantModel) := signedStep_eq hB hfix θ
  have hShiftProp := (subcone_projection_estimates (stabilizer_fixed_closed_subcone X).1 (stabilizer_fixed_closed_subcone X).2 (ζ.Y X ⊞₂ θ • B.neg2 w.A.toEquivariantModel)).2.2.1
    (upperFamily.Y X) hfr
  have hShiftRel := inner_box_left_of_compatible (upperFamily.Y X) (ζ.Y X) (θ • B.neg2 w.A.toEquivariantModel)
  have hGramSmul : pairing2 (upperFamily.Y X) (θ • B.neg2 w.A.toEquivariantModel) = θ * pairing2 (upperFamily.Y X) (B.neg2 w.A.toEquivariantModel) := by
    have h := inner_smul_smul 1 θ (upperFamily.Y X) (B.neg2 w.A.toEquivariantModel)
    rw [one_smul, NNReal.coe_one, one_mul] at h
    exact h
  have hUpperOnB : B.On2 (upperFamily.Y X) := hfr.on hB.ge
  have hSignedDigitProp := ((SignedDigitExpansion.of_equiv2 (W := w.A.toEquivariantModel) B).compatible_iff_inner_add_eq_zero _).1 (SignedDigitExpansion.cancelsOnSteps_of_on hUpperOnB)
  rw [hB.top] at hSignedDigitProp
  have hAbsUpper := (abs_le.mp (hRangeAux3.hGramClose X hX)).2
  have hs : ∀ m μ, ((a m μ - θ : ℝ≥0) : ℝ) ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h =>
    ⟨(hVanishShift2.supp m μ (by exact_mod_cast h)).1, lt_of_lt_of_le (hVanishShift2.supp m μ (by exact_mod_cast h)).2 sc.lo_le_Y⟩
  have hmeas : ∀ m, Measurable fun μ => ((a m μ - θ : ℝ≥0) : ℝ) := fun m =>
    measurable_coe_nnreal_real.comp (hVanishShift2.toBoundedStep.1 m)
  have hSubThetaLeOne : ∀ m μ, ((a m μ - θ : ℝ≥0) : ℝ) ≤ 1 := fun m μ => by exact_mod_cast hVanishShift2.le_one m μ
  have hSubThetaBound := crossEnergy_residual_split sc.n a θ
    (fun m => integrableOn_div_of_bounded_support ((hmeas m).mul (hmeas m)) (fun μ => by positivity)
      (fun μ => by nlinarith [hSubThetaLeOne m μ, NNReal.coe_nonneg (a m μ - θ)])
      (fun μ h => hs m μ (by rintro h'; exact h (by rw [h', zero_mul]))))
    (fun m => integrableOn_div_of_bounded_support (hmeas m) (fun μ => by positivity) (hSubThetaLeOne m) (hs m))
  have hThetaLeOne : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have hThetaNonneg16 : (0 : ℝ) ≤ θ := θ.2
  have hThetaEstimate := level_sum_le_next_level hT.1 (le_refl tRpow) hThetaNonneg16 hThetaLeOne
  have hThetaGramLe : (θ : ℝ) * pairing2 (upperFamily.Y X) (partitionValue w.A.toEquivariantModel X) ≤
      θ * totalWeight5 sc.n (fun m μ => a m μ - θ) + θ * (1 / sc.T) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) hThetaNonneg16
  have hThetaGramNegEq : (θ : ℝ) * pairing2 (upperFamily.Y X) (B.neg2 w.A.toEquivariantModel) =
      -((θ : ℝ) * pairing2 (upperFamily.Y X) (partitionValue w.A.toEquivariantModel X)) := by
    linear_combination (θ : ℝ) * hSignedDigitProp
  have hPerturbedGramBound : pairing2 (ζ.Y X ⊞₂ θ • B.neg2 w.A.toEquivariantModel) (upperFamily.Y X) ≤
      pairing2 (stabilizerProj X (ζ.Y X ⊞₂ θ • B.neg2 w.A.toEquivariantModel)) (upperFamily.Y X) := hShiftProp
  have hSubTermLe : crossEnergy sc.n a (fun m μ => a m μ - θ) - lowDigitSum sc 1 - 10 * lowDigitSum sc 1 * tRpow ≤
      pairing2 (ζ.Y X) (upperFamily.Y X) := hip
  rw [hShiftYEq]
  have hc1 : pairing2 (upperFamily.Y X) (ζ.Y X) = pairing2 (ζ.Y X) (upperFamily.Y X) := inner_comm _ _
  have hPairAux := inner_comm (ζ.Y X ⊞₂ θ • B.neg2 w.A.toEquivariantModel) (upperFamily.Y X)
  unfold lowDigitSum at hSubTermLe ⊢
  linarith

end ZetaTheory.PrimePowerApproximation.CutResidualEnergy
