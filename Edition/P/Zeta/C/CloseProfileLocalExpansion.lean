/- Reading edition
Proves support and measurability facts for bounded step profiles, midpoint profile
closure, a square root summation inequality, and transfers a local product expansion to
profiles at small total distance.
-/

module

public import P.Zeta.B.BalancedBoxMapsAndWeightOperations
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.D.DistanceViaEnergyDiscrepancy

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.IntegralDifferentialLift

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

private theorem mem_Icc_of_toBoundedStep_ne_zero {A : WeightSystem} {m : ℕ} {k₀ k₁ : ℤ} (hA : A.withinBounds m k₀ k₁) {h η : ℝ} (hh : h ≠ 0)
    (hη : η ≠ 0) (j : ℕ) (μ : ℝ) (hμ : 0 < μ) (hNonzero : A.toBoundedStep h η j μ ≠ 0) :
    μ ∈ Set.Icc (|h| * Real.exp (-((|(k₀ : ℝ)| + |(k₁ : ℝ)| + 1) * |η|)))
      (|h| * Real.exp ((|(k₀ : ℝ)| + |(k₁ : ℝ)| + 1) * |η|)) := by
  set K : ℝ := |(k₀ : ℝ)| + |(k₁ : ℝ)| + 1 with hK
  have hne' : A j (⌈Real.log (μ / h) / η⌉ - 1) ≠ 0 := by
    intro h0
    apply hNonzero
    simp only [WeightSystem.toBoundedStep, hμ, ↓reduceIte, h0]
  have hk := hA.2.2.2 j _ hne'
  set x := Real.log (μ / h) / η with hx
  have hc1 : ((⌈x⌉ : ℤ) : ℝ) < x + 1 := Int.ceil_lt_add_one x
  have hXLeCeil : x ≤ ((⌈x⌉ : ℤ) : ℝ) := Int.le_ceil x
  have hKLowerLeCeilPred : ((k₀ : ℤ) : ℝ) ≤ ((⌈x⌉ - 1 : ℤ) : ℝ) := by exact_mod_cast hk.1
  have hCeilPredLtKUpper : ((⌈x⌉ - 1 : ℤ) : ℝ) < ((k₁ : ℤ) : ℝ) := by exact_mod_cast hk.2
  push_cast at hKLowerLeCeilPred hCeilPredLtKUpper
  have hxK : |x| ≤ K := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (k₀ : ℝ), abs_nonneg (k₁ : ℝ)]
    · linarith [le_abs_self (k₁ : ℝ), abs_nonneg (k₀ : ℝ)]
  have hLogDivEqXEta : Real.log (μ / |h|) = x * η := by
    rw [hx, div_mul_cancel₀ _ hη, ← Real.log_abs (μ / h), abs_div, abs_of_pos hμ]
  have hL : |Real.log (μ / |h|)| ≤ K * |η| := by
    rw [hLogDivEqXEta, abs_mul]
    exact mul_le_mul_of_nonneg_right hxK (abs_nonneg η)
  rw [abs_le] at hL
  have hAbsHPos : 0 < |h| := abs_pos.mpr hh
  have hy : 0 < μ / |h| := div_pos hμ hAbsHPos
  have h1 : Real.exp (-(K * |η|)) ≤ μ / |h| := by
    rw [← Real.le_log_iff_exp_le hy]; exact hL.1
  have h2 : μ / |h| ≤ Real.exp (K * |η|) := by
    rw [← Real.log_le_iff_le_exp hy]; exact hL.2
  constructor
  · rw [le_div_iff₀ hAbsHPos] at h1; linarith
  · rw [div_le_iff₀ hAbsHPos] at h2; linarith

private theorem measurable_to_bounded_step2 (A : WeightSystem) (h η : ℝ) (j : ℕ) : Measurable (A.toBoundedStep h η j) := by
  unfold WeightSystem.toBoundedStep
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact (measurable_of_countable (fun t : ℤ => A j (t - 1))).comp
    ((((Real.measurable_log.comp (measurable_id.div_const h)).div_const η)).ceil)

private theorem toBoundedStep_of_degenerate (A : WeightSystem) {h η : ℝ} (hz : h = 0 ∨ η = 0) (j : ℕ) (μ : ℝ) (hμ : 0 < μ) :
    A.toBoundedStep h η j μ = A j (-1) := by
  unfold WeightSystem.toBoundedStep
  rw [ite_eq_left_iff.mpr (fun h => absurd hμ h)]
  rcases hz with rfl | rfl <;> simp

private theorem profileDistance_nonneg {A B : WeightSystem} {m : ℕ} {k₀ k₁ : ℤ} (hA : A.withinBounds m k₀ k₁) (hB : B.withinBounds m k₀ k₁)
    (h η : ℝ) (n : ℕ) : 0 ≤ PrimePowerApproximation.energyDistanceSq2 n (A.toBoundedStep h η) (B.toBoundedStep h η) := by
  have hBoundedStepLeOne : ∀ (C : WeightSystem), C.withinBounds m k₀ k₁ → ∀ j μ, (C.toBoundedStep h η j μ : ℝ) ≤ 1 := by
    intro C hC j μ
    unfold WeightSystem.toBoundedStep
    split_ifs
    · exact_mod_cast hC.2.1 j _
    · simp
  have key : ∀ j, 2 * ∫ μ in Set.Ioi (0 : ℝ), (A.toBoundedStep h η j μ : ℝ) * B.toBoundedStep h η j μ / μ ≤
      (∫ μ in Set.Ioi (0 : ℝ), (A.toBoundedStep h η j μ : ℝ) * A.toBoundedStep h η j μ / μ) +
        ∫ μ in Set.Ioi (0 : ℝ), (B.toBoundedStep h η j μ : ℝ) * B.toBoundedStep h η j μ / μ := by
    intro j
    by_cases hz : h = 0 ∨ η = 0
    · have e : ∀ C D : WeightSystem, ∫ μ in Set.Ioi (0 : ℝ), (C.toBoundedStep h η j μ : ℝ) * D.toBoundedStep h η j μ / μ =
          ((C j (-1) : ℝ) * D j (-1)) * ∫ μ in Set.Ioi (0 : ℝ), μ⁻¹ := by
        intro C D
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
        simp only [toBoundedStep_of_degenerate C hz j μ hμ, toBoundedStep_of_degenerate D hz j μ hμ]
        ring
      rw [e A B, e A A, e B B]
      have hI : 0 ≤ ∫ μ in Set.Ioi (0 : ℝ), μ⁻¹ :=
        setIntegral_nonneg measurableSet_Ioi fun μ hμ => inv_nonneg.mpr (le_of_lt hμ)
      nlinarith [mul_nonneg (sq_nonneg ((A j (-1) : ℝ) - B j (-1))) hI]
    · rw [not_or] at hz
      obtain ⟨hh, hη⟩ := hz
      set a0 : ℝ := |h| * Real.exp (-((|(k₀ : ℝ)| + |(k₁ : ℝ)| + 1) * |η|)) with ha0
      set stepUpper : ℝ := |h| * Real.exp ((|(k₀ : ℝ)| + |(k₁ : ℝ)| + 1) * |η|) with hNonneg6
      have hAZeroPos : 0 < a0 := mul_pos (abs_pos.mpr hh) (Real.exp_pos _)
      have hint : ∀ C D : WeightSystem, C.withinBounds m k₀ k₁ → D.withinBounds m k₀ k₁ →
          IntegrableOn (fun μ => (C.toBoundedStep h η j μ : ℝ) * D.toBoundedStep h η j μ / μ) (Set.Ioi 0) := by
        intro C D hC hD
        have hg : Integrable ((Set.Icc a0 stepUpper).indicator fun _ => a0⁻¹) (volume.restrict (Set.Ioi (0 : ℝ))) :=
          ((continuousOn_const (c := a0⁻¹)).integrableOn_Icc.integrable_indicator measurableSet_Icc).restrict
        refine hg.mono' ?_ ?_
        · exact ((((measurable_to_bounded_step2 C h η j).coe_nnreal_real).mul
            ((measurable_to_bounded_step2 D h η j).coe_nnreal_real)).div measurable_id).aestronglyMeasurable
        · refine ae_restrict_of_forall_mem measurableSet_Ioi fun μ hμ => ?_
          have hμ' : (0 : ℝ) < μ := hμ
          by_cases hc : C.toBoundedStep h η j μ = 0
          · simp only [hc, NNReal.coe_zero, zero_mul, zero_div, norm_zero]
            exact Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr hAZeroPos.le) μ
          · have hmem := mem_Icc_of_toBoundedStep_ne_zero hC hh hη j μ hμ' hc
            rw [Set.indicator_of_mem hmem]
            have hBoundedStepNonneg : (0 : ℝ) ≤ C.toBoundedStep h η j μ := NNReal.coe_nonneg _
            have hdn : (0 : ℝ) ≤ D.toBoundedStep h η j μ := NNReal.coe_nonneg _
            have hc1 := hBoundedStepLeOne C hC j μ
            have hDStepLeOne := hBoundedStepLeOne D hD j μ
            rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg hBoundedStepNonneg hdn) hμ'.le)]
            calc (C.toBoundedStep h η j μ : ℝ) * D.toBoundedStep h η j μ / μ ≤ 1 / μ :=
                  div_le_div_of_nonneg_right (by nlinarith) hμ'.le
              _ ≤ 1 / a0 := one_div_le_one_div_of_le hAZeroPos hmem.1
              _ = a0⁻¹ := one_div a0
      have hAB := hint A B hA hB
      rw [← integral_add (hint A A hA hA) (hint B B hB hB), ← integral_const_mul]
      refine setIntegral_mono_on (hAB.const_mul 2) ((hint A A hA hA).add (hint B B hB hB))
        measurableSet_Ioi fun μ hμ => ?_
      have hμ' : (0 : ℝ) < μ := hμ
      have e : (A.toBoundedStep h η j μ : ℝ) * A.toBoundedStep h η j μ / μ + (B.toBoundedStep h η j μ : ℝ) * B.toBoundedStep h η j μ / μ -
          2 * ((A.toBoundedStep h η j μ : ℝ) * B.toBoundedStep h η j μ / μ) =
          ((A.toBoundedStep h η j μ : ℝ) - B.toBoundedStep h η j μ) ^ 2 / μ := by
        field_simp
        ring
      have : 0 ≤ ((A.toBoundedStep h η j μ : ℝ) - B.toBoundedStep h η j μ) ^ 2 / μ := div_nonneg (sq_nonneg _) hμ'.le
      linarith
  unfold PrimePowerApproximation.energyDistanceSq2 crossEnergy
  have hs := Finset.sum_le_sum (s := Finset.range n) fun j _ => key j
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hs
  linarith

private def midpointProfile (A B : WeightSystem) : WeightSystem := (1 / 2 : ℝ≥0) • (A + B)

private theorem withinBounds_midpoint {A B : WeightSystem} {m : ℕ} {k₀ k₁ : ℤ} (hA : A.withinBounds m k₀ k₁) (hB : B.withinBounds m k₀ k₁) :
    (midpointProfile A B).withinBounds m k₀ k₁ := by
  obtain ⟨hA1, hA2, hAProbBound, hASq⟩ := hA
  obtain ⟨hB1, hTwoLe, hProbBound, hBSq⟩ := hB
  refine ⟨fun k => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNonzero => ?_⟩
  · intro i j hij
    simp only [midpointProfile, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (hA1 k hij) (hB1 k hij)) (by positivity)
  · simp only [midpointProfile, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have h1 := hA2 j k
    have h2 := hTwoLe j k
    calc (1 / 2 : ℝ≥0) * (A j k + B j k) ≤ (1 / 2 : ℝ≥0) * (1 + 1) :=
      mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
      _ = 1 := by norm_num
  · simp [midpointProfile, hAProbBound j k hj, hProbBound j k hj]
  · by_cases ha : A j k = 0
    · have hb : B j k ≠ 0 := by
        intro hb
        apply hNonzero
        simp [midpointProfile, ha, hb]
      exact hBSq j k hb
    · exact hASq j k ha

private theorem midpoint_toBoundedStep (A B : WeightSystem) (h η : ℝ) :
    (midpointProfile A B).toBoundedStep h η = (1 / 2 : ℝ≥0) • (A.toBoundedStep h η + B.toBoundedStep h η) := by
  funext j μ
  simp only [WeightSystem.toBoundedStep, midpointProfile, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem exists_nat_mul_pow_le_and_log_bounds {T lo U : ℝ} {q : ℕ} (hq : q ≠ 0) (hT : (10 : ℝ) ^ 5000 ≤ T)
    (hlo : lo + 30 * Real.log T ≤ U) (hLogQBound10 : Real.log q + 30 * Real.log T ≤ U) :
    ∃ Q : ℕ, Q ≠ 0 ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ lo ≤ Real.log Q ∧ Real.log Q ≤ U := by
  have hOneLeT5 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hTPos4 : (0 : ℝ) < T := lt_of_lt_of_le one_pos hOneLeT5
  have he : Real.exp 1 ≤ T := by
    have : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
    have h3 : (3 : ℝ) ≤ 10 ^ 5000 := by
      calc (3 : ℝ) ≤ 10 := by norm_num
        _ = 10 ^ 1 := by norm_num
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    exact (this.le.trans h3).trans hT
  have hLogT2 : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hTPos4]; exact he
  have hOneLeQ : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq
  have hOneLeTPowTen : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ hOneLeT5
  set X : ℝ := max (Real.exp lo) ((q : ℝ) * T ^ 10) with hX
  have hX1 : 1 ≤ X := le_trans (one_le_mul_of_one_le_of_one_le hOneLeQ hOneLeTPowTen) (le_max_right _ _)
  have hXPos : 0 < X := by linarith
  refine ⟨⌈X⌉₊, ?_, ?_, ?_, ?_⟩
  · exact (Nat.ceil_pos.mpr hXPos).ne'
  · exact le_trans (le_max_right _ _) (Nat.le_ceil X)
  · calc lo = Real.log (Real.exp lo) := (Real.log_exp lo).symm
      _ ≤ Real.log X := Real.log_le_log (Real.exp_pos lo) (le_max_left _ _)
      _ ≤ Real.log ⌈X⌉₊ := Real.log_le_log hXPos (Nat.le_ceil X)
  · have hc : (⌈X⌉₊ : ℝ) ≤ 2 * X := by
      have := Nat.ceil_lt_add_one hXPos.le
      linarith
    have hcpos : (0 : ℝ) < ⌈X⌉₊ := by exact_mod_cast Nat.ceil_pos.mpr hXPos
    have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have hLogXLeMax : Real.log X ≤ max lo (Real.log q + 10 * Real.log T) := by
      rcases le_total (Real.exp lo) ((q : ℝ) * T ^ 10) with hm | hm
      · rw [hX, max_eq_right hm, Real.log_mul (by positivity) (by positivity), Real.log_pow]
        push_cast
        exact le_max_right _ _
      · rw [hX, max_eq_left hm, Real.log_exp]
        exact le_max_left _ _
    calc Real.log ⌈X⌉₊ ≤ Real.log (2 * X) := Real.log_le_log hcpos hc
      _ = Real.log 2 + Real.log X := Real.log_mul (by norm_num) hXPos.ne'
      _ ≤ U := by
        rcases le_total lo (Real.log q + 10 * Real.log T) with hm | hm
        · rw [max_eq_right hm] at hLogXLeMax; linarith
        · rw [max_eq_left hm] at hLogXLeMax; linarith

private theorem sqrt_error_le_o1 {sc : InfiniteDepthScaling} (hT : PrimePowerApproximation.isAdmissible2 sc) :
    Real.sqrt (2 / sc.T + PrimePowerApproximation.lowDigitSum sc 2 ^ 2 / 50) ≤ o₁ sc := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  set u : ℝ := o₁ sc with hu
  have hu0 : 0 ≤ u := by rw [hu, o₁, PrimePowerApproximation.lowDigitSum]; positivity
  have hLowDigitSumLeU : PrimePowerApproximation.lowDigitSum sc 2 ≤ u := by
    rw [hu, o₁, PrimePowerApproximation.lowDigitSum, PrimePowerApproximation.lowDigitSum]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  have hLowDigitSumNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 2 := by rw [PrimePowerApproximation.lowDigitSum]; positivity
  have hs : (10 : ℝ) ≤ Real.sqrt sc.T := by
    rw [Real.le_sqrt (by norm_num) hTPos4.le]
    calc (10 : ℝ) ^ 2 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ sc.T := hT.1
  have hs0 : 0 < Real.sqrt sc.T := by linarith
  have hu2 : (Real.sqrt sc.T)⁻¹ ≤ u ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hTPos4.le, hu, o₁, PrimePowerApproximation.lowDigitSum, ← Real.rpow_natCast, ← Real.rpow_mul hTPos4.le]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  have hTs : sc.T = Real.sqrt sc.T * Real.sqrt sc.T := (Real.mul_self_sqrt hTPos4.le).symm
  have hTwoDivTLeHalfUSq : 2 / sc.T ≤ u ^ 2 / 2 := by
    rw [hTs, div_le_iff₀ (by positivity)]
    have : 2 ≤ u ^ 2 / 2 * Real.sqrt sc.T * Real.sqrt sc.T := by
      have h1 : 1 ≤ u ^ 2 * Real.sqrt sc.T := by
        rw [inv_le_iff_one_le_mul₀ hs0] at hu2
        linarith [mul_comm (u ^ 2) (Real.sqrt sc.T)]
      nlinarith
    linarith
  have hsq : PrimePowerApproximation.lowDigitSum sc 2 ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hLowDigitSumNonneg hLowDigitSumLeU 2
  calc Real.sqrt (2 / sc.T + PrimePowerApproximation.lowDigitSum sc 2 ^ 2 / 50) ≤ Real.sqrt (u ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u])
    _ = u := Real.sqrt_sq hu0

private theorem sqrt_sum_sq_add_le {σ : Type} [Fintype σ] {d : σ → ℝ} {sqrtBound κ : ℝ} (hd : ∀ α, 0 ≤ d α) (hSqrtBoundNonneg : 0 ≤ sqrtBound)
    (hκ : 0 ≤ κ) (hs : ∑ α, d α ≤ Fintype.card σ * sqrtBound ^ 2) :
    Real.sqrt (∑ α, (Real.sqrt (d α) + κ) ^ 2) ≤ (sqrtBound + κ) * Real.sqrt (Fintype.card σ) := by
  set M : ℝ := (Fintype.card σ : ℝ) with hMDef
  have hCardNonneg7 : 0 ≤ M := Nat.cast_nonneg _
  have hsq : ∀ α, Real.sqrt (d α) ^ 2 = d α := fun α => Real.sq_sqrt (hd α)
  have hcs : (∑ α, Real.sqrt (d α)) ^ 2 ≤ M * ∑ α, d α := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : σ => (1 : ℝ)) (fun α => Real.sqrt (d α))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hsq] at this
    simpa [hMDef] using this
  have hS0 : 0 ≤ ∑ α, Real.sqrt (d α) := Finset.sum_nonneg fun α _ => Real.sqrt_nonneg _
  have hSumSqrtLe : ∑ α, Real.sqrt (d α) ≤ M * sqrtBound := by
    have h2 : (∑ α, Real.sqrt (d α)) ^ 2 ≤ (M * sqrtBound) ^ 2 := by
      calc (∑ α, Real.sqrt (d α)) ^ 2 ≤ M * ∑ α, d α := hcs
        _ ≤ M * (M * sqrtBound ^ 2) := mul_le_mul_of_nonneg_left hs hCardNonneg7
        _ = (M * sqrtBound) ^ 2 := by ring
    nlinarith [h2, hS0, mul_nonneg hCardNonneg7 hSqrtBoundNonneg]
  have hSumSqrtAddSqEq : ∑ α, (Real.sqrt (d α) + κ) ^ 2 = ∑ α, d α + 2 * κ * ∑ α, Real.sqrt (d α) + M * κ ^ 2 := by
    simp only [add_sq, Finset.sum_add_distrib, hsq, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hMDef]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun α _ => by ring
  have hle : ∑ α, (Real.sqrt (d α) + κ) ^ 2 ≤ ((sqrtBound + κ) * Real.sqrt M) ^ 2 := by
    rw [hSumSqrtAddSqEq, mul_pow, Real.sq_sqrt hCardNonneg7]
    nlinarith [mul_le_mul_of_nonneg_left hSumSqrtLe (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hκ)]
  calc Real.sqrt (∑ α, (Real.sqrt (d α) + κ) ^ 2) ≤ Real.sqrt (((sqrtBound + κ) * Real.sqrt M) ^ 2) :=
        Real.sqrt_le_sqrt hle
    _ = (sqrtBound + κ) * Real.sqrt M := Real.sqrt_sq (mul_nonneg (add_nonneg hSqrtBoundNonneg hκ) (Real.sqrt_nonneg _))

theorem local_expansion_of_close_profiles : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → WeightSystem} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ deltaR : ℝ}
    (P' : σ → WeightSystem) (sqrtBound : ℝ),
    PrimePowerApproximation.isAdmissible2 sc → sc.e ≤ (sc.T ^ c)⁻¹ → HasUniformWeightApproximations w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).withinBounds m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → TransferCertificate.ApproxRegime S S₁ deltaR → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → 1 ≤ Fintype.card σ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    0 ≤ sqrtBound → (∀ α, (P' α).withinBounds m k₀ k₁) →
    ∑ α, PrimePowerApproximation.energyDistanceSq2 sc.n (boundedStepFamily h η P α) (boundedStepFamily h η P' α) ≤ Fintype.card σ * sqrtBound ^ 2 →
    ∀ s : HasLocalProductExpansion w sc h η P q D R o ε,
      ∃ s' : HasLocalProductExpansion w sc h η P' q D R o (ε + sqrtBound + o₁ sc), s'.y = s.y := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ deltaR P' sqrtBound hT _ hSup hP hInput _ _ _ _ _ _ _ hLogQBound10 hSizeEstimateAux _ _
    hUT hSqrtBoundNonneg hP' hsum s
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hlo : lo + 30 * Real.log sc.T ≤ U := by
    have h := hSizeEstimateAux
    simp only [Nat.cast_zero, zero_add] at h
    exact h
  have hLogT2 : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT5
  have hcell : ∀ α, ∃ ζ : CellStableFamily w sc (q α) ((P' α).toBoundedStep h η), PrimePowerApproximation.CellApproximationBounds ζ := fun α =>
    (hSup (P' α) (hP' α)).2 (q α) (hInput α) (by linarith [hLogQBound10 α])
  choose ζ' hζ' using hcell
  have hZetaRelation : ∀ α, ControlledApprox (s.ζ α).toStructuralData (ζ' α).toStructuralData
      (Real.sqrt (PrimePowerApproximation.energyDistanceSq2 sc.n (boundedStepFamily h η P α) (boundedStepFamily h η P' α)) +
        Real.sqrt (2 / sc.T + PrimePowerApproximation.lowDigitSum sc 2 ^ 2 / 50)) := by
    intro α X hX
    obtain ⟨Q, hQPos, hQq, hLogQLower, hLogQUpper⟩ :=
      exists_nat_mul_pow_le_and_log_bounds (NeZero.ne (q α)) hT.1 hlo (hLogQBound10 α)
    have : NeZero Q := ⟨hQPos⟩
    have hLogQLeUAdd : Real.log Q ≤ U + 30 * Real.log sc.T := by linarith
    have hLogUpperQLeTRoot : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
    have hM := hSup (midpointProfile (P α) (P' α)) (withinBounds_midpoint (hP α) (hP' α))
    rw [midpoint_toBoundedStep] at hM
    obtain ⟨stepWitness⟩ := (hSup (P α) (hP α)).1 Q hLogQLower hLogQLeUAdd
    obtain ⟨otherStepWitness⟩ := (hSup (P' α) (hP' α)).1 Q hLogQLower hLogQLeUAdd
    obtain ⟨modelWitness⟩ := hM.1 Q hLogQLower hLogQLeUAdd
    obtain ⟨hModelLower, hModelUpper⟩ := hM.2 (q α) (hInput α) (by linarith [hLogQBound10 α])
    exact PrimePowerApproximation.dist_approximants_le_sqrt_energy hQq hLogUpperQLeTRoot hT stepWitness otherStepWitness modelWitness hModelUpper (s.good α) (hζ' α) hX
  have hpi := ControlledApprox.stack (F := fun α => (s.ζ α).toStructuralData) (F' := fun α => (ζ' α).toStructuralData) hZetaRelation
  have hd : ∀ α, 0 ≤ PrimePowerApproximation.energyDistanceSq2 sc.n (boundedStepFamily h η P α) (boundedStepFamily h η P' α) := fun α =>
    profileDistance_nonneg (hP α) (hP' α) h η sc.n
  have hSqrtErrorNonneg : 0 ≤ Real.sqrt (2 / sc.T + PrimePowerApproximation.lowDigitSum sc 2 ^ 2 / 50) := Real.sqrt_nonneg _
  have hsq := sqrt_sum_sq_add_le hd hSqrtBoundNonneg hSqrtErrorNonneg hsum
  have hκ := sqrt_error_le_o1 hT
  refine ⟨{ ζ := ζ', good := hζ', y := s.y, rat := s.rat, controlled_approx_of_same_point := ?_ }, rfl⟩
  intro X hX
  have h1 := s.controlled_approx_of_same_point X hX
  have h2 := hpi X hX
  have hCardNonneg7 : 0 ≤ Real.sqrt (Fintype.card σ) := Real.sqrt_nonneg _
  calc dist (s.y.Y X) ((StructuralData.stack fun α => (ζ' α).toStructuralData).Y X)
      ≤ dist (s.y.Y X) ((StructuralData.stack fun α => (s.ζ α).toStructuralData).Y X) +
        dist ((StructuralData.stack fun α => (s.ζ α).toStructuralData).Y X) ((StructuralData.stack fun α => (ζ' α).toStructuralData).Y X) :=
        dist_triangle _ _ _
    _ ≤ ε * Real.sqrt (Fintype.card σ) + (sqrtBound + Real.sqrt (2 / sc.T + PrimePowerApproximation.lowDigitSum sc 2 ^ 2 / 50)) *
        Real.sqrt (Fintype.card σ) := add_le_add h1 (h2.trans hsq)
    _ ≤ (ε + sqrtBound + o₁ sc) * Real.sqrt (Fintype.card σ) := by nlinarith

end ZetaTheory.SieveParams.IntegralDifferentialLift
