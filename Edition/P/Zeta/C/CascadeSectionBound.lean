/- Reading edition
States that under cascade parameters, sections of averaged excess families at the chosen
modulus satisfy a further bound, with constants depending only on a regime index.
-/

module
public import P.Zeta.I.InterpolatedLayerProfiles
public import P.Zeta.W.WeightRescalingDistanceTransfer
public import P.Zeta.P.PushedFamilyProperties
public import P.Zeta.W.WeightedPushedFamilyValuation
public import P.Zeta.C.ControlledApproximationStability

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.CascadeSections

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams ZetaTheory.SieveParams.averagedWeightProfile

theorem cascade_sections_bound : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U radius3 US zc : ℝ} {modulus7 Q : ℕ} [NeZero modulus7] [NeZero Q],
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 → ModulusBounds2 β r sc radius3 US modulus7 Q →
    ∀ (J : ∀ x : GridParameters Φ β r, w.VanishingWeights sc modulus7 ((averagedExcessFamily (Φ := Φ) (β := β) (r := r) h η k₀ x).toBoundedStep h η))
      (vanishingFamily : ∀ x : GridParameters Φ β r, w.VanishingWeights sc modulus7 (segmentStepProfile h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))),
      ControlledApprox (StructuralData.smul (shiftedLevelCount β r : ℝ≥0) (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData)) (GradedFlag.weightedStackFamily (2 * r : ℝ≥0) vanishingFamily)
          ((shiftedLevelCount β r : ℝ) * PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt (Fintype.card (GridParameters Φ β r))) →
      ∀ i : Fin 3, HasUniformBoundedApproximation (coordinateSetoid (Φ := Φ) (β := β) (r := r) (some (threePoints i)) Q
        (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData)) (sc.G ^ 2) (2 * PrimePowerApproximation.lowDigitSum sc 5) := by
  refine ⟨2000, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U radius3 US zc modulus7 Q _ _ hN hR hS J vanishingFamily hIndexCondition i
  have hT := hR.env.prime_power_scale_of_bounds
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTNonneg : (0 : ℝ) ≤ sc.T := by linarith
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_r
  have hβ := hN.betaPos
  have hNAux := hN.beta_le_one_twentieth
  have hRhoNonneg : (0 : ℝ) ≤ segmentDegree β r := Nat.cast_nonneg _
  have hTwelveHundredRLeWeight : 1200 * (r : ℝ) ≤ segmentDegree β r := by
    have hc : 60 * (r : ℝ) / β ≤ segmentDegree β r := Nat.le_ceil _
    have h1 : 1200 * (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ hβ]
      nlinarith
    linarith
  have hOneLeFactor : (1 : ℝ) ≤ shiftedLevelCount β r := by
    unfold shiftedLevelCount
    push_cast
    linarith
  have hWeightLeTheta : (segmentDegree β r : ℝ) ≤ Θ := hR.hSizeLeTheta
  have hThetaLeTPow : Θ ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have hThetaNonneg4 : 0 ≤ Θ := le_trans hRhoNonneg hWeightLeTheta
    have h1 : Θ ^ 2000 ≤ sc.T := hR.env.powerBound2
    calc Θ = (Θ ^ 2000) ^ (((2000 : ℕ) : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hThetaNonneg4 (by norm_num)).symm
      _ ≤ sc.T ^ (((2000 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg hThetaNonneg4 _) h1 (by positivity)
      _ = sc.T ^ (1 / 2000 : ℝ) := by norm_num
  have hThreeLeTPow : (3 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h0 : (3 : ℝ) ^ 2000 ≤ 10 ^ 5000 :=
      le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (3 : ℝ) ≤ 10) 2000)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h1 : (3 : ℝ) ^ 2000 ≤ sc.T := le_trans h0 hT.1
    calc (3 : ℝ) = ((3 : ℝ) ^ 2000) ^ (((2000 : ℕ) : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)).symm
      _ ≤ sc.T ^ (((2000 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = sc.T ^ (1 / 2000 : ℝ) := by norm_num
  have hTThousandthSplit : sc.T ^ (1 / 1000 : ℝ) = sc.T ^ (1 / 2000 : ℝ) * sc.T ^ (1 / 2000 : ℝ) := by
    rw [← Real.rpow_add (by linarith)]
    norm_num
  have hρ : (((shiftedLevelCount β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) + (segmentDegree β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hinv : (((shiftedLevelCount β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by
      rw [NNReal.coe_inv, NNReal.coe_natCast]
      exact inv_le_one_of_one_le₀ hOneLeFactor
    have hTwoRCast : ((2 * r : ℝ≥0) : ℝ) = 2 * r := by push_cast; ring
    rw [hTwoRCast, hTThousandthSplit]
    have hss := mul_le_mul_of_nonneg_right hThreeLeTPow (le_trans (by norm_num) hThreeLeTPow)
    linarith
  have hAbsSomeLeTwo : ∀ u : ℤ, some (threePoints i) = some u → |u| ≤ 2 := by
    intro u hu
    cases hu
    fin_cases i <;> simp [threePoints]
  have hQ' : ∀ _α : GridParameters Φ β r, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * (Q : ℝ) := by
    intro _
    have h1 := hS.2.2.2.2
    have hTauQNonneg : 0 ≤ sc.τ * (Q : ℝ) := mul_nonneg sc.tauPos.le (Nat.cast_nonneg _)
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hy | hy
    · have hTLeTSq : sc.T ≤ sc.T ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left     hTLeTSq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) hy)
      linarith
    · nlinarith
  have hQPos : (0 : ℝ) < Q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
  have hQLeUpperBound : (Q : ℝ) ≤ modulus7 := by
    have a1 : (1 : ℝ) ≤ 4 ^ segmentDegree β r := one_le_pow₀ (by norm_num)
    have a2 : (1 : ℝ) ≤ (segmentDegree β r : ℝ) + 1 := by linarith
    have a3 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ hOneLeT
    have hk := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a1 a2) a3
    exact le_trans (le_mul_of_one_le_left hQPos.le hk) hS.1
  have hLogSumLeTPow : ∀ _α : GridParameters Φ β r, Real.log modulus7 + Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := fun _ => by
    linarith [hS.2.2.2.1, Real.log_le_log hQPos hQLeUpperBound]
  have hnm : (Fintype.card (GridParameters Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans hR.card_le (Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num))
  have hE := GradedFlag.pushed_family_witt_filtered (Φ := Φ × Fin (r + 1)) (r := segmentDegree β r) (Q := fun _ => modulus7) (Q' := fun _ => Q) hT
    (some (threePoints i)) hAbsSomeLeTwo (2 * r : ℝ≥0) ((shiftedLevelCount β r : ℝ≥0)⁻¹) hρ vanishingFamily hQ' hLogSumLeTPow hnm
  have hn1 := GradedFlag.controlledApprox_pushed (q' := fun _ : GridParameters Φ β r => Q) (some (threePoints i)) (2 * r : ℝ≥0) hIndexCondition
  have hn2 := TransferCertificate.ControlledApprox.smul ((shiftedLevelCount β r : ℝ≥0)⁻¹) hn1
  have hSqrtCardLeTPow : Real.sqrt (Fintype.card (GridParameters Φ β r)) ≤ sc.T ^ (1 / 200000 : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hR.card_le
    rw [Real.sqrt_eq_rpow (sc.T ^ (1 / 100000 : ℝ)), ← Real.rpow_mul hTNonneg] at h1
    calc Real.sqrt (Fintype.card (GridParameters Φ β r)) ≤ sc.T ^ ((1 / 100000 : ℝ) * (1 / 2)) := h1
      _ = sc.T ^ (1 / 200000 : ℝ) := by norm_num
  have hLowDigitSumMulSqrtCard : PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt (Fintype.card (GridParameters Φ β r)) ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
    unfold PrimePowerApproximation.lowDigitSum
    calc sc.T ^ (-((1 / 3 : ℝ) ^ 1)) * Real.sqrt (Fintype.card (GridParameters Φ β r))
        ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 1)) * sc.T ^ (1 / 200000 : ℝ) :=
          mul_le_mul_of_nonneg_left hSqrtCardLeTPow (Real.rpow_nonneg hTNonneg _)
      _ = sc.T ^ (-((1 / 3 : ℝ) ^ 1) + 1 / 200000) := (Real.rpow_add (by linarith) _ _).symm
      _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hInvFactorMulBound : (((shiftedLevelCount β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((shiftedLevelCount β r : ℝ) * PrimePowerApproximation.lowDigitSum sc 1 *
      Real.sqrt (Fintype.card (GridParameters Φ β r))) = PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt (Fintype.card (GridParameters Φ β r)) := by
    rw [NNReal.coe_inv, NNReal.coe_natCast]
    field_simp
  intro X hX
  obtain ⟨u, hu, hdu⟩ := hE X hX
  refine ⟨u, hu, ?_⟩
  have hd := hn2 X hX
  rw [hInvFactorMulBound] at hd
  calc dist u ((coordinateSetoid (Φ := Φ) (β := β) (r := r) (some (threePoints i)) Q (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData)).Y X)
      ≤ dist u ((StructuralData.smul ((shiftedLevelCount β r : ℝ≥0)⁻¹) (GradedFlag.pushNodeFamily (fun _ : GridParameters Φ β r => Q) (some (threePoints i)) (2 * r : ℝ≥0)
          (GradedFlag.weightedStackFamily (2 * r : ℝ≥0) vanishingFamily))).Y X) +
        dist ((StructuralData.smul ((shiftedLevelCount β r : ℝ≥0)⁻¹) (GradedFlag.pushNodeFamily (fun _ : GridParameters Φ β r => Q) (some (threePoints i)) (2 * r : ℝ≥0)
          (GradedFlag.weightedStackFamily (2 * r : ℝ≥0) vanishingFamily))).Y X)
          ((coordinateSetoid (Φ := Φ) (β := β) (r := r) (some (threePoints i)) Q (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData)).Y X) :=
        dist_triangle _ _ _
    _ ≤ PrimePowerApproximation.lowDigitSum sc 5 + PrimePowerApproximation.lowDigitSum sc 5 := by
        rw [dist_comm] at hd
        exact add_le_add hdu (le_trans hd hLowDigitSumMulSqrtCard)
    _ = 2 * PrimePowerApproximation.lowDigitSum sc 5 := by ring

end ZetaTheory.SieveParams.CascadeSections
