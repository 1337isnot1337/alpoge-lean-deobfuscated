/- Reading edition
Shows 20/T is below the first digit sum for large T, and combines earlier estimates to
certify that matrix blocks satisfy full-place and Witt input bounds with explicit
digit-sum errors.
-/

module

public import P.Zeta.I.InterpolatedLayerProfiles
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.C.CellIndicatorProfiles
public import P.Zeta.S.ScaleParameterChecks
public import P.Zeta.F.FilteredShiftedRadiusMonotone
public import P.Zeta.P.ProjectiveNodeInterpolation
public import P.Zeta.S.SaturatedLiftTransferCertificate
public import P.Zeta.S.ScaledStackTransferCertificate
public import P.Zeta.E.ErrorLevelArithmetic
public import P.Zeta.P.PathApproximationStability

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.averagedWeightProfile.MatrixBlockCertificate
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

theorem full_mono_error {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {τ' e e' : ℝ} {y : StructuralData w (∀ α, ZMod (q α))}
    {yp : ∀ P : Nat.Primes, (SampleDomain → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : Full2.HasPrimewiseApproximation sc τ' y yp e) (he : e ≤ e') : Full2.HasPrimewiseApproximation sc τ' y yp e' :=
  fun X hX => PrimeWeights2.ForMostGoodPrimes.mono _ (h X hX) he fun _ _ hP E hE hτ => (hP E hE hτ).trans he

theorem twenty_div_T_le_digitSum {sc : InfiniteDepthScaling} (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) (hPowMono9 : (3 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    20 / sc.T ≤ PrimePowerApproximation.lowDigitSum sc 1 := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hScaled8.1
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hTwentySevenLeTRootCube : (27 : ℝ) ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ (3 : ℕ) := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hPowMono9 3
    norm_num at this ⊢
    linarith
  rw [← Real.rpow_natCast, ← Real.rpow_mul hTPos4.le] at hTwentySevenLeTRootCube
  have hle : sc.T ^ ((1 / 1000 : ℝ) * ((3 : ℕ) : ℝ)) ≤ sc.T ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  have he : PrimePowerApproximation.lowDigitSum sc 1 = sc.T ^ (2 / 3 : ℝ) / sc.T := by
    unfold PrimePowerApproximation.lowDigitSum
    rw [show sc.T ^ (2 / 3 : ℝ) / sc.T = sc.T ^ (2 / 3 : ℝ) * sc.T ^ (-1 : ℝ) by
      rw [Real.rpow_neg_one, div_eq_mul_inv], ← Real.rpow_add hTPos4]
    norm_num
  rw [he]
  exact div_le_div_of_nonneg_right (by linarith) hTPos4.le

end ZetaTheory.SieveParams.averagedWeightProfile.MatrixBlockCertificate

namespace ZetaTheory.SieveParams.averagedWeightProfile

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams ZetaTheory.GradedFlag.Approximation15

theorem matrixBlock_full_and_witt : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U radius3 US zc : ℝ} {modulus7 Q : ℕ} [NeZero modulus7] [NeZero Q],
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 → ModulusBounds2 β r sc radius3 US modulus7 Q →
    ∀ (weightFamily : ∀ x : GridParameters Φ β r, w.VanishingWeights sc modulus7 (segmentStepProfile h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))) (α : Φ × Fin (r + 1)),
      Full2.HasPrimewiseApproximation sc (sc.τ / sc.T) (matrixBlock h η β r k₀ Q weightFamily α) (fun P => primeFibreInterp h η β r k₀ w sc.n (α.2 : ℕ) P)
          (11 * PrimePowerApproximation.lowDigitSum sc 6) ∧
        TransferCertificate.HasUniformPathApproximation (matrixBlock h η β r k₀ Q weightFamily α) (sc.G ^ 4) (sc.G ^ 30) (4 * PrimePowerApproximation.lowDigitSum sc 5) := by
  obtain ⟨cS, hS⟩ := ZetaTheory.SieveParams.ScaleParameterChecks.exists_scale_and_low_digit_sum_bounds
  refine ⟨max 1000 cS, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U radius3 US zc modulus7 Q _ _ hN hR hSd weightFamily α
  have hRS := hR.mono (le_max_right 1000 cS)
  obtain ⟨hPowMono9, hTLeScaledT, hScaledTLeG, hGPowLeLambda, hCLogT, hDigitSumMono, h2t, hEpsT⟩ := hS hN hRS.env hRS.hSizeLeTheta hRS.hInvBetaLeTheta
  obtain ⟨hQLeAux, hSdDegree, hSdBound, hSdAux, hSdFinal⟩ := hSd
  have hScaled8 : PrimePowerApproximation.isAdmissible2 sc := hR.env.prime_power_scale_of_bounds
  have hTPos4 : 0 < sc.T := lt_of_lt_of_le (by positivity) hScaled8.1
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hScaled8.1
  obtain ⟨hScaledFiveLeSixDiv, hDigitSumAux, hDigitSumBound, -, -, -⟩ := error_level_chain_bounds hScaled8
  have hLowDigitSevenLeOne : PrimePowerApproximation.lowDigitSum sc 7 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hOneLeT5 (by norm_num)
  have hLowDigitNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 6 := Real.rpow_nonneg hTPos4.le _
  have hOneLeTRpow : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow hOneLeT5 (by norm_num)
  have hFiveLeSixDivTwoHundred : PrimePowerApproximation.lowDigitSum sc 5 ≤ PrimePowerApproximation.lowDigitSum sc 6 / 200 := le_trans (le_mul_of_one_le_left hEpsT hOneLeTRpow) hScaledFiveLeSixDiv
  have hAuxQPos : (0 : ℝ) < modulus7 := Nat.cast_pos.mpr (NeZero.pos modulus7)
  have hQCastPos : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  have hr1 : (1 : ℝ) ≤ (segmentDegree β r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (segmentDegree β r)]
  have hQLeAuxQ : (Q : ℝ) ≤ modulus7 := by
    refine le_trans ?_ hQLeAux
    have h4 : (1 : ℝ) ≤ 4 ^ segmentDegree β r := one_le_pow₀ (by norm_num)
    have hOneLeTPowTen : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ hOneLeT5
    have h1 : (1 : ℝ) ≤ 4 ^ segmentDegree β r * ((segmentDegree β r : ℝ) + 1) * sc.T ^ 10 := by
      have := mul_le_mul h4 hr1 zero_le_one (by linarith)
      have := mul_le_mul this hOneLeTPowTen zero_le_one (by linarith)
      linarith
    nlinarith
  have hLogAuxQNonneg : 0 ≤ Real.log modulus7 := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne modulus7))
  have hLogAuxQLeTRoot : Real.log modulus7 ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hLogQLe : Real.log Q ≤ Real.log modulus7 := Real.log_le_log hQCastPos hQLeAuxQ
  have hLogAuxQAddLogQLeTRoot : Real.log modulus7 + Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hLogUpperQLeTRoot : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hTLeTSq : sc.T ≤ sc.T ^ 2 := by nlinarith
  have hTauQ2 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q := by
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hy | hy
    · nlinarith
    · nlinarith [sc.tauPos]
  have hScaledTPos : 0 < segmentScale h β r := NNReal.coe_pos.mp (hTPos4.trans_le hTLeScaledT)
  have hCountPos : (0 : ℝ) < shiftedLevelCount β r := Nat.cast_pos.mpr (by have := hN.one_le_r; unfold shiftedLevelCount; omega)
  have hFactorMulCountNonneg : 0 ≤ scaledHeight2 h * shiftedLevelCount β r := mul_nonneg (by unfold scaledHeight2; linarith [hN.h_pos]) hCountPos.le
  have hScaledTCoe : ((segmentScale h β r : ℝ≥0) : ℝ) = scaledHeight2 h * shiftedLevelCount β r := Real.coe_toNNReal _ hFactorMulCountNonneg
  have hOneLeG : (1 : ℝ) ≤ sc.G := hOneLeT5.trans (hTLeScaledT.trans hScaledTLeG)
  have hFourLeT : (4 : ℝ) ≤ sc.T :=
    le_trans (by norm_num : (4 : ℝ) ≤ 10) (le_trans (le_self_pow₀ (by norm_num) (by norm_num)) hScaled8.1)
  have hFourLeG : (4 : ℝ) ≤ sc.G := hFourLeT.trans (hTLeScaledT.trans hScaledTLeG)
  have hZeroOnePair : admissiblePoint threePoints (0, 1) := by
    refine ⟨by decide, fun v => ?_⟩
    fin_cases v <;> simp [threePoints]
  have hnd : ∀ (i : Fin 3) (u : ℤ), (some (threePoints i) : IntegralProjectivePoint) = some u → |u| ≤ 2 := by
    intro i u hu
    obtain rfl := Option.some.inj hu
    fin_cases i <;> simp [threePoints] <;> norm_num
  have hCoordBounds : (∀ i, (|threePoints i| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧ (|(0 : ℤ)| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      (|(1 : ℤ)| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    ⟨fun i => by fin_cases i <;> simp [threePoints] <;> linarith, by simp <;> linarith, by simp <;> linarith⟩
  have hnm : (Fintype.card (Unit × Fin (segmentDegree β r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hr : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_r
    have hCastTwoMul : (((2 * r : ℝ≥0)) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
    have hi : (0 : ℝ) ≤ (((shiftedLevelCount β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul, Nat.cast_add, Nat.cast_one]
    linarith [hCLogT, hCastTwoMul, hi, hr]
  have hWeightProductBound : (3 : ℝ) ^ segmentDegree β r * ((segmentDegree β r : ℝ) + 1) * (Q : ℝ) * sc.T ^ 10 ≤ modulus7 := by
    refine le_trans ?_ hQLeAux
    have hThreePowLeFourPow : (3 : ℝ) ^ segmentDegree β r ≤ 4 ^ segmentDegree β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hp : 0 ≤ ((segmentDegree β r : ℝ) + 1) * (Q : ℝ) * sc.T ^ 10 := by positivity
    have h := mul_le_mul_of_nonneg_right hThreePowLeFourPow hp
    calc (3 : ℝ) ^ segmentDegree β r * ((segmentDegree β r : ℝ) + 1) * (Q : ℝ) * sc.T ^ 10
        = 3 ^ segmentDegree β r * (((segmentDegree β r : ℝ) + 1) * (Q : ℝ) * sc.T ^ 10) := by ring
      _ ≤ 4 ^ segmentDegree β r * (((segmentDegree β r : ℝ) + 1) * (Q : ℝ) * sc.T ^ 10) := h
      _ = 4 ^ segmentDegree β r * ((segmentDegree β r : ℝ) + 1) * sc.T ^ 10 * (Q : ℝ) := by ring
  have hceil : scaledHeight2 h * shiftedLevelCount β r * sc.G ^ 2 ≤ (roundingRadius h β r sc : ℝ) := by
    unfold roundingRadius
    push_cast
    linarith [Nat.le_ceil (scaledHeight2 h * shiftedLevelCount β r * sc.G ^ 2)]
  have hGSqLeRatio : sc.G ^ 2 ≤ (roundingRadius h β r sc : ℝ) / ((segmentScale h β r : ℝ≥0) : ℝ) := by
    rw [le_div_iff₀ (NNReal.coe_pos.mpr hScaledTPos), hScaledTCoe]
    linarith
  have hCeilLeGFourth : (roundingRadius h β r sc : ℝ) ≤ sc.G ^ 4 := by
    have hc := Nat.ceil_lt_add_one (mul_nonneg hFactorMulCountNonneg (sq_nonneg sc.G))
    have hProductLeG : scaledHeight2 h * shiftedLevelCount β r ≤ sc.G := hScaledTCoe ▸ hScaledTLeG
    have h3 : scaledHeight2 h * shiftedLevelCount β r * sc.G ^ 2 ≤ sc.G ^ 3 := by
      have := mul_le_mul_of_nonneg_right hProductLeG (sq_nonneg sc.G)
      exact this.trans_eq (by ring)
    have h4 : sc.G ^ 3 + 3 ≤ sc.G ^ 4 := by
      have hg3 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ hOneLeG
      have hFourMulGCubeLe : 4 * sc.G ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul_of_nonneg_right hFourLeG (by positivity)
      have hGFourthEq : sc.G ^ 4 = sc.G * sc.G ^ 3 := by ring
      linarith
    unfold roundingRadius
    push_cast
    linarith
  have ho : ∀ i : Fin 3, HasUniformBoundedApproximation (StructuralData.smul ((shiftedLevelCount β r : ℝ≥0)⁻¹) (GradedFlag.pushNodeFamily (fun _ : Unit × Fin (segmentDegree β r + 1) => Q)
      (some (threePoints i)) (2 * r : ℝ≥0) (GradedFlag.weightedStackFamily (2 * r : ℝ≥0) fun b : Unit × Fin (segmentDegree β r + 1) => weightFamily (α, b.2))))
      ((roundingRadius h β r sc : ℝ) / ((segmentScale h β r : ℝ≥0) : ℝ)) (PrimePowerApproximation.lowDigitSum sc 5) := fun i =>
    FilteredShiftedMono.filteredShifted_mono_radius (GradedFlag.pushed_family_witt_filtered hScaled8 (some (threePoints i)) (hnd i) (2 * r : ℝ≥0)
      ((shiftedLevelCount β r : ℝ≥0)⁻¹) hCLogT (fun b : Unit × Fin (segmentDegree β r + 1) => weightFamily (α, b.2)) (Q' := fun _ => Q)
      (fun _ => hTauQ2) (fun _ => hLogAuxQAddLogQLeTRoot) hnm) hGSqLeRatio
  have hAtomEstimate := GradedFlag.interpolated_family_full (k := 3) hScaled8 threePoints_injective le_rfl (by push_cast; linarith) hZeroOnePair hCoordBounds
    (segmentScale h β r) hTLeScaledT hScaledTLeG (roundingRadius h β r sc) hCeilLeGFourth hGPowLeLambda (fun i => some (threePoints i)) hnd
    (fun _ => (shiftedLevelCount β r : ℝ≥0)⁻¹) (fun _ => (2 * r : ℝ≥0)) (fun _ => hCLogT)
    (g := fun _ b => segmentStepProfile h η β r k₀ (α.2 : ℕ) (b.2 : ℕ)) (fun _ b => (weightFamily (α, b.2)).toBoundedStep)
    (fun _ b => (weightFamily (α, b.2)).le_one) hnm (Q := fun _ _ => modulus7) (fun _ _ => hLogAuxQLeTRoot) (Q' := fun _ => Q)
    (fun _ b => weightFamily (α, b.2)) (fun _ _ _ => hWeightProductBound) (fun _ => hTauQ2) (o := PrimePowerApproximation.lowDigitSum sc 5) ho
  have hScaledAtomEstimate := saturated_lift_transfer_cert hScaled8 threePoints_injective le_rfl (by push_cast; linarith) hZeroOnePair hCoordBounds (segmentScale h β r) hTLeScaledT hScaledTLeG
    (roundingRadius h β r sc) hCeilLeGFourth _ ho fun i => scaled_stack_transfer_cert hScaled8 (some (threePoints i)) (hnd i) ((shiftedLevelCount β r : ℝ≥0)⁻¹)
      (2 * r : ℝ≥0) hCLogT (fun b : Unit × Fin (segmentDegree β r + 1) => weightFamily (α, b.2)) (Q' := fun _ => Q) (fun _ _ => hWeightProductBound)
      (fun _ => hTauQ2) (fun _ => hLogAuxQLeTRoot) hnm
  have he1 := MatrixBlockCertificate.twenty_div_T_le_digitSum hScaled8 hPowMono9
  refine ⟨MatrixBlockCertificate.full_mono_error hAtomEstimate ?_, TransferCertificate.pathApprox_mono hScaledAtomEstimate le_rfl le_rfl ?_⟩
  · linarith
  · linarith

end ZetaTheory.SieveParams.averagedWeightProfile
