/- Reading edition
Proves elementary power bounds for very large T and a statement that shifted box cell sums
lie within a constant multiple of the fifth error scale of each other.
-/

module
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.L.LayerFamilyLiftExistence
public import P.Zeta.W.WeightedPushedFamilyValuation
public import P.Zeta.S.ScaledStackTransferCertificate
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.C.CoarseToFineDistanceTransfer
public import P.Zeta.N.NormalizedWeightProfileBounds
public import P.Zeta.B.BinomialShiftConeInvariance

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.ShearedNodeEstimates.NestedShiftDistance.ShiftedBoxDistance

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams

private theorem is_decreasing_profile_smul8 {n : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : ZeroEstimates.IsDecreasingProfile n b) (t : ℝ≥0) :
    ZeroEstimates.IsDecreasingProfile n (t • b) := by
  obtain ⟨hm, ⟨B, hB⟩, ha, hz⟩ := hb
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (ha m μ) (by positivity)
  · rw [Pi.smul_apply, hz m hm', _root_.smul_zero]

private theorem four_le_rpow_two_thousandth {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) : (4 : ℝ) ≤ T ^ ((1 : ℝ) / 2000) := by
  have h1 : (4 : ℝ) ^ (2000 : ℕ) ≤ T :=
    le_trans (le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (4 : ℝ) ≤ 10) 2000)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 2000 ≤ 5000))) hT
  have h2 : ((4 : ℝ) ^ (2000 : ℕ)) ^ ((1 : ℝ) / 2000) = 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  calc (4 : ℝ) = ((4 : ℝ) ^ (2000 : ℕ)) ^ ((1 : ℝ) / 2000) := h2.symm
    _ ≤ T ^ ((1 : ℝ) / 2000) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)

private theorem le_rpow_two_thousandth_of_pow_le2 {x T : ℝ} (hx : 0 ≤ x) (h : x ^ 2000 ≤ T) : x ≤ T ^ ((1 : ℝ) / 2000) := by
  have := Real.rpow_le_rpow (pow_nonneg hx 2000) h (by norm_num : (0 : ℝ) ≤ 1 / 2000)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hx, show ((2000 : ℕ) : ℝ) * (1 / 2000) = 1 by norm_num,
    Real.rpow_one] at this

private theorem rpow_thousandth_eq_sq {T : ℝ} (hT : 0 ≤ T) : T ^ ((1 : ℝ) / 1000) = (T ^ ((1 : ℝ) / 2000)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hT]
  norm_num

private theorem scale_five_le_one_tenth {sc : InfiniteDepthScaling} (hT : (10 : ℝ) ^ 5000 ≤ sc.T) : PrimePowerApproximation.lowDigitSum sc 5 ≤ 1 / 10 := by
  have hTPos4 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have h1 : (10 : ℝ) ^ (243 : ℕ) ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 243 ≤ 5000)) hT
  have h2 : ((10 : ℝ) ^ (243 : ℕ)) ^ ((1 / 3 : ℝ) ^ 5) = 10 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hTenLeTPow : (10 : ℝ) ≤ sc.T ^ ((1 / 3 : ℝ) ^ 5) := by
    calc (10 : ℝ) = ((10 : ℝ) ^ (243 : ℕ)) ^ ((1 / 3 : ℝ) ^ 5) := h2.symm
      _ ≤ sc.T ^ ((1 / 3 : ℝ) ^ 5) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have h3 : (sc.T ^ ((1 / 3 : ℝ) ^ 5))⁻¹ ≤ (10 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hTenLeTPow
  rw [PrimePowerApproximation.lowDigitSum, Real.rpow_neg hTPos4.le]
  linarith

def shiftedBoxDistanceStatement : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U radius3 US zc : ℝ} {modulus7 Q factorSize Q₂ : ℕ} [NeZero modulus7] [NeZero Q] [NeZero factorSize] [NeZero Q₂],
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 →
    4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * Q ≤ modulus7 → 4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * Q₂ ≤ factorSize →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h * sc.T ^ 2 * Q ≤ Q₂ →
    radius3 ≤ Real.log modulus7 → Real.log modulus7 ≤ US → radius3 ≤ Real.log factorSize → Real.log factorSize ≤ US →
    ∀ (J : ∀ x : GridParameters Φ β r, w.VanishingWeights sc modulus7 (ZetaTheory.SieveParams.averagedWeightProfile.segmentStepProfile h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)))
      (J₂ : ∀ x : GridParameters Φ β r, w.VanishingWeights sc factorSize (ZetaTheory.SieveParams.averagedWeightProfile.segmentStepProfile h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))) (v : Fin 3)
      (B₂ : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q₂) (B : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q),
      Uniform2 (fun o => (B₂ o, B o)) →
      dist ((GradedFlag.pushNodeFamily (fun _ : GridParameters Φ β r => Q₂) (some (threePoints v)) (2 * r : ℝ≥0)
              (GradedFlag.weightedStackFamily (2 * r : ℝ≥0) J₂)).Y B₂ ⊞₂
            (GradedFlag.pushNodeFamily (fun _ : GridParameters Φ β r => Q) (some (threePoints v)) (2 * r : ℝ≥0)
              (GradedFlag.weightedStackFamily (2 * r : ℝ≥0) J)).Y B)
        ((GradedFlag.pushNodeFamily (fun _ : GridParameters Φ β r => Q₂) (some (threePoints v)) (2 * r : ℝ≥0)
              (GradedFlag.weightedStackFamily (2 * r : ℝ≥0) J₂)).Y B₂ ⊞₂
            (GradedFlag.pushNodeFamily (fun _ : GridParameters Φ β r => Q₂) (some (threePoints v)) (2 * r : ℝ≥0)
              (GradedFlag.weightedStackFamily (2 * r : ℝ≥0) J₂)).Y (fun o => liftAdd (B₂ o) (B o))) ≤ C * PrimePowerApproximation.lowDigitSum sc 5

theorem shifted_box_distance_bound : shiftedBoxDistanceStatement := by
  refine ⟨2000, 25, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U radius3 US zc modulus7 Q factorSize Q₂ _ _ _ _ hN hR hQLeAux hFQTwoLeCeilY hScaledYBound hQLe hlo hLogQLe hLogBoundAux hLogCeilYLe
    J J₂ v B₂ B hB
  have hT := hR.env.prime_power_scale_of_bounds
  have hTLarge : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have hTGeOne : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hTLarge
  have hTPos4 : 0 < sc.T := lt_of_lt_of_le one_pos hTGeOne
  have hFifthBound := four_le_rpow_two_thousandth hTLarge
  have hε := scale_five_le_one_tenth hTLarge
  clear hTLarge
  have hss := rpow_thousandth_eq_sq hTPos4.le
  have hThetaNonneg : (0 : ℝ) ≤ Θ := le_trans (Nat.cast_nonneg _) hR.hSizeLeTheta
  have hThetaLe : Θ ≤ sc.T ^ ((1 : ℝ) / 2000) := le_rpow_two_thousandth_of_pow_le2 hThetaNonneg hR.env.powerBound2
  have hRLeWeight : (r : ℝ) ≤ segmentDegree β r := by
    have hRLeDiv : (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ hN.betaPos]
      linarith [mul_le_mul_of_nonneg_left (show β ≤ 60 by linarith [hN.beta_le_one_twentieth]) (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    exact hRLeDiv.trans (Nat.le_ceil _)
  have hr1 : (segmentDegree β r : ℝ) ≤ sc.T ^ ((1 : ℝ) / 2000) := hR.hSizeLeTheta.trans hThetaLe
  have hsq : 3 * sc.T ^ ((1 : ℝ) / 2000) + 1 ≤ (sc.T ^ ((1 : ℝ) / 2000)) ^ 2 := by
    rw [sq]
    have := mul_le_mul_of_nonneg_right hFifthBound (show (0 : ℝ) ≤ sc.T ^ ((1 : ℝ) / 2000) by linarith)
    linarith
  have hc : ((1 : ℝ≥0) : ℝ) + segmentDegree β r + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T ^ ((1 : ℝ) / 1000) := by
    rw [hss]
    push_cast
    linarith
  have hρ : (segmentDegree β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T ^ ((1 : ℝ) / 1000) := by
    have : (0 : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by positivity
    linarith
  have hM : (Fintype.card (GridParameters Φ β r) : ℝ) ≤ sc.T ^ ((1 : ℝ) / 1000) := hR.env.hMLePow
  have hOneLeG : (1 : ℝ) ≤ sc.G := le_trans hTGeOne sc.threshold_le_half
  have hΛ : sc.G ^ 1000 ≤ sc.ω.Λ := le_trans (pow_le_pow_right₀ hOneLeG (by norm_num)) hR.env.lambdaLower2
  have hh : 0 < h := hN.h_pos
  have hTauPos : 0 < sc.τ := sc.tauPos
  have hOneLeHTau : 1 ≤ h * sc.τ :=
    calc (1 : ℝ) = h * h⁻¹ := (mul_inv_cancel₀ hh.ne').symm
      _ ≤ h * sc.τ := mul_le_mul_of_nonneg_left hR.env.hLowScale hh.le
  have hOneLeH : 1 ≤ h := le_trans (one_le_pow₀ hTGeOne) hR.env.threshold_le_half
  have hOneLeQ : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q)
  have hOneLeQTwo2 : (1 : ℝ) ≤ Q₂ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q₂)
  have hQLeQTwo : (Q : ℝ) ≤ Q₂ :=
    le_trans (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hOneLeH (one_le_pow₀ hTGeOne))) hQLe
  have hQLeScaled : (Q : ℝ) ≤ sc.τ / sc.T * Q₂ :=
    calc (Q : ℝ) ≤ sc.T * Q := le_mul_of_one_le_left (by positivity) hTGeOne
      _ ≤ (h * sc.τ) * (sc.T * Q) := le_mul_of_one_le_left (by positivity) hOneLeHTau
      _ = sc.τ / sc.T * (h * sc.T ^ 2 * Q) := by
        rw [div_mul_eq_mul_div, eq_div_iff hTPos4.ne']
        ring
      _ ≤ sc.τ / sc.T * Q₂ := mul_le_mul_of_nonneg_left hQLe (by positivity)
  have hTenYPowLe : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q := by
    have hTauQNonneg : 0 ≤ sc.τ * (Q : ℝ) := by positivity
    rcases le_total 0 (10 * sc.Y ^ sc.n) with ha | ha
    · exact (mul_le_mul_of_nonneg_left (le_self_pow₀ hTGeOne (by norm_num : 2 ≠ 0)) ha).trans hScaledYBound
    · exact (mul_nonpos_iff.2 (Or.inr ⟨ha, hTPos4.le⟩)).trans hTauQNonneg
  have hq : 10 * sc.Y ^ sc.n ≤ sc.τ / sc.T * Q := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hTPos4]
    exact hTenYPowLe
  have hScaledYLeTauQTwo : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q₂ := hTenYPowLe.trans (mul_le_mul_of_nonneg_left hQLeQTwo hTauPos.le)
  have hLogQAuxLe : Real.log modulus7 ≤ sc.T ^ ((1 : ℝ) / 1000) := hLogQLe.trans hR.hUSLe
  have hLogCeilYLeT : Real.log factorSize ≤ sc.T ^ ((1 : ℝ) / 1000) := hLogCeilYLe.trans hR.hUSLe
  have hfac : (1 : ℝ) ≤ 4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (by linarith [(Nat.cast_nonneg (segmentDegree β r) : (0 : ℝ) ≤ segmentDegree β r)])) (one_le_pow₀ hTGeOne)
  have hLogQLeT : Real.log Q ≤ sc.T ^ ((1 : ℝ) / 1000) :=
    (Real.log_le_log (by positivity) (le_trans (le_mul_of_one_le_left (by positivity) hfac) hQLeAux)).trans hLogQAuxLe
  have hLogQTwoLeT : Real.log Q₂ ≤ sc.T ^ ((1 : ℝ) / 1000) :=
    (Real.log_le_log (by positivity) (le_trans (le_mul_of_one_le_left (by positivity) hfac) hFQTwoLeCeilY)).trans hLogCeilYLeT
  have hWeightCube := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) ≤ 4) (segmentDegree β r)
  have h3 : 3 ^ segmentDegree β r * (segmentDegree β r + 1) * (Q : ℝ) * sc.T ^ 10 ≤ modulus7 := by
    have hp : (0 : ℝ) ≤ ((segmentDegree β r : ℝ) + 1) * sc.T ^ 10 * Q := by positivity
    calc 3 ^ segmentDegree β r * (segmentDegree β r + 1) * (Q : ℝ) * sc.T ^ 10 = 3 ^ segmentDegree β r * (((segmentDegree β r : ℝ) + 1) * sc.T ^ 10 * Q) := by
          ring
      _ ≤ 4 ^ segmentDegree β r * (((segmentDegree β r : ℝ) + 1) * sc.T ^ 10 * Q) := mul_le_mul_of_nonneg_right hWeightCube hp
      _ = 4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * Q := by ring
      _ ≤ modulus7 := hQLeAux
  have hScaledQTwoLeCeilY : 3 ^ segmentDegree β r * (segmentDegree β r + 1) * (Q₂ : ℝ) * sc.T ^ 10 ≤ factorSize := by
    have hp : (0 : ℝ) ≤ ((segmentDegree β r : ℝ) + 1) * sc.T ^ 10 * Q₂ := by positivity
    calc 3 ^ segmentDegree β r * (segmentDegree β r + 1) * (Q₂ : ℝ) * sc.T ^ 10 = 3 ^ segmentDegree β r * (((segmentDegree β r : ℝ) + 1) * sc.T ^ 10 * Q₂) := by
          ring
      _ ≤ 4 ^ segmentDegree β r * (((segmentDegree β r : ℝ) + 1) * sc.T ^ 10 * Q₂) := mul_le_mul_of_nonneg_right hWeightCube hp
      _ = 4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * Q₂ := by ring
      _ ≤ factorSize := hFQTwoLeCeilY
  have hCoeffAbs : ∀ u : ℤ, some (threePoints v) = some u → |u| ≤ 2 := by
    intro u hu
    have hu' : u = threePoints v := (Option.some_injective _ hu).symm
    subst hu'
    fin_cases v <;> norm_num [threePoints]
  have hst : ∀ α : GridParameters Φ β r, ZeroEstimates.IsDecreasingProfile sc.n (averagedWeightProfile.segmentStepProfile h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ)) :=
    fun α => NormalizedProfileBounds.weights_isDecreasingProfile hN hR.r_le _ _
  have hg : ∀ (α : GridParameters Φ β r) (m : ℕ) (μ : ℝ), averagedWeightProfile.segmentStepProfile h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ) m μ ≤ 1 :=
    fun α m μ => NormalizedProfileBounds.weights_le_one hN _ _ m μ
  have hFlagCeil := GradedFlag.pushed_family_full_valuation (Φ := Φ × Fin (r + 1)) (r := segmentDegree β r) (Q := fun _ => factorSize)
    (Q' := fun _ => Q₂) (g := fun α : GridParameters Φ β r => averagedWeightProfile.segmentStepProfile h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ)) hT
    (some (threePoints v)) hCoeffAbs (2 * r : ℝ≥0) hρ J₂ hst hg (fun _ _ => hScaledQTwoLeCeilY) (fun _ => hScaledYLeTauQTwo) (fun _ => hLogCeilYLeT) hM
  have hyS := GradedFlag.pushed_family_full_valuation (Φ := Φ × Fin (r + 1)) (r := segmentDegree β r) (Q := fun _ => modulus7)
    (Q' := fun _ => Q) (g := fun α : GridParameters Φ β r => averagedWeightProfile.segmentStepProfile h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ)) hT
    (some (threePoints v)) hCoeffAbs (2 * r : ℝ≥0) hρ J hst hg (fun _ _ => h3) (fun _ => hTenYPowLe) (fun _ => hLogQAuxLe) hM
  have hProductFamily := GradedFlag.Approximation15.scaled_stack_transfer_cert (Φ := Φ × Fin (r + 1)) (r := segmentDegree β r) (Q := fun _ => factorSize)
    (Q' := fun _ => Q₂) (g := fun α : GridParameters Φ β r => averagedWeightProfile.segmentStepProfile h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ)) hT
    (some (threePoints v)) hCoeffAbs 1 (2 * r : ℝ≥0) hc J₂ (fun _ _ => hScaledQTwoLeCeilY) (fun _ => hScaledYLeTauQTwo) (fun _ => hLogCeilYLeT) hM
  have hFlagAux := GradedFlag.Approximation15.scaled_stack_transfer_cert (Φ := Φ × Fin (r + 1)) (r := segmentDegree β r) (Q := fun _ => modulus7)
    (Q' := fun _ => Q) (g := fun α : GridParameters Φ β r => averagedWeightProfile.segmentStepProfile h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ)) hT
    (some (threePoints v)) hCoeffAbs 1 (2 * r : ℝ≥0) hc J (fun _ _ => h3) (fun _ => hTenYPowLe) (fun _ => hLogQAuxLe) hM
  have hGPowMono : sc.G ^ 20 ≤ sc.G ^ 30 := pow_le_pow_right₀ hOneLeG (by norm_num)
  have hProductFamilyMono := pathApprox_mono hProductFamily le_rfl hGPowMono le_rfl
  have hFamilyMono2 := pathApprox_mono hFlagAux le_rfl hGPowMono le_rfl
  have hCertificate : TransferCertificate.HasUniformPathApproximation (GradedFlag.pushNodeFamily (fun _ : GridParameters Φ β r => Q₂) (some (threePoints v)) (2 * r : ℝ≥0)
      (GradedFlag.weightedStackFamily (2 * r : ℝ≥0) J₂)) (sc.G ^ 4) (sc.G ^ 30) (1 / sc.T) := fun X hX => by
    have h := hProductFamilyMono X hX
    simp only [StructuralData.smul] at h
    rwa [one_smul] at h
  have hyR : TransferCertificate.HasUniformPathApproximation (GradedFlag.pushNodeFamily (fun _ : GridParameters Φ β r => Q) (some (threePoints v)) (2 * r : ℝ≥0)
      (GradedFlag.weightedStackFamily (2 * r : ℝ≥0) J)) (sc.G ^ 4) (sc.G ^ 30) (1 / sc.T) := fun X hX => by
    have h := hFamilyMono2 X hX
    simp only [StructuralData.smul] at h
    rwa [one_smul] at h
  have hFlagBound : ∀ φ, IsDecreasingTable sc.n (GradedFlag.weightedRowProfile (2 * r : ℝ≥0)
      (fun α : GridParameters Φ β r => averagedWeightProfile.segmentStepProfile h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ)) φ) :=
    fun φ i => is_decreasing_profile_smul8 (hst (φ, i)) _
  have key := CoarseFineTransfer.dist_coarse_fine_sum_le (σ := GridParameters Φ β r) (Q := fun _ => Q₂) (q := fun _ => Q) hT
    (τ' := sc.τ / sc.T) (by positivity) (div_le_self hTauPos.le hTGeOne) hM (fun _ => hq) (fun _ => hLogQLeT)
    (fun _ => hQLeScaled) (fun _ => hLogQTwoLeT) hΛ hε (by positivity) ((div_le_one hTPos4).2 hTGeOne)
    hCertificate hyR hFlagCeil hyS (fun P E E' hEqv => ShearInvariance.graded_flag_binomial_invariance P sc.n _ hFlagBound hEqv _) hB
  have he1 : PrimePowerApproximation.lowDigitSum sc 1 ≤ PrimePowerApproximation.lowDigitSum sc 5 :=
    Real.rpow_le_rpow_of_exponent_le hTGeOne (by norm_num)
  have hInvTLe : 1 / sc.T ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
    have := Real.rpow_le_rpow_of_exponent_le hTGeOne (by norm_num : (-1 : ℝ) ≤ -((1 / 3 : ℝ) ^ 5))
    rw [Real.rpow_neg_one] at this
    rw [one_div]
    exact this
  refine key.trans ?_
  push_cast
  linarith

end ZetaTheory.SieveParams.ShearedNodeEstimates.NestedShiftDistance.ShiftedBoxDistance
