/- Reading edition
Bounds the squared norm of stacked cell families by summed cross energies plus a
card·100eT term, compares small error terms with the sixth scale, and states the combined
box-parameter norm inequality.
-/

module
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.T.ThreePointAndCardinalityFacts
public import P.Zeta.S.SquaredBoxNormLowerBound
public import P.Zeta.T.ThreeLevelErrorAssembly
public import P.ZeroEstimates.W.WeightPairingNormEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.ShearedNodeEstimates.NestedShiftDistance

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams

namespace Bounds27

theorem choice_norm_smul {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ] (c : ℝ≥0) (y : StructuralData w Γ) :
    familyNorm (StructuralData.smul c y) = c * familyNorm y := by
  unfold familyNorm
  split_ifs with h
  · exact normOf_smul _ _
  · simp

theorem family_norm_nonneg {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ] (y : StructuralData w Γ) : 0 ≤ familyNorm y := by
  unfold familyNorm
  split_ifs
  · exact normOf_nonneg _
  · exact le_refl _

theorem stack_choice_norm_sq_le {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ}
    [NeZero q] {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ x, w.VanishingWeights sc q (a x)) :
    familyNorm (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData) ^ 2 ≤
      ∑ x, crossEnergy sc.n (a x) (a x) + (Fintype.card σ : ℝ) * (100 * sc.e * sc.T) := by
  have he := sc.tPowInvPos
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hCorrectedSumNonneg : 0 ≤ ∑ x, crossEnergy sc.n (a x) (a x) + (Fintype.card σ : ℝ) * (100 * sc.e * sc.T) :=
    add_nonneg (Finset.sum_nonneg fun x _ => crossEnergy_nonneg _ _ _)
      (mul_nonneg (Nat.cast_nonneg _) (by positivity))
  unfold familyNorm
  split_ifs with h
  · obtain ⟨hU, hI⟩ := (nondegenerate_family_iff (E := fun x o => h.choose o x)).mp h.choose_spec
    have hx : ∀ x, ((J x).toRationalApproximantFamily.toStructuralData.Y fun o => h.choose o x).mean2 = 0 ∧
        Invariant2 (fun o => h.choose o x) ((J x).toRationalApproximantFamily.toStructuralData.Y fun o => h.choose o x) :=
      fun x => ⟨(J x).toRationalApproximantFamily.toStructuralData.mean _ (hU x), (J x).toRationalApproximantFamily.toStructuralData.fix _ (hU x)⟩
    obtain ⟨-, hn, -⟩ := splitPowerCoordinates hI hx hx
    have hper : ∀ x, norm2 ((J x).toRationalApproximantFamily.toStructuralData.Y fun o => h.choose o x) ^ 2 ≤
        crossEnergy sc.n (a x) (a x) + 100 * sc.e * sc.T := fun x => by
      have h2 := (abs_le.mp (Setup2.VanishingWeights.normSq_sub_crossEnergy_le w (J x) (hU x))).2
      change norm2 ((J x).Y fun o => h.choose o x) ^ 2 ≤ _
      linarith
    show norm2 (coneSum Finset.univ fun x => (J x).toRationalApproximantFamily.toStructuralData.Y fun o => h.choose o x) ^ 2 ≤ _
    rw [hn]
    calc ∑ x, norm2 ((J x).toRationalApproximantFamily.toStructuralData.Y fun o => h.choose o x) ^ 2
        ≤ ∑ x, (crossEnergy sc.n (a x) (a x) + 100 * sc.e * sc.T) := Finset.sum_le_sum fun x _ => hper x
      _ = ∑ x, crossEnergy sc.n (a x) (a x) + (Fintype.card σ : ℝ) * (100 * sc.e * sc.T) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · simpa using hCorrectedSumNonneg

theorem coordinate_stack_norm_sq_le {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q Q : ℕ} [NeZero q] [NeZero Q] {a : GridParameters Φ β r → ℕ → ℝ → ℝ≥0} (J : ∀ x : GridParameters Φ β r, w.VanishingWeights sc q (a x))
    (v : IntegralProjectivePoint) (X : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q) (hX : Uniform2 X) :
    norm2 ((coordinateSetoid v Q (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData)).Y X) ^ 2 ≤
      ∑ x, crossEnergy sc.n (a x) (a x) + (Fintype.card (GridParameters Φ β r) : ℝ) * (100 * sc.e * sc.T) := by
  rw [← unselectedFactor_eq_normFromZero _ X hX]
  set P := StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData with hP
  have hle : familyNorm (coordinateSetoid (β := β) v Q P) ≤ familyNorm P := by
    unfold coordinateSetoid
    rw [choice_norm_smul]
    have h1 := GradedFlag.unselectedFactor_pushed_le (q' := fun _ : GridParameters Φ β r => Q) v (2 * r : ℝ≥0)
      (StructuralData.smul (shiftedLevelCount β r : ℝ≥0) P)
    rw [choice_norm_smul] at h1
    by_cases hρ : (shiftedLevelCount β r : ℝ≥0) = 0
    · rw [hρ, inv_zero, NNReal.coe_zero, zero_mul]
      exact family_norm_nonneg _
    · calc ((shiftedLevelCount β r : ℝ≥0)⁻¹ : ℝ≥0) * familyNorm _ ≤ ((shiftedLevelCount β r : ℝ≥0)⁻¹ : ℝ≥0) * ((shiftedLevelCount β r : ℝ≥0) * familyNorm P) :=
            mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg _)
        _ = familyNorm P := by
            rw [← mul_assoc, NNReal.coe_inv, inv_mul_cancel₀ (by exact_mod_cast hρ), one_mul]
  calc familyNorm (coordinateSetoid v Q P) ^ 2 ≤ familyNorm P ^ 2 := pow_le_pow_left₀ (family_norm_nonneg _) hle 2
    _ ≤ _ := stack_choice_norm_sq_le J

theorem hundred_e_T_le_scale_six_sq {sc : InfiniteDepthScaling} (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) : 100 * sc.e * sc.T ≤ PrimePowerApproximation.lowDigitSum sc 6 ^ 2 := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos4 : 0 < sc.T := by linarith
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  have he0 := sc.tPowInvPos
  have he : sc.e ≤ sc.T ^ (-20 : ℝ) := hScaled8.2.2
  have hsq : sc.T ^ (2 : ℝ) = sc.T * sc.T := by rw [Real.rpow_two, sq]
  have h1 : 100 * sc.e * sc.T ≤ sc.T ^ (-20 : ℝ) * sc.T ^ (2 : ℝ) := by
    rw [hsq]
    have ha : sc.e * sc.T * 100 ≤ sc.e * sc.T * sc.T := mul_le_mul_of_nonneg_left hT (by positivity)
    have hb : sc.e * (sc.T * sc.T) ≤ sc.T ^ (-20 : ℝ) * (sc.T * sc.T) :=
      mul_le_mul_of_nonneg_right he (by positivity)
    nlinarith [ha, hb]
  have h2 : sc.T ^ (-20 : ℝ) * sc.T ^ (2 : ℝ) = sc.T ^ (-18 : ℝ) := by
    rw [← Real.rpow_add hTPos4]; norm_num
  have h3 : PrimePowerApproximation.lowDigitSum sc 6 ^ 2 = sc.T ^ (-((1 / 3 : ℝ) ^ 6) * 2) := by
    unfold PrimePowerApproximation.lowDigitSum
    rw [← Real.rpow_natCast, ← Real.rpow_mul hTPos4.le]
    norm_num
  rw [h3]
  calc 100 * sc.e * sc.T ≤ sc.T ^ (-18 : ℝ) := h1.trans h2.le
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)

theorem scale_one_mul_sqrt_le_scale_five {sc : InfiniteDepthScaling} {M : ℝ} (hT : 1 ≤ sc.T) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ)) :
    PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt M ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
  have hTPos4 : 0 < sc.T := by linarith
  have hs : Real.sqrt M ≤ sc.T ^ (1 / 2000 : ℝ) := by
    calc Real.sqrt M ≤ Real.sqrt (sc.T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hM
      _ = sc.T ^ (1 / 2000 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hTPos4.le]; norm_num
  have he1 : 0 ≤ PrimePowerApproximation.lowDigitSum sc 1 := by unfold PrimePowerApproximation.lowDigitSum; positivity
  calc PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt M ≤ PrimePowerApproximation.lowDigitSum sc 1 * sc.T ^ (1 / 2000 : ℝ) := mul_le_mul_of_nonneg_left hs he1
    _ = sc.T ^ (-((1 / 3 : ℝ) ^ 1) + 1 / 2000) := by unfold PrimePowerApproximation.lowDigitSum; rw [Real.rpow_add hTPos4]
    _ ≤ PrimePowerApproximation.lowDigitSum sc 5 := by unfold PrimePowerApproximation.lowDigitSum; exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

end Bounds27

def combinedBoxParametersStatement : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U radius3 US zc : ℝ} {modulus7 Q factorSize Q₂ smallModulus : ℕ} [NeZero modulus7] [NeZero Q] [NeZero factorSize] [NeZero Q₂] [NeZero smallModulus],
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 →
    4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * Q ≤ modulus7 → 4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * Q₂ ≤ factorSize →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h * sc.T ^ 2 * Q ≤ Q₂ →
    radius3 ≤ Real.log modulus7 → Real.log modulus7 ≤ US → radius3 ≤ Real.log factorSize → Real.log factorSize + 10 * Real.log sc.T ≤ US →
    ∀ J : ∀ x : GridParameters Φ β r, w.VanishingWeights sc modulus7 ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η), ∀ J₂ : ∀ x : GridParameters Φ β r, w.VanishingWeights sc factorSize ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η),
      ∀ (v : Fin 3) (A : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q₂) (B' : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q)
          (Z : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => smallModulus), Uniform2 (fun o => (A o, (B' o, Z o))) →
          norm2 ((coordinateSetoid (some (threePoints v)) Q (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData)).Y (fun o => liftAdd (B' o) (Z o))) ^ 2 ≤ norm2 ((coordinateSetoid (some (threePoints v)) Q₂ (StructuralData.stack fun x => (J₂ x).toRationalApproximantFamily.toStructuralData)).Y A) ^ 2 + C * PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * (Fintype.card (GridParameters Φ β r) : ℝ)

theorem exists_uniform_approximation_bounds : combinedBoxParametersStatement := by
  obtain ⟨c₁, hK⟩ := WeightRescalingTransfer.exists_weight_rescaling_bound
  refine ⟨max c₁ 729, 9, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U radius3 US zc modulus7 Q factorSize Q₂ smallModulus _ _ _ _ _ hN hR hQLeAux hFQTwoLeCeilY hY hQ₂ hl₁ hl₂ hMThree hRange
    J J₂ v A B' Z hU
  have hScaled8 : PrimePowerApproximation.isAdmissible2 sc := hR.env.prime_power_scale_of_bounds
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hWideCardNonneg : (0 : ℝ) ≤ (Fintype.card (GridParameters Φ β r) : ℝ) := Nat.cast_nonneg _
  have hDigitSumSqNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 6 ^ 2 := sq_nonneg _
  have hPairNondegenerate : Uniform2 fun o => (B' o, Z o) := TransferCertificate.nondegenerate_comp_balanced TransferCertificate.snd_isBalanced _ hU
  have hX : Uniform2 fun o => liftAdd (B' o) (Z o) := by
    have h0 := nondegenerate_add_comp (q := fun _ : GridParameters Φ β r => Q) hPairNondegenerate (fun d α => ((d α).val : ZMod Q))
    exact h0
  have hXEstimate := Bounds27.coordinate_stack_norm_sq_le J (some (threePoints v)) _ hX
  have hMulLeftBound := mul_le_mul_of_nonneg_left (Bounds27.hundred_e_T_le_scale_six_sq hScaled8) hWideCardNonneg
  have hStepSumNonneg : 0 ≤ ∑ x : GridParameters Φ β r, crossEnergy sc.n ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η)
      ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η) := Finset.sum_nonneg fun _ _ => crossEnergy_nonneg _ _ _
  suffices hStepSumBound : ∑ x : GridParameters Φ β r, crossEnergy sc.n ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η)
      ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η) ≤
      norm2 ((coordinateSetoid (some (threePoints v)) Q₂ (StructuralData.stack fun x => (J₂ x).toRationalApproximantFamily.toStructuralData)).Y A) ^ 2 +
        8 * PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * (Fintype.card (GridParameters Φ β r) : ℝ) by
    have hCardMulDigitSumSqEq : (Fintype.card (GridParameters Φ β r) : ℝ) * PrimePowerApproximation.lowDigitSum sc 6 ^ 2 =
        PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * (Fintype.card (GridParameters Φ β r) : ℝ) := mul_comm _ _
    nlinarith [hXEstimate, hMulLeftBound, hStepSumBound, hCardMulDigitSumSqEq]
  rcases isEmpty_or_nonempty Φ with hΦ | hΦ
  · have hE : ∑ x : GridParameters Φ β r, crossEnergy sc.n ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η)
        ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η) = 0 := by
      rw [Finset.univ_eq_empty, Finset.sum_empty]
    rw [hE]
    positivity
  have hOneLeFactor : (1 : ℝ) ≤ shiftedLevelCount β r := by
    have h1 := BoxNormLower.one_le_ceil_ratio hN
    unfold shiftedLevelCount
    exact_mod_cast le_trans h1 (Nat.le_add_right _ _)
  have hR₁ := hR.mono (le_max_left c₁ 729)
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT5
  obtain ⟨weights, hApproxDist⟩ := hK hN hR₁ hMThree (by linarith) J₂
  have hOneLeH : 1 ≤ h := le_trans (one_le_pow₀ hOneLeT5) hR.env.threshold_le_half
  have hOneLeTSq : 1 ≤ sc.T ^ 2 := one_le_pow₀ hOneLeT5
  have hQNonneg : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hOneLeHMulTSq : 1 ≤ h * sc.T ^ 2 := one_le_mul_of_one_le_of_one_le hOneLeH hOneLeTSq
  have hQLeQTwo : (Q : ℝ) ≤ Q₂ := by nlinarith [mul_le_mul_of_nonneg_right hOneLeHMulTSq hQNonneg]
  have hTauQLeTauQTwo : sc.τ * Q ≤ sc.τ * Q₂ := mul_le_mul_of_nonneg_left hQLeQTwo sc.tauPos.le
  have hYPowTLeTauQTwo : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q₂ := by
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hOneLeScale10 | hOneLeScale10
    · have hTLeTSq : sc.T ≤ sc.T ^ 2 := by nlinarith
      have : 10 * sc.Y ^ sc.n * sc.T ≤ 10   * sc.Y ^ sc.n * sc.T ^ 2 :=
        mul_le_mul_of_nonneg_left hTLeTSq (by positivity)
      linarith
    · have h1 : 10 * sc.Y ^ sc.n * sc.T < 0 := by nlinarith
      have h2 : 0 ≤ sc.τ * Q₂ := mul_nonneg sc.tauPos.le (Nat.cast_nonneg _)
      linarith
  have hLogCeilYBound : Real.log factorSize ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith [hR.hUSLe]
  have hA : Uniform2 A := TransferCertificate.nondegenerate_comp_balanced TransferCertificate.fst_isBalanced _ hU
  have hl := BoxNormLower.profile_box_norm_estimate hN hScaled8 hR.env.hMLePow J₂ weights hApproxDist hFQTwoLeCeilY hYPowTLeTauQTwo hLogCeilYBound v A hA
  have hFactorNeZero : (shiftedLevelCount β r : ℝ) ≠ 0 := by positivity
  have hδ : (shiftedLevelCount β r : ℝ) * PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt (Fintype.card (GridParameters Φ β r)) / (shiftedLevelCount β r : ℝ) =
      PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt (Fintype.card (GridParameters Φ β r)) := by field_simp
  have hScaleEstimate := Bounds27.scale_one_mul_sqrt_le_scale_five hOneLeT5 hR.env.hMLePow
  have hLowDigitSumFiveNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 5 := by unfold PrimePowerApproximation.lowDigitSum; positivity
  have hLowDigitSumDivLeSelf : PrimePowerApproximation.lowDigitSum sc 5 / (shiftedLevelCount β r : ℝ) ≤ PrimePowerApproximation.lowDigitSum sc 5 := div_le_self hLowDigitSumFiveNonneg hOneLeFactor
  rw [hδ] at hl
  set G : ℝ := ∑ x : GridParameters Φ β r, crossEnergy sc.n ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η)
      ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η) with hGEq2
  set M : ℝ := (Fintype.card (GridParameters Φ β r) : ℝ) with hMDef
  set x₂ : ℝ := norm2 ((coordinateSetoid (some (threePoints v)) Q₂ (StructuralData.stack fun x => (J₂ x).toRationalApproximantFamily.toStructuralData)).Y A) with hx₂
  have ha : Real.sqrt G - 2 * PrimePowerApproximation.lowDigitSum sc 5 ≤ x₂ := by linarith
  have hs := BoxNormLower.sq_sub_two_mul_le_sq_of_sub_le (Real.sqrt_nonneg G) (by positivity) ha
  rw [Real.sq_sqrt hStepSumNonneg] at hs
  have hB : G ≤ Θ * M := BoxNormLower.profile_family_energy_bound hR J
  have hThetaNonneg : 0 ≤ Θ := le_trans (Nat.cast_nonneg _) hR.hSizeLeTheta
  have hM1 : (1 : ℝ) ≤ M := by
    rw [hMDef]
    exact_mod_cast Fintype.card_pos
  have hsN : Real.sqrt G ≤ (1 + Θ) * M := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hThetaMulFiveLeSixSq : Θ * PrimePowerApproximation.lowDigitSum sc 5 ≤ PrimePowerApproximation.lowDigitSum sc 6 ^ 2 :=
    BoxNormLower.theta_mul_scale_five_le_scale_six_sq (le_max_right _ _) hR.env.powerBound2
  have hLowDigitFiveLeSixSq : PrimePowerApproximation.lowDigitSum sc 5 ≤ PrimePowerApproximation.lowDigitSum sc 6 ^ 2 := by
    have := BoxNormLower.theta_mul_scale_five_le_scale_six_sq (Θ := 1) (sc := sc) (c := 729) le_rfl (by rw [one_pow]; exact hOneLeT5)
    simpa using this
  have hSqrtGDigitSumBound : 2 * Real.sqrt G * (2 * PrimePowerApproximation.lowDigitSum sc 5) ≤ 8 * PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * M := by
    have h3 : 2 * Real.sqrt G * (2 * PrimePowerApproximation.lowDigitSum sc 5) ≤ 2 * ((1 + Θ) * M) * (2 * PrimePowerApproximation.lowDigitSum sc 5) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h4 : 2 * ((1 + Θ) * M) * (2 * PrimePowerApproximation.lowDigitSum sc 5) = 4 * M * (PrimePowerApproximation.lowDigitSum sc 5 + Θ * PrimePowerApproximation.lowDigitSum sc 5) := by ring
    have h5 : 4 * M * (PrimePowerApproximation.lowDigitSum sc 5 + Θ * PrimePowerApproximation.lowDigitSum sc 5) ≤ 4 * M * (2 * PrimePowerApproximation.lowDigitSum sc 6 ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hDigitSumProductEq : 4 * M * (2 * PrimePowerApproximation.lowDigitSum sc 6 ^ 2) = 8 * PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * M := by ring
    linarith
  linarith

end ZetaTheory.SieveParams.ShearedNodeEstimates.NestedShiftDistance
