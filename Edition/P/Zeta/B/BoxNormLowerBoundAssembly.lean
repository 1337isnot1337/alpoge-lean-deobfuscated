/- Reading edition
Combines earlier existence results to prove the box norm lower bound statement and a
related existential lower bound for squared box norms under harmonic balance hypotheses.
-/

module

public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.W.WeightRescalingDistanceTransfer
public import P.Zeta.T.ThreePointAndCardinalityFacts
public import P.Zeta.S.SquaredBoxNormLowerBound
public import P.Zeta.S.ShearedBoxFamilies

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.ShearedNodeEstimates.BoxNormLowerBound

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams

theorem box_norm_lower_bound : BoxNormLower.boxNormLowerStatement := by
  obtain ⟨widthBound, hK⟩ := WeightRescalingTransfer.exists_weight_rescaling_bound
  refine ⟨max widthBound 4000, 2, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U radius3 US zc modulus7 Q q₁ smallModulus _ _ _ _ hN hR hQBound30 hQOne hParam4 hY hLoLeLog hLogUpper _h₁ _h₂
    _h₃ hShift7 J v B' Z hPrimeQ
  have hScaleCondition : PrimePowerApproximation.isAdmissible2 sc := hR.env.prime_power_scale_of_bounds
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hLowDigitSumNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 5 := by unfold PrimePowerApproximation.lowDigitSum; exact Real.rpow_nonneg hTPos.le _
  have hn : 0 ≤ norm2 ((coordinateSetoid (some (threePoints v)) Q (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData)).Y
      (fun o => liftAdd (B' o) (Z o))) := dist_nonneg
  rcases isEmpty_or_nonempty Φ with hΦ | hΦ
  ·
    have hW : IsEmpty (GridParameters Φ β r) := by unfold GridParameters; infer_instance
    have hsum : (∑ x : GridParameters Φ β r, crossEnergy sc.n ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η)
        ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η)) = 0 := by
      rw [Finset.univ_eq_empty, Finset.sum_empty]
    rw [hsum, Real.sqrt_zero]
    linarith
  have hCardLeTPow : (Fintype.card (GridParameters Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hR.env.hMLePow
  have hLogLeTPow : Real.log modulus7 ≤ sc.T ^ (1 / 1000 : ℝ) := hLogUpper.trans hR.hUSLe
  have hQPos : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQ' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q := by
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hy | hy
    · have hTLeTSq : sc.T ≤ sc.T ^ 2 := by nlinarith
      have h2 : 10 * sc.Y ^ sc.n * sc.T     ≤ 10 * sc.Y ^ sc.n * sc.T ^ 2 :=
        mul_le_mul_of_nonneg_left hTLeTSq (by linarith)
      linarith
    · have h2 : sc.Y ^ sc.n * sc.T < 0 := mul_neg_of_neg_of_pos hy hTPos
      have h3 : 0 < sc.τ * Q := mul_pos sc.tauPos hQPos
      linarith
  obtain ⟨auxWitness, hAuxWitness⟩ := hK hN (hR.mono (le_max_left widthBound 4000)) hLoLeLog hLogUpper J
  have hX : Uniform2 (fun o => liftAdd (B' o) (Z o)) := TransferCertificate.nondegenerate_comp_balanced IsAdmissibleZeta.shiftAdd_isBalanced _ hPrimeQ
  have hl := BoxNormLower.profile_box_norm_estimate hN hScaleCondition hCardLeTPow J auxWitness hAuxWitness hQBound30 hQ' hLogLeTPow v _ hX
  have hOneLeDenom : (1 : ℝ) ≤ (shiftedLevelCount β r : ℝ) := by
    have := BoxNormLower.one_le_ceil_ratio hN
    unfold shiftedLevelCount
    exact_mod_cast (by omega : 1 ≤ segmentDegree β r + 2 * r)
  have hDenomPos : (0 : ℝ) < (shiftedLevelCount β r : ℝ) := by linarith
  have hδ : (shiftedLevelCount β r : ℝ) * PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt (Fintype.card (GridParameters Φ β r)) / (shiftedLevelCount β r : ℝ) =
      PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt (Fintype.card (GridParameters Φ β r)) := by
    rw [mul_assoc]
    exact mul_div_cancel_left₀ _ hDenomPos.ne'
  rw [hδ] at hl
  have hsq : Real.sqrt (Fintype.card (GridParameters Φ β r) : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) :=
    calc Real.sqrt (Fintype.card (GridParameters Φ β r) : ℝ) ≤ Real.sqrt (sc.T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hCardLeTPow
      _ = sc.T ^ (1 / 2000 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hTPos.le]
        norm_num
  have he1 : PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt (Fintype.card (GridParameters Φ β r) : ℝ) ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
    have hpos : 0 ≤ PrimePowerApproximation.lowDigitSum sc 1 := by unfold PrimePowerApproximation.lowDigitSum; exact Real.rpow_nonneg hTPos.le _
    calc PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt (Fintype.card (GridParameters Φ β r) : ℝ) ≤ PrimePowerApproximation.lowDigitSum sc 1 * sc.T ^ (1 / 2000 : ℝ) :=
          mul_le_mul_of_nonneg_left hsq hpos
      _ = sc.T ^ (-((1 / 3 : ℝ) ^ 1) + 1 / 2000) := by
          unfold PrimePowerApproximation.lowDigitSum
          rw [Real.rpow_add hTPos]
      _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = PrimePowerApproximation.lowDigitSum sc 5 := by unfold PrimePowerApproximation.lowDigitSum; rfl
  have hLowDigitSumDivLeSelf : PrimePowerApproximation.lowDigitSum sc 5 / (shiftedLevelCount β r : ℝ) ≤ PrimePowerApproximation.lowDigitSum sc 5 := div_le_self hLowDigitSumNonneg hOneLeDenom
  linarith

theorem exists_box_norm_sq_lower_bound : ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type}
    [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U radius3 US zc : ℝ} {modulus7 Q q₁ smallModulus : ℕ} [NeZero modulus7] [NeZero Q] [NeZero q₁] [NeZero smallModulus],
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 →
    4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * Q ≤ modulus7 → 4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * smallModulus ≤ q₁ →
    sc.T ^ C * smallModulus ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → radius3 ≤ Real.log modulus7 → Real.log modulus7 ≤ US →
    zc ≤ Real.log q₁ → zc ≤ Real.log smallModulus → radius3 ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : GridParameters Φ β r, w.VanishingWeights sc modulus7 ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η),
      ∀ (v : Fin 3) (B' : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q) (Z : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => smallModulus),
        Uniform2 (fun o => (B' o, Z o)) →
          ∑ x : GridParameters Φ β r, ZeroEstimates.crossEnergy sc.n ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η) ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η) ≤
            norm2 ((coordinateSetoid (some (threePoints v)) Q (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData)).Y
                    (fun o => liftAdd (B' o) (Z o))) ^ 2 + C * PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * (Fintype.card (GridParameters Φ β r) : ℝ) := by
  obtain ⟨c, C, hC⟩ := BoxNormLower.box_norm_sq_lower_of_lower box_norm_lower_bound
  refine ⟨c, C, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U radius3 US zc modulus7 Q q₁ smallModulus _ _ _ _ hN hR hQBound30 hq₁ hParam hY h₁ h₂ h₃ h₄ h₅ h₆
    J v B' Z hU
  have h := hC hN hR hQBound30 hq₁ hParam hY h₁ h₂ h₃ h₄ h₅ h₆ J v B' Z hU
  linarith

end ZetaTheory.SieveParams.ShearedNodeEstimates.BoxNormLowerBound
