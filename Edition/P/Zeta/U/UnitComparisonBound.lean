/- Reading edition
Shows that the three-point combination of approximating states is close to the unit state
within error proportional to the square root of the size of the larger index set, by
combining two external estimates.
-/

module
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.W.WideScaleStackComparison
public import P.Zeta.W.WideScaleLocalShiftReduction
public import P.Zeta.A.ActionComparisonCalculus

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells

def unitComparisonClaim : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U radius3 US zc : ℝ} {modulus7 Q Q₂ : ℕ} [NeZero modulus7] [NeZero Q] [NeZero Q₂] {R₀ : ℕ},
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 →
    4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * Q ≤ modulus7 → h * sc.T ^ 2 * Q₂ ≤ Q → radius3 ≤ Real.log modulus7 →
    Real.log modulus7 ≤ US → 2 * Real.log modulus7 ≤ sc.T ^ (1 / 1000 : ℝ) → zc ≤ Real.log Q₂ → radius3 ≤ Real.log Q₂ → Real.log Q₂ ≤ US →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q₂ →
    scaledHeight2 h * shiftedLevelCount β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ x : GridParameters Φ β r, w.VanishingWeights sc modulus7 ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η),
      (∀ J₂ : ∀ x : GridParameters Φ β r, w.VanishingWeights sc Q₂ ((excessWeightFamily (β := β) h η k₀ x).toBoundedStep h η),
        Le liftAdd (threePointCombination h Q R₀ (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData)) (StructuralData.stack fun x => (J₂ x).toRationalApproximantFamily.toStructuralData)
          ((C * PrimePowerApproximation.lowDigitSum sc 6 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (GridParameters Φ β r)))) ∧
      Le liftAdd (threePointCombination h Q R₀ (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData))
        (StructuralData.scaledPartitionFamily 1 : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q₂)) (C * PrimePowerApproximation.lowDigitSum sc 6 * Real.sqrt (Fintype.card (GridParameters Φ β r))) ∧
      Le (fun a d => liftAdd a (-d)) (threePointCombination h Q R₀ (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData))
        (StructuralData.scaledPartitionFamily 1 : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q₂)) (C * PrimePowerApproximation.lowDigitSum sc 6 * Real.sqrt (Fintype.card (GridParameters Φ β r)))

theorem unit_comparison : unitComparisonClaim := by
  obtain ⟨c₁, C₁, h₁⟩ := WideScaleStackReduction.wide_scale_stack_comparison_bound
  obtain ⟨c₂, C₂, h₂⟩ := WideScaleStackReduction.wide_scale_local_shift_bound
  refine ⟨max c₁ c₂, max (max C₁ C₂) 0, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U radius3 US zc modulus7 Q Q₂ _ _ _ R₀ hN hR hQLeAux hQ hQAux hQTwoBound hL2 hInput hQTwoAux hLogQTwoLe hY hR₁ hR₂ J
  have ho := h₁ hN (ScaleConditions2.mono (le_max_left _ _) hR) hQLeAux hQ hQAux hQTwoBound hL2 hInput hQTwoAux hLogQTwoLe hY hR₁ hR₂ J
  have hp := h₂ hN (ScaleConditions2.mono (le_max_right _ _) hR) hQLeAux hQ hQAux hQTwoBound hL2 hInput hQTwoAux hLogQTwoLe hR₁ hR₂ J
  have he : 0 ≤ PrimePowerApproximation.lowDigitSum sc 5 := Real.rpow_nonneg (by linarith [sc.hundred_le_T]) _
  have hDigitSumMono : PrimePowerApproximation.lowDigitSum sc 5 ≤ PrimePowerApproximation.lowDigitSum sc 6 := by
    unfold PrimePowerApproximation.lowDigitSum
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [sc.hundred_le_T]) (by norm_num)
  have hη : 0 ≤ η := hN.etaPos.le
  have hM := Real.sqrt_nonneg (Fintype.card (GridParameters Φ β r) : ℝ)
  have hSqrtNonneg := Real.sqrt_nonneg ((r : ℝ) * Θ)
  have hMaxNonneg : (0 : ℝ) ≤ max (max C₁ C₂) 0 := le_max_right _ _
  have hCOneLeMax : C₁ ≤ max (max C₁ C₂) 0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCTwoLeMax : C₂ ≤ max (max C₁ C₂) 0 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hCTwoTerm : C₂ * PrimePowerApproximation.lowDigitSum sc 5 * Real.sqrt (Fintype.card (GridParameters Φ β r)) ≤
      max (max C₁ C₂) 0 * PrimePowerApproximation.lowDigitSum sc 6 * Real.sqrt (Fintype.card (GridParameters Φ β r)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul hCTwoLeMax hDigitSumMono he hMaxNonneg) hM
  refine ⟨fun J₂ => le_mono_error2 (ho J₂) ?_, le_mono_error2 hp.1 hCTwoTerm, le_mono_error2 hp.2 hCTwoTerm⟩
  exact mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right hCOneLeMax (he.trans hDigitSumMono))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCOneLeMax hη) hSqrtNonneg)) hM

end ZetaTheory.SieveParams
