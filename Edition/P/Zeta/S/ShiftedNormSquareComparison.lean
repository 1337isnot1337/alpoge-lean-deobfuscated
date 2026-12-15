/- Reading edition
Combines stack norm bounds and box norm lower bounds to compare squared norms of node
evaluations before and after shifting, up to C times a squared digit sum times card.
-/

module
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.S.StackedCellNormUpperBounds
public import P.Zeta.B.BoxNormLowerBoundAssembly

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.ShearedNodeEstimates

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams

def shiftedNormSqComparison : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U radius3 US zc : ℝ} {modulus7 Q q₁ smallModulus : ℕ} [NeZero modulus7] [NeZero Q] [NeZero q₁] [NeZero smallModulus],
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 →
    4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * Q ≤ modulus7 → 4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * smallModulus ≤ q₁ →
    sc.T ^ C * smallModulus ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → radius3 ≤ Real.log modulus7 → Real.log modulus7 ≤ US → zc ≤ Real.log q₁ → zc ≤ Real.log smallModulus → radius3 ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : GridParameters Φ β r, w.VanishingWeights sc modulus7 ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η),
      ∀ ζ : ∀ x : GridParameters Φ β r, CellStableFamily w sc q₁ ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η), (∀ x, PrimePowerApproximation.CellApproximationBounds (ζ x)) →
        ∀ (v : Fin 3) (B' : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q) (Z : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => smallModulus),
          Uniform2 (fun o => (B' o, Z o)) →
            norm2 ((coordinateSetoid (some (threePoints v)) smallModulus (StructuralData.stack fun x => (ζ x).toStructuralData)).Y Z) ^ 2 ≤ norm2 ((coordinateSetoid (some (threePoints v)) Q (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData)).Y (fun o => liftAdd (B' o) (Z o))) ^ 2 + C * PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * (Fintype.card (GridParameters Φ β r) : ℝ)

theorem shiftedNormSqComparison_holds : shiftedNormSqComparison := by
  obtain ⟨constU, hU⟩ := StackNormBounds.exists_const_stack_norm_sq_le
  obtain ⟨c, constL, hL⟩ := BoxNormLowerBound.exists_box_norm_sq_lower_bound
  refine ⟨c, max constU 0 + max constL 0, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U radius3 US zc modulus7 Q q₁ smallModulus _ _ _ _ hN hR h1 h2 h3 h4 h5 hDepthExpLower h7 hAuxBound hGrowth hAux J ζ hζ
    v B' Z hPrimeQ
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) (le_trans (le_trans (by norm_num : (1 : ℝ) ≤ 10 ^ 3)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) hR.env.prime_power_scale_of_bounds.1)
  have hq : sc.T ^ constL * smallModulus ≤ Q := le_trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hOneLeT (le_trans (le_max_left _ _) (le_add_of_nonneg_left (le_max_right _ _))))
    (Nat.cast_nonneg _)) h3
  have hZNondeg : Uniform2 Z := TransferCertificate.nondegenerate_comp_balanced TransferCertificate.snd_isBalanced _ hPrimeQ
  have hUAtZeta := hU hR.env.prime_power_scale_of_bounds hR.env.hMLePow ζ hζ (some (threePoints v)) Z hZNondeg
  have hLAtZ := hL hN hR h1 h2 hq h4 h5 hDepthExpLower h7 hAuxBound hGrowth hAux J v B' Z hPrimeQ
  have he : (0 : ℝ) ≤ PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * (Fintype.card (GridParameters Φ β r) : ℝ) := by positivity
  have hScaledDigitSumSqLe : constU * (PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * (Fintype.card (GridParameters Φ β r) : ℝ)) ≤
      max constU 0 * (PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * (Fintype.card (GridParameters Φ β r) : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) he
  have hWeightedDigitSumSqLe : constL * (PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * (Fintype.card (GridParameters Φ β r) : ℝ)) ≤
      max constL 0 * (PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * (Fintype.card (GridParameters Φ β r) : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) he
  nlinarith [hUAtZeta, hLAtZ, hScaledDigitSumSqLe, hWeightedDigitSumSqLe]

end ZetaTheory.SieveParams.ShearedNodeEstimates
