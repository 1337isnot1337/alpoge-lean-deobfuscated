/- Reading edition
Combines a unit comparison, a shifted approximation and a log-weighted Cauchy–Schwarz
estimate to show the stacked three-point combination is approximated by a second stack,
with error scaling like √card of wide pairs.
-/

module

public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.U.UnitComparisonBound
public import P.Zeta.S.ShiftedDigitApproximation
public import P.Zeta.T.ThreePointCombinationMonotonicity
public import P.Zeta.S.SmallErrorTermBound
public import P.Zeta.R.RampProfileMonotonicity
public import P.Zeta.A.ActionComparisonCalculus

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.ThreePointApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells

def threePointApprox : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U radius3 US zc : ℝ} {modulus7 Q Q₂ q₂ : ℕ} [NeZero modulus7] [NeZero Q] [NeZero Q₂] [NeZero q₂] {R₀ : ℕ},
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 →
    4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * Q ≤ modulus7 → h * sc.T ^ 2 * Q₂ ≤ Q → radius3 ≤ Real.log modulus7 →
    Real.log modulus7 ≤ US → 2 * Real.log modulus7 ≤ sc.T ^ (1 / 1000 : ℝ) → zc ≤ Real.log Q₂ → radius3 ≤ Real.log Q₂ →
    Real.log Q₂ ≤ US → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q₂ → zc ≤ Real.log q₂ → (q₂ : ℝ) * sc.T ^ 10 ≤ Q₂ →
    scaledHeight2 h * shiftedLevelCount β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ x : GridParameters Φ β r, w.VanishingWeights sc modulus7 ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η),
      ∀ ζ₂ : ∀ x : GridParameters Φ β r, CellStableFamily w sc q₂ ((excessWeightFamily (β := β) h η k₀ x).toBoundedStep h η), (∀ x, PrimePowerApproximation.CellApproximationBounds (ζ₂ x)) →
        Le liftAdd (threePointCombination h Q R₀ (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData)) (StructuralData.stack fun x => (ζ₂ x).toStructuralData)
          ((C * PrimePowerApproximation.lowDigitSum sc 8 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (GridParameters Φ β r)))

set_option maxHeartbeats 800000 in
theorem threePointApprox_holds : threePointApprox := by
  obtain ⟨cH, heightConstant, hH⟩ := unit_comparison
  obtain ⟨cardThreshold, cardConstant, hBaseGe⟩ := shifted_approximation_holds
  obtain ⟨cS, scaleConstant, hCS, hScaleBound⟩ := SmallErrorBound.small_error_bound
  refine ⟨max cH (max cardThreshold cS), 2 * |heightConstant| + |cardConstant| * scaleConstant + |cardConstant|, by positivity, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U radius3 US zc modulus7 Q Q₂ q₂ _ _ _ _ R₀ hN hR hQLeAux hQ hA1 hA2 hAuxBound hB1 hTwoLe hProbBound hY
    hOneLeQ4 hTwoLe7 hR₀ hRBound17 J ζ₂ hζ₂
  have hBalanceHeight := ScaleConditions2.mono (le_max_left _ _) hR
  have hRT := ScaleConditions2.mono (le_max_of_le_right (le_max_left _ _)) hR
  have hRS := ScaleConditions2.mono (le_max_of_le_right (le_max_right _ _)) hR
  obtain ⟨h1, -, h3⟩ := hH hN hBalanceHeight hQLeAux hQ hA1 hA2 hAuxBound hB1 hTwoLe hProbBound hY hR₀ hRBound17 J
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hMod := asympMonotone_threePointCombination (q' := Q) hN.h_pos hN.one_le_r R₀ (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData) le_rfl
  have ha : 0 ≤ 2 / (scaledHeight2 h * shiftedLevelCount β r) := by
    have hh := hN.h_pos
    unfold scaledHeight2
    positivity
  have hBaseEstimate := hBaseGe (σ := GridParameters Φ β r) (g := excessWeightFamily (β := β) h η k₀) hRT.env hRT.exists_good_modulus
    (fun x => towerOutputBound.excessWeightFamily_le hN.h_pos hN.etaPos hN.betaPos hN.beta_le_one_twentieth hN.one_le_r hN.hKZeroNonpos x)
    hOneLeQ4 hTwoLe7 hTwoLe hProbBound hRT.hUSLe ha (by norm_num) h1 h3 hMod ζ₂ hζ₂
  by_cases hSizeNonneg3 : Fintype.card (GridParameters Φ β r) = 0
  · haveI : IsEmpty (GridParameters Φ β r) := Fintype.card_eq_zero_iff.mp hSizeNonneg3
    refine ⟨hBaseEstimate.1, fun A X _ => ?_⟩
    have hA : (fun o => liftAdd (A o) (X o)) = A := funext fun o => funext fun α => isEmptyElim α
    have hz : Real.sqrt (Fintype.card (GridParameters Φ β r) : ℝ) = 0 := by rw [hSizeNonneg3]; simp
    simp only [hA, dist_self, hz, mul_zero, le_refl]
  have hM1 : 1 ≤ (Fintype.card (GridParameters Φ β r) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hSizeNonneg3
  have hLogModulusNonneg : 0 ≤ Real.log (modulus7 : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne modulus7))
  have hLogProdEqCardMulLog : Real.log (∏ _x : GridParameters Φ β r, (modulus7 : ℝ)) = Fintype.card (GridParameters Φ β r) * Real.log modulus7 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
  have hCardNonneg : (0 : ℝ) ≤ Fintype.card (GridParameters Φ β r) := Nat.cast_nonneg _
  have hS0 : 0 ≤ Real.log (∏ _x : GridParameters Φ β r, (modulus7 : ℝ)) := by rw [hLogProdEqCardMulLog]; positivity
  have hS1 : Real.log (∏ _x : GridParameters Φ β r, (modulus7 : ℝ)) ≤ Fintype.card (GridParameters Φ β r) * sc.T ^ (1 / 1000 : ℝ) := by
    rw [hLogProdEqCardMulLog]
    have : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) hCardNonneg
  have hScaleEstimate := hScaleBound hN hRS hM1 hS0 hS1
  have hLowDigitSumMono : ∀ {k k' : ℕ}, k ≤ k' → PrimePowerApproximation.lowDigitSum sc k ≤ PrimePowerApproximation.lowDigitSum sc k' := fun hk => by
    unfold PrimePowerApproximation.lowDigitSum
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT
      (neg_le_neg (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk))
  have hLowDigitSumFiveNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 5 := by unfold PrimePowerApproximation.lowDigitSum; positivity
  have hLowDigitSumNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 6 := by unfold PrimePowerApproximation.lowDigitSum; positivity
  have hLowDigitSumSixLeEight : PrimePowerApproximation.lowDigitSum sc 6 ≤ PrimePowerApproximation.lowDigitSum sc 8 := hLowDigitSumMono (by norm_num)
  have hLowDigitSumFiveLeEight : PrimePowerApproximation.lowDigitSum sc 5 ≤ PrimePowerApproximation.lowDigitSum sc 8 := hLowDigitSumMono (by norm_num)
  have hs : 0 ≤ Real.sqrt (Fintype.card (GridParameters Φ β r) : ℝ) := Real.sqrt_nonneg _
  have hp : 0 ≤ η * Real.sqrt (r * Θ) := mul_nonneg hN.etaPos.le (Real.sqrt_nonneg _)
  have hκ : 0 ≤ ZeroEstimates.hKBound6 (Fintype.card (GridParameters Φ β r) * sc.T ^ (-10 : ℝ)) (Real.log (∏ _x : GridParameters Φ β r, (modulus7 : ℝ))) :=
    Real.sqrt_nonneg _
  have a1 : heightConstant * PrimePowerApproximation.lowDigitSum sc 6 * Real.sqrt (Fintype.card (GridParameters Φ β r) : ℝ) ≤
      |heightConstant| * PrimePowerApproximation.lowDigitSum sc 8 * Real.sqrt (Fintype.card (GridParameters Φ β r) : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self heightConstant) hLowDigitSumSixLeEight hLowDigitSumNonneg (abs_nonneg _)) hs
  have a2 : heightConstant * (η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (GridParameters Φ β r) : ℝ) ≤
      |heightConstant| * (η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (GridParameters Φ β r) : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hp) hs
  have a3 : cardConstant * (2 / (scaledHeight2 h * shiftedLevelCount β r) + 2 * ZeroEstimates.hKBound6 (Fintype.card (GridParameters Φ β r) * sc.T ^ (-10 : ℝ))
        (Real.log (∏ _x : GridParameters Φ β r, (modulus7 : ℝ)))) ≤
      |cardConstant| * (scaleConstant * PrimePowerApproximation.lowDigitSum sc 8 * Real.sqrt (Fintype.card (GridParameters Φ β r) : ℝ)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hScaleEstimate (abs_nonneg _))
  have hDigitSumMulSqrtCardLe : cardConstant * PrimePowerApproximation.lowDigitSum sc 5 * Real.sqrt (Fintype.card (GridParameters Φ β r) : ℝ) ≤
      |cardConstant| * PrimePowerApproximation.lowDigitSum sc 8 * Real.sqrt (Fintype.card (GridParameters Φ β r) : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self cardConstant) hLowDigitSumFiveLeEight hLowDigitSumFiveNonneg (abs_nonneg _)) hs
  have hAbsHeightLeCombined : |heightConstant| ≤ 2 * |heightConstant| + |cardConstant| * scaleConstant + |cardConstant| := by
    have := abs_nonneg cardConstant
    have := mul_nonneg (abs_nonneg cardConstant) hCS
    linarith [abs_nonneg heightConstant]
  have hHeightMulSqrtCardLe : |heightConstant| * (η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (GridParameters Φ β r) : ℝ) ≤
      (2 * |heightConstant| + |cardConstant| * scaleConstant + |cardConstant|) * (η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (GridParameters Φ β r) : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAbsHeightLeCombined hp) hs
  refine TransferCertificate.le_mono_error2 hBaseEstimate ?_
  linarith [a1, a2, a3, hDigitSumMulSqrtCardLe, hHeightMulSqrtCardLe]

end ZetaTheory.SieveParams.ThreePointApproximation
