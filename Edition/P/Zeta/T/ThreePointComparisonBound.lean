/- Reading edition
Shows that the three-point combination of approximating states is close to a second family
within error proportional to the square root of the size of the larger index set, by
combining two external estimates.
-/

module
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.T.ThreePointCombinationMonotonicity
public import P.Zeta.M.ModulusSelectionFromExponentials
public import P.Zeta.T.ThreePointCombinationApproximation
public import P.Zeta.P.PartitionedCombinationDistance
public import P.Zeta.C.CarryCountingInModularBoxes
public import P.Zeta.S.SmallErrorTermBound
public import P.Zeta.A.ActionTransferLemmas
public import P.Zeta.R.RestrictionAndModulusTransferBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells

def threePointCompareClaim : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U radius3 US zc : ℝ} {q₁ smallModulus q₂ : ℕ} [NeZero q₁] [NeZero smallModulus] [NeZero q₂] {R₀ : ℕ},
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 →
    4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * smallModulus ≤ q₁ → (q₂ : ℝ) * sc.T ^ 10 ≤ smallModulus → zc ≤ Real.log q₁ →
    zc ≤ Real.log q₂ → Real.log q₁ ≤ z → scaledHeight2 h * shiftedLevelCount β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ ζ : ∀ x : GridParameters Φ β r, CellStableFamily w sc q₁ ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η), (∀ x, PrimePowerApproximation.CellApproximationBounds (ζ x)) →
      ∀ ζ₂ : ∀ x : GridParameters Φ β r, CellStableFamily w sc q₂ ((excessWeightFamily (β := β) h η k₀ x).toBoundedStep h η), (∀ x, PrimePowerApproximation.CellApproximationBounds (ζ₂ x)) →
        Le liftAdd (threePointCombination h smallModulus R₀ (StructuralData.stack fun x => (ζ x).toStructuralData)) (StructuralData.stack fun x => (ζ₂ x).toStructuralData)
          ((C * PrimePowerApproximation.lowDigitSum sc 8 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (GridParameters Φ β r)))

set_option maxHeartbeats 800000 in
theorem three_point_compare : threePointCompareClaim := by
  obtain ⟨thresholdA, CA, hCA, hA⟩ := ThreePointApproximation.threePointApprox_holds
  obtain ⟨thresholdB, constantB, hCB, hB⟩ := PartitionedCombinationDistance.partitionedCombinationDistance_holds
  obtain ⟨thresholdE, constantE, hCE, hE⟩ := SmallErrorBound.small_error_bound
  obtain ⟨thresholdD, hD⟩ := ModulusSelection6.modulusSelection_holds constantB
  refine ⟨max thresholdA (max thresholdB (max thresholdD thresholdE)), CA + 2 * constantB + constantE, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U radius3 US zc q₁ smallModulus q₂ _ _ _ R₀ hN hR hq₁ hq₂ hz₁ hz₂ hZAux hR₀ hPowerBound ζ hζ ζ₂ hζ₂
  have hRA := ScaleConditions2.mono (le_max_left _ _) hR
  have hRB := ScaleConditions2.mono (le_max_of_le_right (le_max_left _ _)) hR
  have hRD := ScaleConditions2.mono (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))) hR
  have hRE := ScaleConditions2.mono (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))) hR
  have hbij : ∀ d : WeightedStepFiberCompatibility.Box (fun _ : GridParameters Φ β r => q₂),
      Function.Bijective fun b : WeightedStepFiberCompatibility.Box (fun _ : GridParameters Φ β r => smallModulus) => liftAdd b d := by
    intro d
    refine ⟨fun a b hab => funext fun α => ?_, fun c => ⟨fun α => c α - ((d α).val : ZMod smallModulus), funext fun α => ?_⟩⟩
    · have := congrFun hab α
      simpa [liftAdd] using this
    · simp [liftAdd]
  by_cases hSizeNonneg3 : Fintype.card (GridParameters Φ β r) = 0
  · haveI : IsEmpty (GridParameters Φ β r) := Fintype.card_eq_zero_iff.mp hSizeNonneg3
    refine ⟨hbij, fun A X _ => ?_⟩
    have hA : (fun o => liftAdd (A o) (X o)) = A := funext fun o => funext fun α => isEmptyElim α
    have hz : Real.sqrt (Fintype.card (GridParameters Φ β r) : ℝ) = 0 := by rw [hSizeNonneg3]; simp
    simp only [hA, dist_self, hz, mul_zero, le_refl]
  have hM1 : 1 ≤ (Fintype.card (GridParameters Φ β r) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hSizeNonneg3
  obtain ⟨Q₂, Q, modulus, hQTwoSign, hQNonneg, hMPos, m1, hRhoInvMulRho, hAuxBound, hMul, hStep, hKeyAux, hMemPow, hSecondBound, hSharedEstimate, hBInput, hCore, hSquareBound, hSquareAux, hEstimate19, hProductSumBound, hIndexJ⟩ :=
    hD hN hRD hq₁ hq₂ hz₁ hz₂ hZAux
  haveI : NeZero Q₂ := ⟨hQTwoSign.ne'⟩
  haveI : NeZero Q := ⟨hQNonneg.ne'⟩
  haveI : NeZero modulus := ⟨hMPos.ne'⟩
  obtain ⟨J⟩ := hIndexJ
  have hAEstimate := hA hN hRA m1 hRhoInvMulRho hKeyAux hSecondBound hSharedEstimate hSquareBound hSquareAux hEstimate19 hStep hz₂ hProductSumBound hR₀ hPowerBound J ζ₂ hζ₂
  have hBEstimate := hB hN hRB hM1 m1 hq₁ hAuxBound hMul hKeyAux hMemPow hSecondBound hSharedEstimate hz₁ hBInput hCore hZAux hR₀ hPowerBound J ζ hζ
  have hTPos : 0 < sc.T := by linarith [sc.hundred_le_T]
  have hn : ControlledApprox (reweight 1 Prod.fst (comap2 (fun p : (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q) ×
        (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => smallModulus) => liftAdd p.1 p.2)
        (ModulusTransfer.balanced_residue_add (q := fun _ : GridParameters Φ β r => Q) (fun _ => smallModulus))
        (threePointCombination h Q R₀ (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData))))
      (reweight 1 Prod.fst (comap2 Prod.snd snd_isBalanced (threePointCombination h smallModulus R₀ (StructuralData.stack fun x => (ζ x).toStructuralData))))
      (constantB * PrimePowerApproximation.lowDigitSum sc 8 * Real.sqrt (Fintype.card (GridParameters Φ β r))) := by
    intro X hX
    have h1 := hBEstimate (fun o => (X o).1) (fun o => (X o).2) hX
    show dist ((threePointCombination h Q R₀ _).Y (fun o => liftAdd (X o).1 (X o).2) ⊞₂
        (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun o => (X o).1))
      ((threePointCombination h smallModulus R₀ _).Y (fun o => (X o).2) ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun o => (X o).1)) ≤ _
    simpa only [one_smul] using h1
  have hLogMNonneg : 0 ≤ Real.log (modulus : ℝ) := Real.log_nonneg (by exact_mod_cast hMPos)
  have hLogProdEqCardMulLog : Real.log (∏ _x : GridParameters Φ β r, (modulus : ℝ)) = Fintype.card (GridParameters Φ β r) * Real.log modulus := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
  have hMod := asympMonotone_threePointCombination (q' := Q) hN.h_pos hN.one_le_r R₀ (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData) le_rfl
  have hSizeNonneg3 : (0 : ℝ) ≤ Fintype.card (GridParameters Φ β r) := Nat.cast_nonneg _
  have hS0 : 0 ≤ Real.log (∏ _x : GridParameters Φ β r, (modulus : ℝ)) := by rw [hLogProdEqCardMulLog]; positivity
  have hS1 : Real.log (∏ _x : GridParameters Φ β r, (modulus : ℝ)) ≤ Fintype.card (GridParameters Φ β r) * sc.T ^ (1 / 1000 : ℝ) := by
    rw [hLogProdEqCardMulLog]
    have : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) hSizeNonneg3
  have hEEstimate := hE hN hRE hM1 hS0 hS1
  have hTm : sc.T ^ (-10 : ℝ) = (sc.T ^ 10)⁻¹ := by
    rw [Real.rpow_neg hTPos.le]; norm_cast
  have ht : (q₂ : ℝ) ≤ sc.T ^ (-10 : ℝ) * smallModulus := by
    rw [hTm, inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact hq₂
  have hτ := CarryCounting2.card_carry_failure_le (σ := GridParameters Φ β r) (Q := Q) (smallModulus := smallModulus) (q₂ := q₂) ht
  have hCardMulTPowNonneg : 0 ≤ (Fintype.card (GridParameters Φ β r) : ℝ) * sc.T ^ (-10 : ℝ) := by positivity
  have hτ1 : (Fintype.card (GridParameters Φ β r) : ℝ) * sc.T ^ (-10 : ℝ) ≤ 1 := by
    have hc := hR.card_le
    have h2 : sc.T ^ (1 / 100000 : ℝ) * sc.T ^ (-10 : ℝ) ≤ 1 := by
      rw [← Real.rpow_add hTPos]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sc.hundred_le_T]) (by norm_num)
    calc (Fintype.card (GridParameters Φ β r) : ℝ) * sc.T ^ (-10 : ℝ) ≤ sc.T ^ (1 / 100000 : ℝ) * sc.T ^ (-10 : ℝ) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ 1 := h2
  have hdesc := transfer_le (act := liftAdd) (act' := liftAdd) hbij
    (ModulusTransfer.balanced_residue_add (q := fun _ : GridParameters Φ β r => Q) (fun _ => smallModulus)) 1 hn hMod hCardMulTPowNonneg hτ1 (by convert hτ using 2 <;> simp) hAEstimate
  refine ⟨hdesc.1, fun A X hAX => (hdesc.2 A X hAX).trans ?_⟩
  have hη : 0 ≤ η := hN.etaPos.le
  have hx : 0 ≤ (2 * constantB + constantE) * η * Real.sqrt (r * Θ) * Real.sqrt (Fintype.card (GridParameters Φ β r)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hη) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  linarith [hEEstimate, hx]

end ZetaTheory.SieveParams
