/- Reading edition
Defines the nested shift distance bound and proves it. The distance between the
second-modulus evaluation at A boxed with the first-modulus evaluation at the lifted
sum of B' and Z, and the same term boxed with the second-modulus evaluation at the
lifted sum of A, B' and Z, is at most C times the low digit sum at exponent 5 times
the square root of the number of grid parameters. The proving theorem is named
`nested_shift_distance_bound`, although no matrix and no shear occur in its statement. The plain
local names `limitDataTwo` and `hLimitDataTwoEq` hold lift data and a controlled
approximation bound, with no limit and no equation. `hRhoIntegrable` is the defining
equation for the inverse shifted level count, with no integrability, and
`hLogCeilYLe` states a logarithm bound with no ceiling.
-/

module
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.L.LayerFamilyLiftExistence
public import P.Zeta.P.PushedFamilyProperties
public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.W.WittInputsCaseSplit
public import P.Zeta.T.ThreeLevelErrorAssembly
public import P.Zeta.S.ShiftedBoxDistanceBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.ShearedNodeEstimates.NestedShiftDistance

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams

def nestedShiftDistance : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U radius3 US zc : ℝ} {modulus Q factorSize Q₂ smallModulus : ℕ} [NeZero modulus] [NeZero Q] [NeZero factorSize] [NeZero Q₂] [NeZero smallModulus],
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 →
    4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * Q ≤ modulus → 4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * Q₂ ≤ factorSize →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h * sc.T ^ 2 * Q ≤ Q₂ →
    radius3 ≤ Real.log modulus → Real.log modulus ≤ US → radius3 ≤ Real.log factorSize → Real.log factorSize + 10 * Real.log sc.T ≤ US →
    ∀ J : ∀ x : GridParameters Φ β r, w.VanishingWeights sc modulus ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η), ∀ J₂ : ∀ x : GridParameters Φ β r, w.VanishingWeights sc factorSize ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η),
      ∀ (v : Fin 3) (A : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q₂) (B' : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q)
          (Z : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => smallModulus), Uniform2 (fun o => (A o, (B' o, Z o))) →
          dist (((coordinateSetoid (some (threePoints v)) Q₂ (StructuralData.stack fun x => (J₂ x).toRationalApproximantFamily.toStructuralData)).Y A) ⊞₂ ((coordinateSetoid (some (threePoints v)) Q (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData)).Y (fun o => liftAdd (B' o) (Z o)))) (((coordinateSetoid (some (threePoints v)) Q₂ (StructuralData.stack fun x => (J₂ x).toRationalApproximantFamily.toStructuralData)).Y A) ⊞₂ ((coordinateSetoid (some (threePoints v)) Q₂ (StructuralData.stack fun x => (J₂ x).toRationalApproximantFamily.toStructuralData)).Y (fun o => liftAdd (A o) (liftAdd (B' o) (Z o))))) ≤ C * PrimePowerApproximation.lowDigitSum sc 5 * Real.sqrt (Fintype.card (GridParameters Φ β r) : ℝ)

set_option maxHeartbeats 800000 in
theorem nested_shift_distance_bound : nestedShiftDistance := by
  obtain ⟨totalWidth, hK⟩ := ZetaTheory.SieveParams.averagedWeightProfile.exists_layer_lift_bound
  obtain ⟨cP, CP, hP⟩ := ShiftedBoxDistance.shifted_box_distance_bound
  refine ⟨max totalWidth cP, 4 + |CP|, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U radius3 US zc modulus Q factorSize Q₂ smallModulus _ _ _ _ _ hN hR hQLeAux hQTwoLeFactorSize hY hQLe hl hLogModulusLeUS hl₂ hFinalBound4
    J J₂ v A B' Z hU
  have hRK := hR.mono (le_max_left totalWidth cP)
  have hRForP := hR.mono (le_max_right totalWidth cP)
  have hFourK : PrimePowerApproximation.isAdmissible2 sc := hR.env.prime_power_scale_of_bounds
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hFourK.1
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hLogCeilYLe : Real.log factorSize ≤ US := by linarith
  set B : SampleDomain → WeightedStepFiberCompatibility.Box (fun _ : GridParameters Φ β r => Q) := fun o => liftAdd (B' o) (Z o) with hBEq
  have hAB : Uniform2 fun o => (A o, B o) := by
    let e : (WeightedStepFiberCompatibility.Box (fun _ : GridParameters Φ β r => Q₂)) × ((WeightedStepFiberCompatibility.Box (fun _ : GridParameters Φ β r => Q)) ×
        (WeightedStepFiberCompatibility.Box (fun _ : GridParameters Φ β r => smallModulus))) ≃
        ((WeightedStepFiberCompatibility.Box (fun _ : GridParameters Φ β r => Q₂)) × (WeightedStepFiberCompatibility.Box (fun _ : GridParameters Φ β r => Q))) ×
          (WeightedStepFiberCompatibility.Box (fun _ : GridParameters Φ β r => smallModulus)) :=
      { toFun := fun p => ((p.1, liftAdd p.2.1 p.2.2), p.2.2)
        invFun := fun p => (p.1.1, (fun α => p.1.2 α - ((p.2 α).val : ZMod Q), p.2))
        left_inv := fun p => Prod.ext rfl (Prod.ext (funext fun α => by simp [liftAdd]) rfl)
        right_inv := fun p => Prod.ext (Prod.ext rfl (funext fun α => by simp [liftAdd])) rfl }
    have h2 : Uniform2 fun o => ((A o, B o), Z o) := Uniform2.comp hU (PrimeCoordinates.uniform_fibers_equiv e)
    exact ((nondegenerate_pair_iff (E := fun o => (A o, B o)) (E' := Z)).1 h2).1
  have hA : Uniform2 A := ((nondegenerate_pair_iff (E := A) (E' := B)).1 hAB).1
  have hB : Uniform2 B := ((nondegenerate_pair_iff (E := A) (E' := B)).1 hAB).2.1
  have hAB' : Uniform2 fun o => liftAdd (A o) (B o) :=
    nondegenerate_add_comp hAB (fun b : WeightedStepFiberCompatibility.Box (fun _ : GridParameters Φ β r => Q) => fun α => ((b α).val : ZMod Q₂))
  by_cases hCardEqZero : Fintype.card (GridParameters Φ β r) = 0
  · haveI : IsEmpty (GridParameters Φ β r) := Fintype.card_eq_zero_iff.mp hCardEqZero
    rw [FullBandAssembly.subsingleton_Y_eq_zero _ A hA, FullBandAssembly.subsingleton_Y_eq_zero _ B hB,
      FullBandAssembly.subsingleton_Y_eq_zero _ _ hAB', dist_self]
    simp [hCardEqZero]
  have hM1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card (GridParameters Φ β r)) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hCardEqZero)
  obtain ⟨liftData, hLiftDataApprox⟩ := hK hN hRK hl hLogModulusLeUS J
  obtain ⟨limitDataTwo, hLimitDataTwoEq⟩ := hK hN hRK hl₂ hLogCeilYLe J₂
  clear hK
  have hρ : ((shiftedLevelCount β r : ℝ≥0) : ℝ) ≠ 0 := by
    have : shiftedLevelCount β r ≠ 0 := by
      unfold shiftedLevelCount
      have := hN.one_le_r
      omega
    exact_mod_cast this
  have hModuliEstimate : ∀ {q qPrime : ℕ} [NeZero q] [NeZero qPrime]
      (vanishingWeights : ∀ x : GridParameters Φ β r, w.VanishingWeights sc qPrime ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η))
      (hFamily8 : ∀ x : GridParameters Φ β r, w.VanishingWeights sc qPrime (ZetaTheory.SieveParams.averagedWeightProfile.segmentStepProfile h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))),
      TransferCertificate.ControlledApprox (StructuralData.smul (shiftedLevelCount β r : ℝ≥0) (StructuralData.stack fun x => (vanishingWeights x).toRationalApproximantFamily.toStructuralData)) (GradedFlag.weightedStackFamily (2 * r : ℝ≥0) hFamily8)
          ((shiftedLevelCount β r : ℝ) * PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt (Fintype.card (GridParameters Φ β r))) →
        TransferCertificate.ControlledApprox (coordinateSetoid (Φ := Φ) (β := β) (r := r) (some (threePoints v)) q (StructuralData.stack fun x => (vanishingWeights x).toRationalApproximantFamily.toStructuralData))
          (StructuralData.smul ((shiftedLevelCount β r : ℝ≥0)⁻¹)
            (GradedFlag.pushNodeFamily (fun _ : GridParameters Φ β r => q) (some (threePoints v)) (2 * r : ℝ≥0) (GradedFlag.weightedStackFamily (2 * r : ℝ≥0) hFamily8)))
          (PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt (Fintype.card (GridParameters Φ β r))) := by
    intro q qPrime _ _ vanishingWeights hFamily8 hModuliAux X hX
    have hn := TransferCertificate.ControlledApprox.smul ((shiftedLevelCount β r : ℝ≥0)⁻¹)
      (GradedFlag.controlledApprox_pushed (q' := fun _ : GridParameters Φ β r => q) (some (threePoints v)) (2 * r : ℝ≥0) hModuliAux)
    have hShiftedLevelCountCastNeZero : (shiftedLevelCount β r : ℝ) ≠ 0 := by exact_mod_cast hρ
    refine (hn X hX).trans (le_of_eq ?_)
    rw [NNReal.coe_inv, NNReal.coe_natCast, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hShiftedLevelCountCastNeZero, one_mul]
  have hS := hP hN hRForP hQLeAux hQTwoLeFactorSize hY hQLe hl hLogModulusLeUS hl₂ hLogCeilYLe liftData limitDataTwo v A B hAB
  clear hP
  set shiftedLevelCountInv : ℝ≥0 := (shiftedLevelCount β r : ℝ≥0)⁻¹ with hRhoIntegrable
  set x₂ := (GradedFlag.pushNodeFamily (fun _ : GridParameters Φ β r => Q₂) (some (threePoints v)) (2 * r : ℝ≥0) (GradedFlag.weightedStackFamily (2 * r : ℝ≥0) limitDataTwo)).Y A
  set y₁ := (GradedFlag.pushNodeFamily (fun _ : GridParameters Φ β r => Q) (some (threePoints v)) (2 * r : ℝ≥0) (GradedFlag.weightedStackFamily (2 * r : ℝ≥0) liftData)).Y B
  set y₂ := (GradedFlag.pushNodeFamily (fun _ : GridParameters Φ β r => Q₂) (some (threePoints v)) (2 * r : ℝ≥0)
    (GradedFlag.weightedStackFamily (2 * r : ℝ≥0) limitDataTwo)).Y (fun o => liftAdd (A o) (B o))
  have hShiftedLevelCountInvLeOne : (shiftedLevelCountInv : ℝ) ≤ 1 := by
    rw [hRhoIntegrable, NNReal.coe_inv]
    refine inv_le_one_of_one_le₀ ?_
    have : 1 ≤ shiftedLevelCount β r := by
      unfold shiftedLevelCount
      have := hN.one_le_r
      omega
    exact_mod_cast this
  have hmid : dist (shiftedLevelCountInv • x₂ ⊞₂ shiftedLevelCountInv • y₁) (shiftedLevelCountInv • x₂ ⊞₂ shiftedLevelCountInv • y₂) ≤ |CP| * PrimePowerApproximation.lowDigitSum sc 5 := by
    rw [← MetricCone.smul_box, ← MetricCone.smul_box, MetricCone.dist_smul_smul2]
    have h0 : 0 ≤ dist (x₂ ⊞₂ y₁) (x₂ ⊞₂ y₂) := dist_nonneg
    calc (shiftedLevelCountInv : ℝ) * dist (x₂ ⊞₂ y₁) (x₂ ⊞₂ y₂) ≤ 1 * dist (x₂ ⊞₂ y₁) (x₂ ⊞₂ y₂) :=
          mul_le_mul_of_nonneg_right hShiftedLevelCountInvLeOne h0
      _ ≤ CP * PrimePowerApproximation.lowDigitSum sc 5 := by rw [one_mul]; exact hS
      _ ≤ |CP| * PrimePowerApproximation.lowDigitSum sc 5 :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (by linarith) _)
  have hLowDigitSumLe : PrimePowerApproximation.lowDigitSum sc 1 ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
    unfold PrimePowerApproximation.lowDigitSum
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hLowDigitSumNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 5 := Real.rpow_nonneg (by linarith) _
  set M := Real.sqrt (Fintype.card (GridParameters Φ β r) : ℝ) with hM
  set a := (coordinateSetoid (Φ := Φ) (β := β) (r := r) (some (threePoints v)) Q₂ (StructuralData.stack fun x => (J₂ x).toRationalApproximantFamily.toStructuralData)).Y A
    with ha
  set b := (coordinateSetoid (Φ := Φ) (β := β) (r := r) (some (threePoints v)) Q (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData)).Y B
    with hb
  set c := (coordinateSetoid (Φ := Φ) (β := β) (r := r) (some (threePoints v)) Q₂ (StructuralData.stack fun x => (J₂ x).toRationalApproximantFamily.toStructuralData)).Y
    (fun o => liftAdd (A o) (B o)) with hc
  have n₁ : dist b (shiftedLevelCountInv • y₁) ≤ PrimePowerApproximation.lowDigitSum sc 1 * M := hModuliEstimate J liftData hLiftDataApprox B hB
  have n₂ : dist a (shiftedLevelCountInv • x₂) ≤ PrimePowerApproximation.lowDigitSum sc 1 * M := hModuliEstimate J₂ limitDataTwo hLimitDataTwoEq A hA
  have n₃ : dist c (shiftedLevelCountInv • y₂) ≤ PrimePowerApproximation.lowDigitSum sc 1 * M := hModuliEstimate J₂ limitDataTwo hLimitDataTwoEq _ hAB'
  have hLowDigitSumMulMLe : PrimePowerApproximation.lowDigitSum sc 1 * M ≤ PrimePowerApproximation.lowDigitSum sc 5 * M := mul_le_mul_of_nonneg_right hLowDigitSumLe (Real.sqrt_nonneg _)
  have hAbsCPMulDigitSumLe : |CP| * PrimePowerApproximation.lowDigitSum sc 5 ≤ |CP| * (PrimePowerApproximation.lowDigitSum sc 5 * M) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hLowDigitSumNonneg hM1) (abs_nonneg _)
  have hsplit : (4 + |CP|) * PrimePowerApproximation.lowDigitSum sc 5 * M = 4 * (PrimePowerApproximation.lowDigitSum sc 5 * M) + |CP| * (PrimePowerApproximation.lowDigitSum sc 5 * M) := by ring
  calc dist (a ⊞₂ b) (a ⊞₂ c)
      ≤ dist (a ⊞₂ b) (shiftedLevelCountInv • x₂ ⊞₂ shiftedLevelCountInv • y₁) + dist (shiftedLevelCountInv • x₂ ⊞₂ shiftedLevelCountInv • y₁) (shiftedLevelCountInv • x₂ ⊞₂ shiftedLevelCountInv • y₂) +
          dist (shiftedLevelCountInv • x₂ ⊞₂ shiftedLevelCountInv • y₂) (a ⊞₂ c) := dist_triangle4 _ _ _ _
    _ ≤ (dist a (shiftedLevelCountInv • x₂) + dist b (shiftedLevelCountInv • y₁)) + |CP| * PrimePowerApproximation.lowDigitSum sc 5 +
          (dist (shiftedLevelCountInv • x₂) a + dist (shiftedLevelCountInv • y₂) c) :=
        add_le_add_three (MetricCone.dist_box_eq_of_compatible _ _ _ _) hmid (MetricCone.dist_box_eq_of_compatible _ _ _ _)
    _ ≤ (4 + |CP|) * PrimePowerApproximation.lowDigitSum sc 5 * M := by
        rw [dist_comm (shiftedLevelCountInv • x₂) a, dist_comm (shiftedLevelCountInv • y₂) c, hsplit]
        linarith

end ZetaTheory.SieveParams.ShearedNodeEstimates.NestedShiftDistance
