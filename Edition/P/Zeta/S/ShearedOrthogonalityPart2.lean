/- Reading edition
Combines intermediate moduli, nested shift distances and Galois descent bounds to relate
node evaluations with partition corrections and shifted node evaluations at the larger
modulus.
-/

module
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.I.IndependentSumGram
public import P.Zeta.G.GramLowerBoundFromDistances
public import P.Zeta.T.ThreeLevelErrorAssembly
public import P.Zeta.N.NestedShiftDistance
public import P.Zeta.C.CombinedBoxNormEstimates
public import P.Zeta.S.SectionNormSquareBounds
public import P.Zeta.N.NestedBoxGramSplit
public import P.Zeta.I.IntermediateModuliExistence
public import P.Zeta.N.NondegenerateTripleExtension
public import P.Zeta.E.ErrorScaleComparisonBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.ShearedNodeEstimates

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams

def shearedOrthogonality : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U radius3 US zc : ℝ} {modulus7 Q q₁ smallModulus : ℕ} [NeZero modulus7] [NeZero Q] [NeZero q₁] [NeZero smallModulus],
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 →
    4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * Q ≤ modulus7 → 4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * smallModulus ≤ q₁ →
    sc.T ^ C * smallModulus ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → radius3 ≤ Real.log modulus7 → Real.log modulus7 + Real.log h + 40 * Real.log sc.T ≤ US → zc ≤ Real.log q₁ → zc ≤ Real.log smallModulus → radius3 ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : GridParameters Φ β r, w.VanishingWeights sc modulus7 ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η),
      ∀ ζ : ∀ x : GridParameters Φ β r, CellStableFamily w sc q₁ ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η), (∀ x, PrimePowerApproximation.CellApproximationBounds (ζ x)) →
        ∀ (v : Fin 3) (B' : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q) (Z : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => smallModulus),
          Uniform2 (fun o => (B' o, Z o)) →
            norm2 ((coordinateSetoid (some (threePoints v)) Q (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData)).Y (fun o => liftAdd (B' o) (Z o))) ^ 2 - C * PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * (Fintype.card (GridParameters Φ β r) : ℝ) ≤ pairing2 (((coordinateSetoid (some (threePoints v)) smallModulus (StructuralData.stack fun x => (ζ x).toStructuralData)).Y Z) ⊞₂ (partitionValue w.A.toEquivariantModel B')) ((coordinateSetoid (some (threePoints v)) Q (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData)).Y (fun o => liftAdd (B' o) (Z o)))

set_option maxHeartbeats 800000 in
theorem shearedOrthogonality_holds : shearedOrthogonality := by
  obtain ⟨cL, hL⟩ := NestedShiftDistance.exists_intermediate_moduli2
  obtain ⟨cS, hCS, hS⟩ := NestedShiftDistance.nested_shift_distance_bound
  obtain ⟨cN, hCN, hBoxParams⟩ := NestedShiftDistance.exists_uniform_approximation_bounds
  obtain ⟨cBound, hDeductionBox, hB⟩ := NestedShiftDistance.exists_uniform_parameter_bounds
  refine ⟨max (max cL cS) (max (max cN cBound) 2000),
    max 10 (|hCN| + 14 * Real.sqrt |hDeductionBox| + 3 * Real.sqrt |hDeductionBox| * |hCS|), ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U radius3 US zc modulus7 Q q₁ smallModulus _ _ _ _ hN hR hQLeAux hq₁ hQ hY hl₁ hl₂ hmThree hRange hmBound hmSpan
    J ζ hζ v B' Z hU
  have hRLevel := hR.mono ((le_max_left cL cS).trans (le_max_left _ _))
  have hRS := hR.mono ((le_max_right cL cS).trans (le_max_left _ _))
  have hRBox := hR.mono ((le_max_left cN cBound).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hRBound := hR.mono ((le_max_right cN cBound).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hLeMax : 2000 ≤ max (max cL cS) (max (max cN cBound) 2000) := (le_max_right _ 2000).trans (le_max_right _ _)
  set K : ℝ := |hCN| + 14 * Real.sqrt |hDeductionBox| + 3 * Real.sqrt |hDeductionBox| * |hCS| with hK
  set M : ℝ := (Fintype.card (GridParameters Φ β r) : ℝ) with hMDef
  have hScaleCondition : PrimePowerApproximation.isAdmissible2 sc := hR.env.prime_power_scale_of_bounds
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos : (0 : ℝ) < sc.T := by linarith [sc.hundred_le_T]
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hMLeTRoot : M ≤ sc.T ^ (1 / 1000 : ℝ) := hR.env.hMLePow
  have hMNonneg : 0 ≤ M := Nat.cast_nonneg _
  have hUS : US ≤ sc.T ^ (1 / 1000 : ℝ) := hR.hUSLe
  have hTSqLeH : sc.T ^ 2 ≤ h :=
    le_trans (pow_le_pow_right₀ hOneLeT (le_trans (by norm_num) hLeMax)) hR.env.threshold_le_half
  have hOneLeH : 1 ≤ h := le_trans (one_le_pow₀ hOneLeT) hTSqLeH
  have hLogHNonneg : 0 ≤ Real.log h := Real.log_nonneg hOneLeH
  have hf : (1 : ℝ) ≤ 4 ^ segmentDegree β r * ((segmentDegree β r : ℝ) + 1) * sc.T ^ 10 :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith [(Nat.cast_nonneg (segmentDegree β r) : (0 : ℝ) ≤ _)]))
      (one_le_pow₀ hOneLeT)
  have hQPos : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hAuxWidthPos : (0 : ℝ) < smallModulus := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne smallModulus)
  have hQLe : (Q : ℝ) ≤ modulus7 := le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hf) hQLeAux
  have hLogLeUS : Real.log modulus7 ≤ US := by linarith
  have hLogQLe : Real.log Q ≤ US := (Real.log_le_log hQPos hQLe).trans hLogLeUS
  obtain ⟨Q₂, ceilY, Q₃, i₁, i₂, i₃, hQ₂, hFQTwoLeCeilY, hQThreeSpec, hQThreeBound, hQTwoBound, hLogCeilYLe, hModuliSpec, ⟨J₂⟩, ⟨blockCost⟩⟩ :=
    hL hN hRLevel hQLeAux hl₁ hl₂ hmSpan
  obtain ⟨A, hAU⟩ := NestedShiftDistance.remove_basic_tensor (Q₂ := Q₂) B' Z hU
  have hQTwoPos : (0 : ℝ) < Q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₂)
  have hCeilYPos : (0 : ℝ) < ceilY := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ceilY)
  have hQTwoLeCeilY : (Q₂ : ℝ) ≤ ceilY := le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hf) hFQTwoLeCeilY
  have hLogCeilYBound : Real.log ceilY ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hLogCeilYNonneg : 0 ≤ Real.log ceilY := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne ceilY))
  have hLogQTwoLe : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := (Real.log_le_log hQTwoPos hQTwoLeCeilY).trans hLogCeilYBound
  have hLogQThreeLe : Real.log Q₃ ≤ sc.T ^ (1 / 1000 : ℝ) := hModuliSpec.trans hUS
  have hQMulLeQTwo : (Q : ℝ) * sc.T ^ 4 ≤ Q₂ := by
    calc (Q : ℝ) * sc.T ^ 4 = sc.T ^ 2 * sc.T ^ 2 * Q := by ring
      _ ≤ h * sc.T ^ 2 * Q := by gcongr
      _ ≤ Q₂ := hQ₂
  set C : ℝ := max 10 K with hCEq
  have hTenLeC : (10 : ℝ) ≤ C := le_max_left _ _
  have hOneLeTPowC : (1 : ℝ) ≤ sc.T ^ C := Real.one_le_rpow hOneLeT (by linarith)
  have hCastLeQ : (smallModulus : ℝ) ≤ Q := le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hOneLeTPowC) hQ
  have hMLeTPowC : M ≤ sc.T ^ C := hMLeTRoot.trans (Real.rpow_le_rpow_of_exponent_le hOneLeT (by linarith))
  have hMQOneLeQ : M * smallModulus ≤ Q := le_trans (mul_le_mul_of_nonneg_right hMLeTPowC (Nat.cast_nonneg _)) hQ
  have hScaleFromNR := NestedShiftDistance.level_count_le_rpow_one_div_thousand hLeMax hN hR
  have hBlockEstimate := NestedShiftDistance.three_level_error_assembly hScaleCondition hN.one_le_r hScaleFromNR hMLeTRoot J₂ blockCost ζ hζ hQThreeBound hLogQThreeLe hQThreeSpec hLogCeilYBound hLogQTwoLe hq₁
    hQMulLeQTwo hCastLeQ hMQOneLeQ v A B' Z hAU
  have hSAtData := hS hN hRS hQLeAux hFQTwoLeCeilY hY hQ₂ hl₁ hLogLeUS hQTwoBound hLogCeilYLe J J₂ v A B' Z hAU
  have hEstimateAtData := hBoxParams hN hRBox hQLeAux hFQTwoLeCeilY hY hQ₂ hl₁ hLogLeUS hQTwoBound hLogCeilYLe J J₂ v A B' Z hAU
  have hBAtData := hB hN hRBound hFQTwoLeCeilY hQTwoBound hLogCeilYLe hLogQLe hmThree hmSpan J₂ ζ hζ v A B' Z hAU
  have hSp := NestedShiftDistance.split (coordinateSetoid (some (threePoints v)) Q₂ (StructuralData.stack fun x => (J₂ x).toRationalApproximantFamily.toStructuralData))
    (coordinateSetoid (some (threePoints v)) smallModulus (StructuralData.stack fun x => (ζ x).toStructuralData)) (coordinateSetoid (some (threePoints v)) Q (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData))
    A B' Z hAU
  have hC := NestedShiftDistance.gram_lower_bound_of_close_sums _ _ _ _ le_rfl le_rfl hSp.1 hSp.2.1 hSp.2.2.1 hSp.2.2.2
  have hLowDigitSumFive := NestedShiftDistance.low_digit_sum_nonneg sc 5
  have hκ₁ : hKBound6 (sc.T ^ (-3 : ℝ)) (M * Real.log ceilY) ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
    refine NestedShiftDistance.approximation_error_le_scale_five hScaleCondition (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)) (by positivity) ?_
    have e : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      rw [← Real.rpow_add hTPos]
      exact (Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num : (1 / 1000 + 1 / 1000 : ℝ) ≤ 1)).trans
        (Real.rpow_one _).le
    exact (mul_le_mul hMLeTRoot hLogCeilYBound hLogCeilYNonneg (by positivity)).trans e
  have hτ₂ : M * smallModulus / Q ≤ sc.T ^ (-2 : ℝ) := by
    rw [div_le_iff₀ hQPos]
    have e1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (-2 : ℝ) * sc.T ^ C := by
      rw [← Real.rpow_add hTPos]; exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by linarith)
    calc M * smallModulus ≤ sc.T ^ (1 / 1000 : ℝ) * smallModulus := mul_le_mul_of_nonneg_right hMLeTRoot (Nat.cast_nonneg _)
      _ ≤ sc.T ^ (-2 : ℝ) * sc.T ^ C * smallModulus := mul_le_mul_of_nonneg_right e1 (Nat.cast_nonneg _)
      _ = sc.T ^ (-2 : ℝ) * (sc.T ^ C * smallModulus) := by ring
      _ ≤ sc.T ^ (-2 : ℝ) * Q := mul_le_mul_of_nonneg_left hQ (by positivity)
  have hκ₂ : hKBound6 (M * smallModulus / Q) (M * Real.log ceilY) ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
    refine NestedShiftDistance.approximation_error_le_scale_five hScaleCondition (by positivity) hτ₂ (by positivity) ?_
    have e : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      rw [← Real.rpow_add hTPos]
      exact (Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num : (1 / 1000 + 1 / 1000 : ℝ) ≤ 1)).trans
        (Real.rpow_one _).le
    exact (mul_le_mul hMLeTRoot hLogCeilYBound hLogCeilYNonneg (by positivity)).trans e
  have hOneLeDenom : (1 : ℝ) ≤ shiftedLevelCount β r := by
    have : 1 ≤ shiftedLevelCount β r := by unfold shiftedLevelCount; have := hN.one_le_r; omega
    exact_mod_cast this
  have hLowDigitDivLeSelf : PrimePowerApproximation.lowDigitSum sc 5 / (shiftedLevelCount β r : ℝ) ≤ PrimePowerApproximation.lowDigitSum sc 5 := div_le_self hLowDigitSumFive hOneLeDenom
  have hLowDigitSqrtLe : PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt M ≤ PrimePowerApproximation.lowDigitSum sc 5 * Real.sqrt M :=
    mul_le_mul_of_nonneg_right (NestedShiftDistance.scale_one_le_scale_five sc) (Real.sqrt_nonneg _)
  have t1 : 2 * PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt M ≤ 2 * PrimePowerApproximation.lowDigitSum sc 5 * Real.sqrt M := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hLowDigitSqrtLe (by norm_num)
  have t2 : 8 * hKBound6 (sc.T ^ (-3 : ℝ)) (M * Real.log ceilY) ≤ 8 * PrimePowerApproximation.lowDigitSum sc 5 :=
    mul_le_mul_of_nonneg_left hκ₁ (by norm_num)
  have hTwoLowDigitDivLe : 2 * PrimePowerApproximation.lowDigitSum sc 5 / (shiftedLevelCount β r : ℝ) ≤ 2 * PrimePowerApproximation.lowDigitSum sc 5 := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hLowDigitDivLeSelf (by norm_num)
  have hTwoKBoundLe : 2 * hKBound6 (M * smallModulus / Q) (M * Real.log ceilY) ≤ 2 * PrimePowerApproximation.lowDigitSum sc 5 :=
    mul_le_mul_of_nonneg_left hκ₂ (by norm_num)
  have hLowDigitSumEq : 2 * PrimePowerApproximation.lowDigitSum sc 5 * Real.sqrt M + 8 * PrimePowerApproximation.lowDigitSum sc 5 + 2 * PrimePowerApproximation.lowDigitSum sc 5 + 2 * PrimePowerApproximation.lowDigitSum sc 5 =
      2 * PrimePowerApproximation.lowDigitSum sc 5 * Real.sqrt M + 12 * PrimePowerApproximation.lowDigitSum sc 5 := by ring
  have hδ := hBlockEstimate.trans ((add_le_add (add_le_add (add_le_add t1 t2) hTwoLowDigitDivLe) hTwoKBoundLe).trans hLowDigitSumEq.le)
  have hA := NestedShiftDistance.le_sqrt_mul_rpow_mul_sqrt_of_sq_le (normOf_nonneg _) hTPos.le hMNonneg hBAtData.1
  have hX := NestedShiftDistance.le_sqrt_mul_rpow_mul_sqrt_of_sq_le (normOf_nonneg _) hTPos.le hMNonneg hBAtData.2.1
  have hF := NestedShiftDistance.le_sqrt_mul_rpow_mul_sqrt_of_sq_le (normOf_nonneg _) hTPos.le hMNonneg hBAtData.2.2
  have hP := (ZetaTheory.PrimePowerApproximation.IndependentSums.norm_box_le_add ((coordinateSetoid (some (threePoints v)) Q₂ (StructuralData.stack fun x => (J₂ x).toRationalApproximantFamily.toStructuralData)).Y A)
    ((coordinateSetoid (some (threePoints v)) smallModulus (StructuralData.stack fun x => (ζ x).toStructuralData)).Y Z ⊞₂ partitionValue w.A.toEquivariantModel B')).trans
    (add_le_add le_rfl (ZetaTheory.PrimePowerApproximation.IndependentSums.norm_box_le_add ((coordinateSetoid (some (threePoints v)) smallModulus (StructuralData.stack fun x => (ζ x).toStructuralData)).Y Z)
      (partitionValue w.A.toEquivariantModel B')))
  have hε := hSAtData.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self hCS) hLowDigitSumFive)
    (Real.sqrt_nonneg M))
  have hfin := NestedShiftDistance.quadratic_error_bound hC hEstimateAtData (normOf_nonneg _) hA (normOf_nonneg _) (by linarith) dist_nonneg hδ dist_nonneg hε
    (by positivity) hLowDigitSumFive (NestedShiftDistance.rpow_mul_scale_five_le_scale_six_sq sc) hMNonneg (ZetaTheory.PrimePowerApproximation.IndependentSums.sqrt_nat_le_self _)
  have hKC : K * PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * M ≤ C * PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) hMNonneg
  linarith

end ZetaTheory.SieveParams.ShearedNodeEstimates
