/- Reading edition
Shows the Gram pairing of two regular families evaluated at a nondegenerate residue map is
within a squared decay term of the cross energy of their weights.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.G.GramBoxEstimates
public import P.PrimeCoordinates.R.RenamingGroupStabilizerProjections

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section


namespace ZetaTheory.PrimePowerApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate GramBoxEstimates

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

set_option maxHeartbeats 800000 in
theorem gram_regular_near_crossEnergy (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hLogQBound4 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : isAdmissible2 sc) (hAVanish : w.VanishingWeights sc Q a)
    (hVanishingB2 : w.VanishingWeights sc Q b)
    (hMinVanish : w.VanishingWeights sc Q ((1 / 2 : ℝ≥0) • (a + b))) {hLower7 : CellStableFamily w sc q ((1 / 2 : ℝ≥0) • (a + b))} (hLowerApprox2 : CellApproximationBounds hLower7)
    {ζ : CellStableFamily w sc q a} {ζ' : CellStableFamily w sc q b} (hζ : CellApproximationBounds ζ) (hζ' : CellApproximationBounds ζ')
    {X : SampleDomain → ZMod q} (hX : Uniform2 X) : |pairing2 (ζ.Y X) (ζ'.Y X) - crossEnergy sc.n a b| ≤ lowDigitSum sc 2 ^ 2 / 100 := by
  classical
  obtain ⟨hTBound, hNLogYBound, he⟩ := hT
  have hTLower := sc.hundred_le_T
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by norm_num) hTLower
  have hOneLeT : 1 ≤ sc.T := le_trans (by norm_num) hTLower
  obtain ⟨S, hSDef⟩ : ∃ S : ℝ, S = sc.T ^ (1 / 1000 : ℝ) := ⟨_, rfl⟩
  obtain ⟨t, htDef⟩ : ∃ t : ℝ, t = sc.T ^ (-(1 / 4) : ℝ) := ⟨_, rfl⟩
  have hTenPowFiveLeS : (10 : ℝ) ^ 5 ≤ S := by
    have h1 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hTBound (by norm_num)
    have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = (10 : ℝ) ^ 5 := by
      rw [← Real.rpow_natCast (10 : ℝ) 5000, ← Real.rpow_mul (by norm_num),
        show ((5000 : ℕ) : ℝ) * (1 / 1000) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hSDef]; linarith
  have hS1 : 1 ≤ S := le_trans (by norm_num) hTenPowFiveLeS
  have hSixteenHundredLeT : (1600 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (1600 : ℝ) ≤ 10 ^ 4) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hTBound
  clear hTBound
  have hSLeSq : S ≤ S ^ 2 := by nlinarith
  have hsq : ∀ r : ℝ, 0 ≤ r → r ^ 2 ≤ S + 1 → r ≤ 2 * S := fun r hr h => by
    rcases le_or_gt r (2 * S) with h' | hc
    · exact h'
    · exfalso
      linarith only [mul_lt_mul' hc.le hc (by linarith : (0 : ℝ) ≤ 2 * S) (by linarith : (0 : ℝ) < r), h, hS1, hSLeSq]
  have hSSqLeT : S ^ 2 ≤ sc.T := by
    rw [hSDef, ← Real.rpow_two, ← Real.rpow_mul hTPos.le]
    calc sc.T ^ (1 / 1000 * 2 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = sc.T := Real.rpow_one _
  have htPos : 0 < t := by rw [htDef]; exact Real.rpow_pos_of_pos hTPos _
  have htLeOne : t ≤ 1 := by rw [htDef]; exact Real.rpow_le_one_of_one_le_of_nonpos hOneLeT (by norm_num)
  have hInvTEqFourth : sc.T⁻¹ = t ^ 4 := by
    rw [htDef, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le,
      show (-(1 / 4 : ℝ)) * ((4 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have hOneDivTEqFourth : 1 / sc.T = t ^ 4 := by rw [one_div, hInvTEqFourth]
  have htFourthLeSq : t ^ 4 ≤ t ^ 2 := pow_le_pow_of_le_one htPos.le htLeOne (by norm_num)
  have htSqLeSelf : t ^ 2 ≤ t := by nlinarith
  have hFourthPowLeOne : t ^ 4 ≤ 1 := by linarith
  have hLogQLeS2 : Real.log Q ≤ S := by rw [hSDef]; exact hLogQBound4
  have hTwoSLeSq : 2 * S ≤ S ^ 2 := by nlinarith
  have hLogQLeHalfT : Real.log Q ≤ sc.T / 2 := by linarith
  have hNLogYLeS : sc.n * Real.log sc.Y ≤ S := by rw [hSDef]; exact hNLogYBound
  have hScaledErrorBounds : 100 * sc.e * sc.T ≤ t ^ 4 ∧ 1600 * (sc.e * sc.T) ≤ (sc.T ^ 2)⁻¹ := by
    have hNegPowEqInv : sc.T ^ (-20 : ℝ) = (sc.T ^ 20)⁻¹ := by
      rw [Real.rpow_neg hTPos.le]; norm_cast
    have h1 : sc.e * sc.T ≤ (sc.T ^ 20)⁻¹ * sc.T :=
      mul_le_mul_of_nonneg_right (he.trans hNegPowEqInv.le) hTPos.le
    have hInvPowMulT : (sc.T ^ 20)⁻¹ * sc.T = (sc.T ^ 19)⁻¹ := by field_simp
    have hp : 1600 * sc.T ^ 2 ≤ sc.T ^ 19 := by
      have : sc.T ≤ sc.T ^ 17 := le_self_pow₀ hOneLeT (by norm_num)
      calc 1600 * sc.T ^ 2 ≤ sc.T ^ 17 * sc.T ^ 2 := by gcongr; linarith
        _ = sc.T ^ 19 := by ring
    have h2 : 1600 * (sc.T ^ 19)⁻¹ ≤ (sc.T ^ 2)⁻¹ := by
      rw [show (1600 : ℝ) * (sc.T ^ 19)⁻¹ = 1600 / sc.T ^ 19 by ring, show (sc.T ^ 2)⁻¹ = 1 / sc.T ^ 2 by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h3 : (sc.T ^ 2)⁻¹ ≤ sc.T⁻¹ := inv_anti₀ hTPos (by nlinarith)
    rw [hInvPowMulT] at h1
    have hErrorMulTNonneg : 0 ≤ sc.e * sc.T := mul_nonneg sc.tPowInvPos.le hTPos.le
    constructor <;> linarith
  obtain ⟨hErrorFourthBound, hSecondBound6⟩ := hScaledErrorBounds
  obtain ⟨B, hBNondeg, hBX⟩ := PrimeCoordinates.exists_nondegenerate_indep (ZMod Q) hX.1
  have hBXNondeg : Uniform2 (fun o => (B o, X o)) := nondegenerate_pair_iff.2 ⟨hBNondeg, hX, hBX⟩
  have hB' : Uniform2 (shift2 B (lift2 X)) := by
    have h := Indep.shearMatrix hBNondeg hBX fun x : ZMod q => Equiv.addRight (((x.val : ℤ)) : ZMod Q)
    exact h.1
  have hBLoc : Loc B := hBNondeg.1
  have hBPartitionInFixedPolar : InFixedPolar (partitionValue w.A.toEquivariantModel B) := polar_partitionElement hBLoc
  have hFf : Invariant2 B (partitionValue w.A.toEquivariantModel B) := partitionElement_fixedByStabilizer hBLoc
  have hH : norm2 (partitionValue w.A.toEquivariantModel B) ^ 2 = Real.log Q := by
    rw [normFromZero_partitionElement_sq hBLoc, Uniform2.H hBNondeg, ZMod.card]
  have hGramPartitionZero : ∀ p : w.A.M.F, Invariant2 X p → pairing2 p (partitionValue w.A.toEquivariantModel B) = 0 := fun p hp => by
    have h := DigitPartitions.gram_box_indep hBX hBPartitionInFixedPolar hFf (zero_fixedByStabilizer2 (w := w) X) hp
    rw [box_zero, gram_zero_left4] at h
    rw [inner_comm]; exact h
  have hCellA := ζ.cell Q hQ hLogQLeHalfT hAVanish B X hBXNondeg
  have hCellStep := ζ'.cell Q hQ hLogQLeHalfT hVanishingB2 B X hBXNondeg
  have hCellMid := hLower7.cell Q hQ hLogQLeHalfT hMinVanish B X hBXNondeg
  have fx : Invariant2 X (ζ.Y X) := ζ.fix X hX
  have hStepFixed : Invariant2 X (ζ'.Y X) := ζ'.fix X hX
  have hMidFixed : Invariant2 X (hLower7.Y X) := hLower7.fix X hX
  have hAWeightEstimate := hAVanish.normSq_sub_crossEnergy_le w hB'
  have hStepWeightEstimate := hVanishingB2.normSq_sub_crossEnergy_le w hB'
  have hMidWeightEstimate := hMinVanish.normSq_sub_crossEnergy_le w hB'
  have hInnerDiffAStep := hAVanish.abs_inner_sub_le_norm_mul_dist w hVanishingB2 hB'
  have hInnerAMid := hAVanish.abs_inner_sub_le_norm_mul_dist w hMinVanish hB'
  have iBM := hVanishingB2.abs_inner_sub_le_norm_mul_dist w hMinVanish hB'
  have xA := hζ.norm_sq_eq_weighted_step_sum X hX
  have hStepModelEstimate := hζ'.norm_sq_eq_weighted_step_sum X hX
  have mM := hLowerApprox2.norm_sq_eq_weighted_step_sum X hX
  have hWeightALeS := (crossEnergy_self_le hAVanish hB').trans hNLogYLeS
  have hWeightStepLeS := (crossEnergy_self_le hVanishingB2 hB').trans hNLogYLeS
  have hWeightMidLeS := (crossEnergy_self_le hMinVanish hB').trans hNLogYLeS
  have I : ∀ {c d : ℕ → ℝ → ℝ≥0} (_ : w.VanishingWeights sc Q c) (_ : w.VanishingWeights sc Q d) (k : ℕ),
      Integrable (fun μ => (c k μ : ℝ) * d k μ / μ) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    fun hWeightsC hWeightsD k => integrable_weight_product_div hWeightsC.toBoundedStep.1 hWeightsD.toBoundedStep.1 hWeightsC.le_one hWeightsD.le_one hWeightsC.supp k
  have hInnerRowA := crossEnergy_midpoint_right (n := sc.n) (I hAVanish hAVanish) (I hAVanish hVanishingB2)
  have hInnerRowB := crossEnergy_midpoint_right (n := sc.n) (I hVanishingB2 hAVanish) (I hVanishingB2 hVanishingB2)
  have hInnerRowMid := crossEnergy_midpoint_right (n := sc.n) (I hMinVanish hAVanish) (I hMinVanish hVanishingB2)
  have hCompareBA := crossEnergy_comm sc.n b a
  have hCompareMidA := crossEnergy_comm sc.n ((1 / 2 : ℝ≥0) • (a + b)) a
  have hCompareMidB := crossEnergy_comm sc.n ((1 / 2 : ℝ≥0) • (a + b)) b
  set F := partitionValue w.A.toEquivariantModel B with hF
  set u := hAVanish.Y (shift2 B (lift2 X)) with hu
  set v := hVanishingB2.Y (shift2 B (lift2 X)) with hWitness
  set z := hMinVanish.Y (shift2 B (lift2 X)) with hz
  set x := ζ.Y X with hx
  set y := ζ'.Y X with hy
  set midValue := hLower7.Y X with aut_preserves_and_inverse
  rw [hOneDivTEqFourth] at xA hStepModelEstimate mM
  have nu : norm2 u ≤ 2 * S := hsq _ (normOf_nonneg _) (by rw [abs_le] at hAWeightEstimate; linarith only [hAWeightEstimate.2, hWeightALeS, hErrorFourthBound, hFourthPowLeOne])
  have hNormVLeTwoS : norm2 v ≤ 2 * S := hsq _ (normOf_nonneg _) (by rw [abs_le] at hStepWeightEstimate; linarith only [hStepWeightEstimate.2, hWeightStepLeS, hErrorFourthBound, hFourthPowLeOne])
  have nz : norm2 z ≤ 2 * S := hsq _ (normOf_nonneg _) (by rw [abs_le] at hMidWeightEstimate; linarith only [hMidWeightEstimate.2, hWeightMidLeS, hErrorFourthBound, hFourthPowLeOne])
  have hNormXLeTwoS : norm2 x ≤ 2 * S := hsq _ (normOf_nonneg _) (by rw [abs_le] at xA; linarith only [xA.2, hWeightALeS, hFourthPowLeOne])
  have ny : norm2 y ≤ 2 * S := hsq _ (normOf_nonneg _) (by rw [abs_le] at hStepModelEstimate; linarith only [hStepModelEstimate.2, hWeightStepLeS, hFourthPowLeOne])
  have nm : norm2 midValue ≤ 2 * S := hsq _ (normOf_nonneg _) (by rw [abs_le] at mM; linarith only [mM.2, hWeightMidLeS, hFourthPowLeOne])
  have hNormFLeTwoS : norm2 F ≤ 2 * S := hsq _ (normOf_nonneg _) (by rw [hH]; linarith only [hLogQLeS2])
  have hSt : t ^ 4 ≤ S * t ^ 4 := le_mul_of_one_le_left (by positivity) hS1
  have hFixedDistEstimate : ∀ j c : w.A.M.F, Invariant2 X c → dist (j ⊞₂ F) (c ⊞₂ F) ≤ 1 / sc.T → norm2 j ≤ 2 * S →
      norm2 c ≤ 2 * S → |norm2 j ^ 2 - norm2 c ^ 2| ≤ 2 * t ^ 4 → |pairing2 j F| ≤ 5 * S * t ^ 4 := by
    intro j c hCFixed d1 hj hc hq
    rw [hOneDivTEqFourth] at d1
    have h := abs_gram_le_of_orthogonal j c F (hGramPartitionZero c hCFixed)
    have s1 : norm2 (j ⊞₂ F) + norm2 (c ⊞₂ F) ≤ 8 * S := by
      have := norm_from_zero_box_le4 j F; have := norm_from_zero_box_le4 c F; linarith
    have p1 : dist (j ⊞₂ F) (c ⊞₂ F) * (norm2 (j ⊞₂ F) + norm2 (c ⊞₂ F)) ≤ t ^ 4 * (8 * S) :=
      mul_le_mul d1 s1 (add_nonneg (normOf_nonneg _) (normOf_nonneg _)) (by positivity)
    calc |pairing2 j F| ≤ _ := h
      _ ≤ (t ^ 4 * (8 * S) + 2 * t ^ 4) / 2 := by gcongr
      _ ≤ 5 * S * t ^ 4 := by linarith only [hSt]
  have hα := hFixedDistEstimate u x fx hCellA nu hNormXLeTwoS (by
    rw [abs_le] at hAWeightEstimate xA ⊢; constructor <;> linarith only [hAWeightEstimate.1, hAWeightEstimate.2, xA.1, xA.2, hErrorFourthBound])
  have hβ := hFixedDistEstimate v y hStepFixed hCellStep hNormVLeTwoS ny (by
    rw [abs_le] at hStepWeightEstimate hStepModelEstimate ⊢; constructor <;> linarith only [hStepWeightEstimate.1, hStepWeightEstimate.2, hStepModelEstimate.1, hStepModelEstimate.2, hErrorFourthBound])
  have hμ := hFixedDistEstimate z midValue hMidFixed hCellMid nz nm (by
    rw [abs_le] at hMidWeightEstimate mM ⊢; constructor <;> linarith only [hMidWeightEstimate.1, hMidWeightEstimate.2, mM.1, mM.2, hErrorFourthBound])
  have hmid : dist (u ⊞₂ v) ((2 : ℝ≥0) • z) ^ 2 ≤ 1600 * (sc.e * sc.T) := by
    have e1 : norm2 ((2 : ℝ≥0) • z) ^ 2 = 4 * norm2 z ^ 2 := by rw [normOf_smul]; push_cast; ring
    have e2 : pairing2 (u ⊞₂ v) ((2 : ℝ≥0) • z) = 2 * pairing2 z (u ⊞₂ v) := by
      rw [inner_smul_right2, inner_comm (u ⊞₂ v) z]; push_cast; ring
    have ib := inner_box_left_of_compatible z u v
    have c1 := inner_comm z u
    have c2 := inner_comm z v
    have n1 := normOf_box_sq u v
    rw [dist_sq_eq_norm_sq_sub_inner, e1, e2, n1]
    rw [abs_le] at hAWeightEstimate hStepWeightEstimate hMidWeightEstimate hInnerDiffAStep hInnerAMid iBM
    linarith only [hAWeightEstimate.1, hAWeightEstimate.2, hStepWeightEstimate.1, hStepWeightEstimate.2, hMidWeightEstimate.1, hMidWeightEstimate.2, hInnerDiffAStep.1, hInnerDiffAStep.2, hInnerAMid.1, hInnerAMid.2, iBM.1, iBM.2, ib, c1, c2,
      hInnerRowA, hInnerRowB, hInnerRowMid, hCompareBA, hCompareMidA, hCompareMidB]
  have hDistSumDoubleLeInvT : dist (u ⊞₂ v) ((2 : ℝ≥0) • z) ≤ sc.T⁻¹ := by
    have h : dist (u ⊞₂ v) ((2 : ℝ≥0) • z) ^ 2 ≤ sc.T⁻¹ ^ 2 := by rw [inv_pow]; linarith only [hmid, hSecondBound6]
    exact (pow_le_pow_iff_left₀ dist_nonneg (inv_nonneg.2 hTPos.le) two_ne_zero).1 h
  have hγ : |pairing2 (u ⊞₂ v) F - 2 * pairing2 z F| ≤ 2 * S * t ^ 4 := by
    have h := abs_inner_sub_le_norm_mul_dist F (u ⊞₂ v) ((2 : ℝ≥0) • z)
    rw [inner_comm F (u ⊞₂ v), inner_comm F ((2 : ℝ≥0) • z), inner_smul_left2] at h
    push_cast at h
    calc _ ≤ norm2 F * dist (u ⊞₂ v) ((2 : ℝ≥0) • z) := h
      _ ≤ 2 * S * t ^ 4 := by rw [← hInvTEqFourth]; exact mul_le_mul hNormFLeTwoS hDistSumDoubleLeInvT dist_nonneg (by linarith)
  have hGramDiffLe : pairing2 (u ⊞₂ v) F - pairing2 u F - pairing2 v F ≤ 25 * S * t ^ 4 := by
    rw [abs_le] at hγ hα hβ hμ
    linarith only [hγ.1, hγ.2, hα.1, hβ.1, hμ.1, hμ.2]
  have hUVGramEstimate := gram_box_box_expansion_le u v F nu hNormVLeTwoS hNormFLeTwoS hGramDiffLe
  have hXYGramEstimate := gram_box_box_expansion_le x y F hNormXLeTwoS ny hNormFLeTwoS (δ := 0) (by
    rw [hGramPartitionZero x fx, hGramPartitionZero y hStepFixed, hGramPartitionZero (x ⊞₂ y) (EquivariantPartitions.fixed_box fx hStepFixed)]; norm_num)
  simp only [mul_zero, Real.sqrt_zero, add_zero] at hXYGramEstimate
  have hDistYFVFLeFourth : dist (y ⊞₂ F) (v ⊞₂ F) ≤ t ^ 4 := by rw [dist_comm, ← hOneDivTEqFourth]; exact hCellStep
  have dX : dist (x ⊞₂ F) (u ⊞₂ F) ≤ t ^ 4 := by rw [dist_comm, ← hOneDivTEqFourth]; exact hCellA
  have t1 := abs_inner_sub_le_norm_mul_dist (x ⊞₂ F) (y ⊞₂ F) (v ⊞₂ F)
  have t2 := abs_inner_sub_le_norm_mul_dist (v ⊞₂ F) (x ⊞₂ F) (u ⊞₂ F)
  have hNormXFLeFourS : norm2 (x ⊞₂ F) ≤ 4 * S := by have := norm_from_zero_box_le4 x F; linarith
  have hNormVFLeFourS : norm2 (v ⊞₂ F) ≤ 4 * S := by have := norm_from_zero_box_le4 v F; linarith
  have p1 : norm2 (x ⊞₂ F) * dist (y ⊞₂ F) (v ⊞₂ F) ≤ 4 * S * t ^ 4 :=
    mul_le_mul hNormXFLeFourS hDistYFVFLeFourth dist_nonneg (by linarith)
  have p2 : norm2 (v ⊞₂ F) * dist (x ⊞₂ F) (u ⊞₂ F) ≤ 4 * S * t ^ 4 :=
    mul_le_mul hNormVFLeFourS dX dist_nonneg (by linarith)
  have c1 := inner_comm (x ⊞₂ F) (v ⊞₂ F)
  have c2 := inner_comm (v ⊞₂ F) (u ⊞₂ F)
  have r1 : √(2 * (25 * S * t ^ 4)) ≤ 8 * S * t ^ 2 := by
    rw [show 8 * S * t ^ 2 = √((8 * S * t ^ 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by linarith only [mul_le_mul_of_nonneg_right hSLeSq (by positivity : (0 : ℝ) ≤ t ^ 4), (by positivity : (0 : ℝ) ≤ S ^ 2 * t ^ 4)])
  have hA1 : S * t ^ 4 ≤ S ^ 2 * t ^ 2 := mul_le_mul hSLeSq htFourthLeSq (by positivity) (by positivity)
  have hA2 : S ^ 2 * t ^ 2 ≤ S ^ 2 * t := mul_le_mul_of_nonneg_left htSqLeSelf (by positivity)
  have hScaledSqrtLe : 2 * S * √(2 * (25 * S * t ^ 4)) ≤ 16 * S ^ 2 * t ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left r1 (by positivity : (0 : ℝ) ≤ 2 * S)]
  have r2 : 25 * S * t ^ 4 + 2 * S * √(2 * (25 * S * t ^ 4)) ≤ 41 * S ^ 2 * t ^ 2 := by linarith only [hScaledSqrtLe, hA1]
  have hNestedSqrtLe : √(2 * (25 * S * t ^ 4 + 2 * S * √(2 * (25 * S * t ^ 4)))) ≤ 10 * S * t := by
    rw [show 10 * S * t = √((10 * S * t) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by linarith only [r2, sq_nonneg (S * t)])
  have hTripleSqrtLe : 3 * (2 * S) * √(2 * (25 * S * t ^ 4)) ≤ 48 * S ^ 2 * t ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left r1 (by positivity : (0 : ℝ) ≤ 6 * S)]
  have hFourfoldNestedSqrtLe : 4 * (2 * S) * √(2 * (25 * S * t ^ 4 + 2 * S * √(2 * (25 * S * t ^ 4)))) ≤ 80 * S ^ 2 * t := by
    linarith only [mul_le_mul_of_nonneg_left hNestedSqrtLe (by positivity : (0 : ℝ) ≤ 8 * S)]
  have fin : 25000 * (S ^ 2 * t) ≤ lowDigitSum sc 2 ^ 2 := by
    have hSqMulTEq : S ^ 2 * t = sc.T ^ ((1 / 1000 : ℝ) * 2 + -(1 / 4)) := by
      rw [Real.rpow_add hTPos, Real.rpow_mul hTPos.le, Real.rpow_two, hSDef, htDef]
    have hScaleSqFactor : lowDigitSum sc 2 ^ 2 = sc.T ^ ((1 / 1000 : ℝ) * 2 + -(1 / 4)) * sc.T ^ (29 / 1125 : ℝ) := by
      unfold lowDigitSum
      rw [← Real.rpow_add hTPos, ← Real.rpow_two, ← Real.rpow_mul hTPos.le]
      congr 1
      norm_num
    have hSLeRpowT : S ≤ sc.T ^ (29 / 1125 : ℝ) := by
      rw [hSDef]; exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
    rw [hScaleSqFactor, ← hSqMulTEq]
    have h0 : 0 ≤ S ^ 2 * t := by positivity
    have hTwentyFiveThousandLeS : (25000 : ℝ) ≤ S := le_trans (by norm_num) hTenPowFiveLeS
    linarith only [mul_le_mul_of_nonneg_left hSLeRpowT h0, mul_le_mul_of_nonneg_left hTwentyFiveThousandLeS h0]
  have hx0 := hGramPartitionZero x fx
  have hy0 := hGramPartitionZero y hStepFixed
  rw [abs_le] at hUVGramEstimate hXYGramEstimate hInnerDiffAStep hα hβ t1 t2 ⊢
  constructor <;> linarith only [hUVGramEstimate.1, hUVGramEstimate.2, hXYGramEstimate.1, hXYGramEstimate.2, hInnerDiffAStep.1, hInnerDiffAStep.2, hα.1, hα.2, hβ.1, hβ.2, t1.1, t1.2,
    t2.1, t2.2, c1, c2, p1, p2, hx0, hy0, hErrorFourthBound, hScaledSqrtLe, hTripleSqrtLe, hFourfoldNestedSqrtLe, hA1, hA2, hSt, fin]

end ZetaTheory.PrimePowerApproximation
