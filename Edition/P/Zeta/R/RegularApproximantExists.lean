/- Reading edition
Shows that when log q is below T^(1/1000), any approximant at modulus q yields a regular
cell-compatible family with the same underlying graded family.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.P.PartitionShiftEntropy
public import P.ZeroEstimates.V.VanishingWeightPartitionGramEstimate
public import P.ZeroEstimates.B.BinaryEntropySquareRootEstimates
public import P.ZeroEstimates.M.ModularDigitCarryEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling}

theorem exists_regular_of_approximant (hT : isAdmissible2 sc) {q : ℕ} [NeZero q] (hqLeExp : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ)) {a : ℕ → ℝ → ℝ≥0}
    (J : w.VanishingWeights sc q a) : ∃ ζ : CellStableFamily w sc q a, ζ.toStructuralData = J.toRationalApproximantFamily.toStructuralData ∧ CellApproximationBounds ζ := by
  obtain ⟨-, -, hTFinal⟩ := hT
  have hHundredLeT := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = sc.T⁻¹ := ⟨_, rfl⟩
  have htPos : 0 < t := by rw [ht]; positivity
  have htLeHundredth : t ≤ 1 / 100 := by rw [ht, one_div]; exact inv_anti₀ (by norm_num) hHundredLeT
  have htT : t * sc.T = 1 := by rw [ht, inv_mul_cancel₀ hTPos.ne']
  have hOneDivTEqt : 1 / sc.T = t := by rw [ht, one_div]
  have he : sc.e ≤ t ^ 20 := by
    have h : sc.T ^ (-20 : ℝ) = t ^ 20 := by
      rw [Real.rpow_neg hTPos.le, ht, inv_pow, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [← h]; exact hTFinal
  have htPowTwentyLeSq : t ^ 20 ≤ t ^ 2 := pow_le_pow_of_le_one htPos.le (by linarith) (by norm_num)
  have htPowNineteenLeSq : t ^ 19 ≤ t ^ 2 := pow_le_pow_of_le_one htPos.le (by linarith) (by norm_num)
  have hHundredETLeInvT : 100 * sc.e * sc.T ≤ 1 / sc.T := by
    have h1 : 100 * sc.e * sc.T ≤ 100 * t ^ 20 * sc.T :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) hTPos.le
    have h2 : 100 * t ^ 20 * sc.T = 100 * t ^ 19 := by
      rw [show 100 * t ^ 20 * sc.T = 100 * t ^ 19 * (t * sc.T) by ring, htT, mul_one]
    rw [hOneDivTEqt]
    nlinarith
  refine ⟨{ toStructuralData := J.toRationalApproximantFamily.toStructuralData, cell := ?_ }, rfl, ⟨fun X hX => ?_, fun X hX => ?_, fun X hX => ?_⟩⟩
  · intro Q _ hQ hQAux J' B X hBX
    have hPairBX : Uniform2 (pair2 B X) := hBX
    obtain ⟨hBNondeg, hXNondeg, hBXCompat⟩ := nondegenerate_pair_iff.1 hPairBX
    have hShiftNondeg : Uniform2 (shift2 B (lift2 X)) :=
      Locality.nondegenerate_fst_of_pair (hPairBX.pair_add_function_of_snd (fun x : ZMod q => ((x.val : ℤ) : ZMod Q)))
    have hQPos : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    have hqDivQLe : (q : ℝ) / Q ≤ t ^ 10 := by
      rw [div_le_iff₀ hQPos]
      have hPowerLowerBound : t ^ 10 * sc.T ^ 10 = 1 := by rw [← mul_pow, htT, one_pow]
      calc (q : ℝ) = t ^ 10 * ((q : ℝ) * sc.T ^ 10) := by rw [mul_left_comm, hPowerLowerBound, mul_one]
        _ ≤ t ^ 10 * Q := mul_le_mul_of_nonneg_left hQ (by positivity)
    have hQLeLargerQ : q ≤ Q := by
      have h1 : (q : ℝ) ≤ q * sc.T ^ 10 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
      exact_mod_cast h1.trans hQ
    have hLiftMismatchBound : prob (fun o => lift2 (shift2 B (lift2 X)) o ≠ (fun b : ZMod Q => ((b.val : ℕ) : ℤ)) (B o) + lift2 X o) ≤
        (q : ℝ) / Q := by
      refine (ZeroEstimates.FrameShift.prob_mono10 (B := fun ω => Q - q ≤ (B ω).val) fun ω h => ?_).trans ?_
      · by_contra hlt
        push_neg at hlt
        apply h
        have hXValLtQ : (X ω).val < q := ZMod.val_lt _
        have hx : ((((X ω).val : ℤ) : ZMod Q)).val = (X ω).val := by
          rw [Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        have hV : (shift2 B (lift2 X) ω).val = (B ω).val + (X ω).val := by
          show (B ω + (((X ω).val : ℤ) : ZMod Q)).val = _
          rw [ZMod.val_add_of_lt (by rw [hx]; omega), hx]
        show (((shift2 B (lift2 X) ω).val : ℕ) : ℤ) = (((B ω).val : ℕ) : ℤ) + (((X ω).val : ℕ) : ℤ)
        rw [hV]
        push_cast
        ring
      · refine (ZeroEstimates.FrameShift.prob_le_val_le hBNondeg (Q - q)).trans ?_
        rw [Nat.sub_sub_self hQLeLargerQ]
    have hcard : (Fintype.card (ZMod Q) : ℝ) ≤ Real.exp sc.T := by
      rw [ZMod.card]
      calc (Q : ℝ) = Real.exp (Real.log Q) := (Real.exp_log hQPos).symm
        _ ≤ Real.exp sc.T := Real.exp_le_exp.2 (by linarith)
    have het : sc.e / sc.T ≤ t ^ 2 := by
      rw [div_eq_mul_inv, ← ht, sq]
      exact mul_le_mul_of_nonneg_right (he.trans (pow_le_of_le_one htPos.le (by linarith) (by norm_num))) htPos.le
    have hTauLeEighth : sc.τ ≤ t ^ 8 := by
      refine sc.tauBound2.trans ?_
      calc (sc.e / sc.T) ^ 4 ≤ (t ^ 2) ^ 4 := pow_le_pow_left₀ (div_nonneg sc.tPowInvPos.le hTPos.le) het 4
        _ = t ^ 8 := by ring
    have hPowerLowerBound : t ^ 10 ≤ t ^ 8 := pow_le_pow_of_le_one htPos.le (by linarith) (by norm_num)
    have htPowEightLeSq : t ^ 8 ≤ t ^ 2 := pow_le_pow_of_le_one htPos.le (by linarith) (by norm_num)
    have hx0 : 0 ≤ (q : ℝ) / Q + sc.τ := add_nonneg (by positivity) sc.tauPos.le
    have hRatioAddTauLeTwoEighth : (q : ℝ) / Q + sc.τ ≤ 2 * t ^ 8 := by linarith
    have htSqLet : t ^ 2 ≤ t := by nlinarith
    have hRatioAddTauLeHalf : (q : ℝ) / Q + sc.τ ≤ 1 / 2 := by linarith
    have hd := PartitionShiftEntropy.dist_box_partition_le_entropy_half w J' J hBNondeg.1 hcard hXNondeg hBXCompat.symm
      (fun b : ZMod Q => ((b.val : ℕ) : ℤ)) hShiftNondeg hRatioAddTauLeHalf hLiftMismatchBound
    have hsx : √((q : ℝ) / Q + sc.τ) ≤ t := by
      have hEightLeTwo : 2 * t ^ 8 ≤ t ^ 2 := by
        have htPowSixLeHundredth : t ^ 6 ≤ 1 / 100 := (pow_le_of_le_one htPos.le (by linarith) (by norm_num)).trans htLeHundredth
        have htPowEightEqMul : t ^ 8 = t ^ 2 * t ^ 6 := by ring
        rw [htPowEightEqMul]
        nlinarith [sq_nonneg t]
      rw [← Real.sqrt_sq htPos.le]
      exact Real.sqrt_le_sqrt (by linarith)
    have hRatioAddTauMulTLeSqrt : ((q : ℝ) / Q + sc.τ) * sc.T ≤ √((q : ℝ) / Q + sc.τ) := by
      have hs : √((q : ℝ) / Q + sc.τ) * sc.T ≤ 1 := by
        rw [← htT]; exact mul_le_mul_of_nonneg_right hsx hTPos.le
      calc ((q : ℝ) / Q + sc.τ) * sc.T = √((q : ℝ) / Q + sc.τ) * (√((q : ℝ) / Q + sc.τ) * sc.T) := by
            rw [← mul_assoc, Real.mul_self_sqrt hx0]
        _ ≤ √((q : ℝ) / Q + sc.τ) * 1 := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
        _ = √((q : ℝ) / Q + sc.τ) := mul_one _
    have hf := entropy_error_le hx0 (sq_nonneg t) hRatioAddTauLeHalf (by rw [← pow_mul]; exact hRatioAddTauLeTwoEighth) hRatioAddTauMulTLeSqrt
    have hfin : dist (J'.Y (shift2 B (lift2 X)) ⊞₂ partitionValue w.A.toEquivariantModel B) (J.Y X ⊞₂ partitionValue w.A.toEquivariantModel B) ≤ 1 / sc.T := by
      rw [hOneDivTEqt]
      nlinarith
    exact hfin
  · exact (J.normSq_sub_crossEnergy_le w hX).trans hHundredETLeInvT
  · exact (J.gram_self_near_totalWeight w hX).trans hHundredETLeInvT
  · obtain ⟨y, hy, hd⟩ := J.approx X hX
    exact ⟨y, hy, hd.trans sc.power_bound⟩

end ZetaTheory.PrimePowerApproximation
