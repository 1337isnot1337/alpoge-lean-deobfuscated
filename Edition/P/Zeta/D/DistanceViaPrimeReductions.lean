/- Reading edition
For two path-approximable elements, shows that for most good primes their distance is
bounded by the distance of their prime reductions plus twice the third error level.
-/

module

public import P.Zeta.S.StackedFamilyDefinitions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFlag.PushedEvalPathApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate ZetaTheory.GradedFlag ZetaTheory.GradedFlag.StackedFamilyDefinitions

variable {w : ZeroEstimates.Setup2}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

set_option maxHeartbeats 800000 in
theorem dist_le_reduced_dist_most_primes {sc : InfiniteDepthScaling} (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) {x x' : w.A.M.F}
    (hx : w.PathApproximation x (2 * sc.T ^ (1 / 100 : ℝ) * sc.G) ((2 * sc.T ^ (1 / 100 : ℝ) * sc.G) ^ 9 / 10 ^ 9) (2 / sc.T))
    (hx' : w.PathApproximation x' (2 * sc.T ^ (1 / 100 : ℝ) * sc.G) ((2 * sc.T ^ (1 / 100 : ℝ) * sc.G) ^ 9 / 10 ^ 9) (2 / sc.T)) :
    sc.ω.ForMostGoodPrimes (PrimePowerApproximation.lowDigitSum sc 5 / 4) fun P => dist x x' ≤ dist (w.A.restrictValue P x) (w.A.restrictValue P x') + 2 * PrimePowerApproximation.lowDigitSum sc 3 := by
  classical
  set T := sc.T with hTEq4
  set G := sc.G with hGEq2
  set u : ℝ := T ^ (1 / 100 : ℝ) with hu
  set R : ℝ := 2 * u * G with hR
  set B : ℝ := R ^ 9 / 10 ^ 9 with hB
  set lowDigitSumThree := PrimePowerApproximation.lowDigitSum sc 3 with hRw
  set lowDigitSumFive := PrimePowerApproximation.lowDigitSum sc 5 with hRwAux
  have hHundredLeT : (100 : ℝ) ≤ T := sc.hundred_le_T
  have hTLeG : T ≤ G := sc.threshold_le_half
  have hTPos : 0 < T := by linarith
  have hTNeZero : T ≠ 0 := hTPos.ne'
  have hOneLeT : 1 ≤ T := by linarith
  have hGPos : 0 < G := by linarith
  have hOneLeG : 1 ≤ G := by linarith
  have hu1 : 1 ≤ u := Real.one_le_rpow hOneLeT (by norm_num)
  have hULeT : u ≤ T := by
    calc u ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = T := Real.rpow_one T
  have hRNonneg : 0 ≤ R := mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hGPos.le
  have hRLeTwoGSq : R ≤ 2 * G ^ 2 := by
    have h := mul_le_mul_of_nonneg_right (hULeT.trans hTLeG) hGPos.le
    rw [hR]; nlinarith
  set S : ℝ := R + 1 with hS
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have hSNeZero : S ≠ 0 := hS0.ne'
  have hSLeThreeGSq : S ≤ 3 * G ^ 2 := by nlinarith
  set δ : ℝ := 1 / T ^ 2 with hδ
  have hDeltaPos : 0 < δ := div_pos one_pos (pow_pos hTPos 2)
  have hDeltaLeOneDivT : δ ≤ 1 / T := by
    rw [hδ, div_le_div_iff₀ (pow_pos hTPos 2) hTPos]; nlinarith
  have hRS : R + 2 * δ ≤ S := by
    have : 1 / T ≤ 1 / 100 := by
      rw [div_le_div_iff₀ hTPos (by norm_num)]; linarith
    linarith
  set L := Real.log T with hL
  have hTEqExpL : T = Real.exp L := (Real.exp_log hTPos).symm
  have hFiveThousandLeL : 5000 ≤ L := by
    have hTenPowFiveThousandLeT : (10 : ℝ) ^ 5000 ≤ T := hScaled8.1
    have hOneLeLogTen : (1 : ℝ) ≤ Real.log 10 := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log 10 := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have h := Real.log_le_log (by positivity) hTenPowFiveThousandLeT
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have hLowThreeEqExp : lowDigitSumThree = Real.exp (L * (-(1 / 27))) := by
    rw [hRw]
    show sc.T ^ (-((1 / 3 : ℝ) ^ 3)) = _
    rw [Real.rpow_def_of_pos hTPos]
    norm_num
    all_goals exact hL.symm
  have hLowFiveEqExp : lowDigitSumFive = Real.exp (L * (-(1 / 243))) := by
    rw [hRwAux]
    show sc.T ^ (-((1 / 3 : ℝ) ^ 5)) = _
    rw [Real.rpow_def_of_pos hTPos]
    norm_num
    all_goals exact hL.symm
  have hSplitPos : 0 < lowDigitSumThree := by rw [hLowThreeEqExp]; exact Real.exp_pos _
  have hOneDivTEqExpNeg : 1 / T = Real.exp (-L) := by
    rw [Real.exp_neg, ← hTEqExpL, one_div]
  have hOneDivTLeSplit : 1 / T ≤ lowDigitSumThree := by
    rw [hOneDivTEqExpNeg, hLowThreeEqExp]; exact Real.exp_le_exp.2 (by linarith)
  have hOneDivTPos : 0 < 1 / T := div_pos one_pos hTPos
  have hOneDivTLeEps : 1 / T ≤ lowDigitSumFive := by
    rw [hOneDivTEqExpNeg, hLowFiveEqExp]; exact Real.exp_le_exp.2 (by linarith)
  have hSixteenDivTLeLowThree : 16 / T ≤ lowDigitSumThree := by
    have hsplit : Real.exp (L * (-(1 / 27))) = Real.exp (-L) * Real.exp (L * (26 / 27)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hSixteenLeExp : (16 : ℝ) ≤ Real.exp (L * (26 / 27)) := by
      linarith [Real.add_one_le_exp (L * (26 / 27))]
    have h' : 16 / T = Real.exp (-L) * 16 := by rw [div_eq_mul_one_div, hOneDivTEqExpNeg]; ring
    rw [h', hLowThreeEqExp, hsplit]
    exact mul_le_mul_of_nonneg_left hSixteenLeExp (Real.exp_pos _).le
  set K : ℝ := lowDigitSumThree ^ 2 / (32 * S) with hK
  have hK0 : 0 < K := div_pos (pow_pos hSplitPos 2) (by linarith)
  have hGTLeGDivE : G * T ≤ G / sc.e := by
    rw [le_div_iff₀ sc.tPowInvPos]
    have h1 : sc.e * T ≤ 1 := by
      have := sc.power_bound
      rw [le_div_iff₀ hTPos] at this
      linarith
    nlinarith
  have hGTTwentyLeLambda : (G * T) ^ 20 ≤ sc.ω.Λ :=
    (pow_le_pow_left₀ (by positivity) hGTLeGDivE 20).trans sc.lambdaLe
  have hLambdaPos : 0 < sc.ω.Λ := lt_of_lt_of_le (by positivity) hGTTwentyLeLambda
  have hRatioLeLowFiveQuarter : (B + B + 2000 * S * (2 * S / δ)) / (K * sc.ω.Λ) ≤ lowDigitSumFive / 4 := by
    rw [div_le_iff₀ (mul_pos hK0 hLambdaPos)]
    have hB' : B ≤ 512 * G ^ 18 := by
      have h1 : B ≤ R ^ 9 := div_le_self (pow_nonneg hRNonneg 9) (by norm_num)
      have h2 : R ^ 9 ≤ (2 * G ^ 2) ^ 9 := pow_le_pow_left₀ hRNonneg hRLeTwoGSq 9
      calc B ≤ _ := h1.trans h2
        _ = 512 * G ^ 18 := by ring
    have hTwoSDivDeltaEq : 2 * S / δ = 2 * S * T ^ 2 := by rw [hδ]; field_simp
    have hTSqLeGSq : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ hTPos.le hTLeG 2
    have hS2 : S ^ 2 ≤ 9 * G ^ 4 :=
      (pow_le_pow_left₀ hS0.le hSLeThreeGSq 2).trans (le_of_eq (by ring))
    have hGSixLeGEighteen : G ^ 6 ≤ G ^ 18 := pow_le_pow_right₀ hOneLeG (by norm_num)
    have hmid : 2000 * S * (2 * S / δ) ≤ 36000 * G ^ 18 := by
      rw [hTwoSDivDeltaEq]
      calc 2000 * S * (2 * S * T ^ 2) = 4000 * S ^ 2 * T ^ 2 := by ring
        _ ≤ 4000 * (9 * G ^ 4) * G ^ 2 := by gcongr
        _ = 36000 * G ^ 6 := by ring
        _ ≤ 36000 * G ^ 18 := by gcongr
    have hScaledGEighteenBound : 10 ^ 5 * G ^ 18 ≤ lowDigitSumFive / 4 * (K * sc.ω.Λ) := by
      have heq : lowDigitSumFive / 4 * (K * sc.ω.Λ) = lowDigitSumFive * lowDigitSumThree ^ 2 * sc.ω.Λ / (128 * S) := by
        rw [hK]; field_simp; ring
      rw [heq, le_div_iff₀ (by linarith)]
      have hCoeffLeTSeventeen : (384 * 10 ^ 5 : ℝ) ≤ T ^ 17 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hHundredLeT 17)
      have hGTwentyNonneg : 0 ≤ G ^ 20 := by positivity
      calc 10 ^ 5 * G ^ 18 * (128 * S) ≤ 10 ^ 5 * G ^ 18 * (128 * (3 * G ^ 2)) := by gcongr
        _ = (384 * 10 ^ 5) * G ^ 20 := by ring
        _ ≤ T ^ 17 * G ^ 20 := mul_le_mul_of_nonneg_right hCoeffLeTSeventeen hGTwentyNonneg
        _ = (1 / T) * (1 / T) ^ 2 * (G * T) ^ 20 := by field_simp
        _ ≤ lowDigitSumFive * lowDigitSumThree ^ 2 * sc.ω.Λ := by
          have h1 : (1 / T) * (1 / T) ^ 2 ≤ lowDigitSumFive * lowDigitSumThree ^ 2 :=
            mul_le_mul hOneDivTLeEps (pow_le_pow_left₀ hOneDivTPos.le hOneDivTLeSplit 2) (by positivity)
              (hOneDivTPos.le.trans hOneDivTLeEps)
          exact mul_le_mul h1 hGTTwentyLeLambda (by positivity) (mul_nonneg (hOneDivTPos.le.trans hOneDivTLeEps) (sq_nonneg _))
    have hGPowNonneg : 0 ≤ G ^ 18 := by positivity
    linarith
  obtain ⟨y, z, hy, hz, -, -, -, hYZRelation⟩ := w.exists_box_sum_approx hx hx' hDeltaPos hRS hRS
  refine (hYZRelation sc.ω K hK0).mono sc.ω hRatioLeLowFiveQuarter fun P _ hP => ?_
  obtain ⟨-, hP2⟩ := hP
  have hSKEq : 8 * S * K = (lowDigitSumThree / 2) ^ 2 := by rw [hK]; field_simp; ring
  rw [hSKEq] at hP2
  have hDistYZNonneg : 0 ≤ dist y z := dist_nonneg
  have ha0 : 0 ≤ dist (w.A.restrictValue P y) (w.A.restrictValue P z) := dist_nonneg
  have hc0 : 0 ≤ lowDigitSumThree / 2 := by linarith
  have hsq : dist y z ^ 2 ≤ (dist (w.A.restrictValue P y) (w.A.restrictValue P z) + lowDigitSumThree / 2) ^ 2 := by
    nlinarith [mul_nonneg ha0 hc0]
  have hyz : dist y z ≤ dist (w.A.restrictValue P y) (w.A.restrictValue P z) + lowDigitSumThree / 2 := by
    by_contra hcon
    push_neg at hcon
    have h := mul_self_lt_mul_self (add_nonneg ha0 hc0) hcon
    rw [← sq, ← sq] at h
    linarith
  have hr1 := w.reduceFiltration_dist_le P y x
  have hReductionZX := w.reduceFiltration_dist_le P z x'
  have h4 := dist_triangle4 x y z x'
  have hReducedDistTriangle := dist_triangle4 (w.A.restrictValue P y) (w.A.restrictValue P x) (w.A.restrictValue P x') (w.A.restrictValue P z)
  have c1 : dist x y = dist y x := dist_comm _ _
  have c2 : dist (w.A.restrictValue P x') (w.A.restrictValue P z) = dist (w.A.restrictValue P z) (w.A.restrictValue P x') := dist_comm _ _
  have hTwoDivT : 2 / T = 2 * (1 / T) := by ring
  have hSixteenDivT : 16 / T = 16 * (1 / T) := by ring
  linarith

end ZetaTheory.GradedFlag.PushedEvalPathApproximation
