/- Reading edition
Fixes an iteration count of about 4L and shaving rate twenty times that, proves elementary
bounds on them, and shows a uniform exponent exists so iterated shaving of a bump
preserves the main growth estimate.
-/

module
public import P.AuxiliaryBounds.S.SingleLayerResidueApproximation
public import P.AuxiliaryBounds.R.RescaledSingleLayerUniformBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

def iterationCount (L : ℝ) : ℕ := ⌈4 * L⌉₊

def shaveRate (L : ℝ) : ℕ := 20 * iterationCount L

def iteratedShave (L : ℝ) (e₀ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := (reduceProfile (shaveRate L))^[iterationCount L] e₀

private theorem iterationCount_le {L : ℝ} (hL : 0 ≤ L) : (iterationCount L : ℝ) ≤ 4 * L + 1 := by
  unfold iterationCount
  have := Nat.ceil_lt_add_one (show 0 ≤ 4 * L by linarith)
  linarith

private theorem le_iterationCount {L : ℝ} : 4 * L ≤ iterationCount L := Nat.le_ceil _

private theorem three_le_shaveRate {L : ℝ} (hL : 100 ≤ L) : 3 ≤ shaveRate L := by
  unfold shaveRate iterationCount
  have : 1 ≤ ⌈4 * L⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h; rw [Nat.ceil_eq_zero] at h; linarith)
  omega

private theorem shaveRate_le_sq {L : ℝ} (hL : 100 ≤ L) : (shaveRate L : ℝ) ≤ L ^ 2 := by
  unfold shaveRate
  push_cast
  have := iterationCount_le (show 0 ≤ L by linarith)
  nlinarith

private theorem power_budget_bounds {L : ℝ} (hL : 100 ≤ L) {c₀ sExponent : ℕ} {N : ℕ} (hN : (N : ℝ) ≤ 4 * L + 1) :
    L ^ c₀ + (2 * N + 1) * (360 * L + 2 + L ^ sExponent) ≤ L ^ (max c₀ sExponent + 5) ∧
      L ^ c₀ + (12 * N + 2) ≤ L ^ (max c₀ sExponent + 5) := by
  have hOneLeL4 : (1 : ℝ) ≤ L := by linarith
  set M := max c₀ sExponent
  set A := L ^ (M + 2) with hA
  have hA1 : 1 ≤ A := one_le_pow₀ hOneLeL4
  have hLLeA : L ≤ A := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ A := pow_le_pow_right₀ hOneLeL4 (by omega)
  have hLSqLeA : L ^ 2 ≤ A := pow_le_pow_right₀ hOneLeL4 (by omega)
  have hLPowCZeroLeA : L ^ c₀ ≤ A := pow_le_pow_right₀ hOneLeL4 (by omega)
  have hLPowRLeA : L ^ sExponent ≤ A := pow_le_pow_right₀ hOneLeL4 (by omega)
  have hLMulPowRLeA : L * L ^ sExponent ≤ A := by
    calc L * L ^ sExponent = L ^ (sExponent + 1) := by ring
      _ ≤ A := pow_le_pow_right₀ hOneLeL4 (by omega)
  have hMillionLeLCube : (10 : ℝ) ^ 6 ≤ L ^ 3 := by
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
  have hsplit : L ^ (M + 5) = A * L ^ 3 := by rw [hA, ← pow_add]
  have hNNonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hLPowRNonneg : (0 : ℝ) ≤ L ^ sExponent := by positivity
  have hLinearAddPowNonneg : (0 : ℝ) ≤ 360 * L + 2 + L ^ sExponent := by positivity
  have h1 : (2 * N + 1) * (360 * L + 2 + L ^ sExponent) ≤ (8 * L + 3) * (360 * L + 2 + L ^ sExponent) :=
    mul_le_mul_of_nonneg_right (by linarith) hLinearAddPowNonneg
  have hFourThousandALeACube : 4000 * A ≤ A * L ^ 3 := by nlinarith
  constructor
  · rw [hsplit]; nlinarith
  · rw [hsplit]; nlinarith

theorem exists_smoothed_bump_exponent (c₀ : ℕ) : ∃ c : ℕ, ∀ (w : Setup2) (ω : PrimeWeights2) (S G L l : ℝ) (b : ℕ) [NeZero b]
    (e₀ : ℝ → ℝ≥0),
    GrowthScale ω S G → 100 ≤ L → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) → L ^ c ≤ S ^ (1 / 4 : ℝ) →
    S ^ 60 ≤ l → l ^ 2 ≤ G → (∀ P ∈ ω.S, l ^ 2 ≤ P) →
    Measurable e₀ → (∀ x, e₀ x ≤ 1) → (∀ x, 0 ≤ x → (e₀ x : ℝ) ≤ x) → (∀ x, e₀ x ≠ 0 → x ∈ Set.Icc (1 / l) 2) →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * L →
    w.Has2 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile fun μ => e₀ (μ / l)) (fun _ => b ^ 6)
      (l * L ^ c₀) (L ^ c₀ / S) →
    ∀ (q : ℕ) [NeZero q], SizeParams ω S 1 (fun _ : Unit => q) → b ≤ q → Real.log q ≤ S ^ (1 / 4 : ℝ) →
      w.Has2 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile fun μ => iteratedShave L e₀ (μ / l)) (fun _ => q)
        (l * (∫ x, (iteratedShave L e₀ x : ℝ)) * Real.log q + l * L ^ c) (L ^ c / S) := by
  obtain ⟨sExponent, hD⟩ := ImportedChain.exists_profile_reduction_bound
  refine ⟨max c₀ sExponent + 5, ?_⟩
  intro w ω S G L l b _ e₀ hreg hL hLogLeS hLogP hLc hl hGScale hLogPAux hem he1 hex hExpAux hbBound hbL hbase q _ hMemAll hbq hq
  set c := max c₀ sExponent + 5 with hc
  have hOneLeL4 : (1 : ℝ) ≤ L := by linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1]
  have hS0 : (0 : ℝ) < S := by linarith
  have hFourthRootLeS : S ^ (1 / 4 : ℝ) ≤ S := by
    have := Real.rpow_le_rpow_of_exponent_le hS1 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have hLLeLPowC : L ≤ L ^ c := le_self_pow₀ hOneLeL4 (by omega)
  have hLPowRLeS : L ^ sExponent ≤ S := le_trans (pow_le_pow_right₀ hOneLeL4 (by omega)) (hLc.trans hFourthRootLeS)
  have hLogPLeS : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP => by linarith [hLogP P hP]
  have hs : ImportedChain.ProductCompatibility w ω S G L l b sExponent (shaveRate L) :=
    { reg := hreg, hKGe := three_le_shaveRate hL, hKLe24 := shaveRate_le_sq hL, hLLarge := hL, hLogSLe9 := hLogLeS,
      hLogPLe := hLogP, hLPowLe3 := hLPowRLeS, hSPowLe := hl, hLSqLeG := hGScale, hLSqLeP := hLogPAux, hBLarge2 := hbBound, bL := hbL, step := hD,
      shrink := ImportedChain.exists_chain_of_growth_scale hreg hLogPLeS }
  clear hD
  have he₀ : ImportedChain.IsAdmissibleScaledProfile l e₀ := ⟨hem, he1, hex, hExpAux⟩
  have hsLeft := hs.l_pos2
  have hsRight := hs.one_le_log_b
  have hOneLeBPowSix : (1 : ℝ) ≤ ((b ^ 6 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (NeZero.ne b))
  have h0 : ImportedChain.HasBoundedCover w ω S l e₀ (b ^ 6) (l * L ^ c₀) (L ^ c₀ / S) :=
    ⟨_, _, hbase, by nlinarith [ImportedChain.profileMass_nonneg hsLeft.le e₀, Real.log_nonneg hOneLeBPowSix], le_rfl⟩
  set N := iterationCount L with hNEq3
  have hNLeFourLAddOne : (N : ℝ) ≤ 4 * L + 1 := iterationCount_le (by linarith)
  have hFourLLeN : 4 * L ≤ N := le_iterationCount
  have hFourthRootLeExp : S ^ (1 / 4 : ℝ) ≤ Real.exp (L / 4) := by
    rw [Real.rpow_def_of_pos hS0]
    exact Real.exp_le_exp.mpr (by linarith)
  have hExpLeTwoPowN : Real.exp (L / 4) ≤ (2 : ℝ) ^ N := by
    have : (2 : ℝ) ^ N = Real.exp (N * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [this]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.log_two_gt_d9])
  have hTwoPowNPos : (0 : ℝ) < 2 ^ N := by positivity
  have hLogQBound : Real.log q < 2 ^ N * (2 * Real.log b) + 2 * Real.log b := by nlinarith
  obtain ⟨hLPowBound, hNAuxBound⟩ := power_budget_bounds hL (c₀ := c₀) (sExponent := sExponent) hNLeFourLAddOne
  have hScaledLLeLPowC : 180 * L ≤ L ^ c := by
    have hLCubeLeLPowC : L ^ 3 ≤ L ^ c := pow_le_pow_right₀ hOneLeL4 (by omega)
    have h2 : 180 ≤ L * L := by nlinarith
    have : 180 * L ≤ L ^ 3 := by
      calc 180 * L ≤ (L * L) * L := mul_le_mul_of_nonneg_right h2 (by linarith)
        _ = L ^ 3 := by ring
    linarith
  have hSixLogBLeFourthRoot : 6 * Real.log b ≤ S ^ (1 / 4 : ℝ) := by linarith
  have hHundredLeFourthRoot : 100 ≤ S ^ (1 / 4 : ℝ) := by linarith
  have hSt : S = (S ^ (1 / 4 : ℝ)) ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS0.le]; norm_num
  have hThreeFourthRootsLeS : 3 * S ^ (1 / 4 : ℝ) ≤ S := by
    have hHundredCubeLeRootCube := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hHundredLeFourthRoot 3
    have hFourthRootPowSplit : (S ^ (1 / 4 : ℝ)) ^ 4 = S ^ (1 / 4 : ℝ) * (S ^ (1 / 4 : ℝ)) ^ 3 := by ring
    calc 3 * S ^ (1 / 4 : ℝ) ≤ S ^ (1 / 4 : ℝ) * (S ^ (1 / 4 : ℝ)) ^ 3 := by nlinarith
      _ = S := by rw [← hFourthRootPowSplit, ← hSt]
  have hU : hs.U = l * (360 * L + 2 + L ^ sExponent) := rfl
  have hSumLeSmallLMulS : 2 * l * S ^ (1 / 4 : ℝ) + (l * L ^ c₀ + (2 * N + 1) * hs.U) ≤ l * S := by
    rw [hU]
    have : l * L ^ c₀ + (2 * N + 1) * (l * (360 * L + 2 + L ^ sExponent)) =
        l * (L ^ c₀ + (2 * N + 1) * (360 * L + 2 + L ^ sExponent)) := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left hLPowBound hsLeft.le, mul_le_mul_of_nonneg_left hLc hsLeft.le]
  have hInvSqrtMulSEqSqrt : S ^ (-(1 / 2) : ℝ) * S = S ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add_one hS0.ne']; norm_num
  have hFourthRootLeSqrt : S ^ (1 / 4 : ℝ) ≤ S ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
  have hSumDivLeLPowDivS : L ^ c₀ / S + (12 * N + 2) / S ≤ L ^ c / S := by
    rw [← add_div]; exact div_le_div_of_nonneg_right hNAuxBound hS0.le
  have hSumDivLeInvSqrt : L ^ c₀ / S + (12 * N + 2) / S ≤ S ^ (-(1 / 2) : ℝ) := by
    refine hSumDivLeLPowDivS.trans ?_
    rw [div_le_iff₀ hS0, hInvSqrtMulSEqSqrt]
    exact hLc.trans hFourthRootLeSqrt
  have hInvSqrtLeOne : S ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS1 (by norm_num)
  obtain ⟨B, err, hH, hB, hErrBound⟩ := hs.iterate_bound_of_nonneg_gain he₀ h0 q hbq hq hLogQBound hSixLogBLeFourthRoot hFourthRootLeS hSumLeSmallLMulS hSumDivLeInvSqrt hInvSqrtLeOne
  refine ImportedChain.has_mono2 w hH ?_ (hErrBound.trans hSumDivLeLPowDivS)
  rw [hU] at hB
  unfold ImportedChain.profileMass at hB
  have : l * L ^ c₀ + (2 * N + 1) * (l * (360 * L + 2 + L ^ sExponent)) ≤ l * L ^ c := by
    have e1 : l * L ^ c₀ + (2 * N + 1) * (l * (360 * L + 2 + L ^ sExponent)) =
        l * (L ^ c₀ + (2 * N + 1) * (360 * L + 2 + L ^ sExponent)) := by ring
    rw [e1]; exact mul_le_mul_of_nonneg_left hLPowBound hsLeft.le
  have e2 : l * (∫ x, (iteratedShave L e₀ x : ℝ)) * Real.log q =
      l * (∫ x, ((reduceProfile (shaveRate L))^[N] e₀ x : ℝ)) * Real.log q := rfl
  rw [e2]
  linarith

end ZeroEstimates
