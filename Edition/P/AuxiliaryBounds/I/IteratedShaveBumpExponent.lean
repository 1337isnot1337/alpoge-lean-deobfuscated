/- Reading edition
Bounds the iteration count ⌈4L⌉ and the shave rate in terms of L and gives power budget
inequalities. It uses these to produce a constant c for which an iteratively shaved bump
profile satisfies the approximation property with explicit bounds.
-/

module
public import P.AuxiliaryBounds.S.ShortIntervalWeightStatement
public import P.AuxiliaryBounds.I.ImportedChainFromGrowthScale
public import P.AuxiliaryBounds.G.GaloisTwistedSquareRootDescent
public import P.AuxiliaryBounds.I.IteratedShavingExponentBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

private theorem ceil_four_mul_le {xVal2 : ℝ} (hL : 0 ≤ xVal2) : (iterationCount xVal2 : ℝ) ≤ 4 * xVal2 + 1 := by
  unfold iterationCount
  have := Nat.ceil_lt_add_one (show 0 ≤ 4 * xVal2 by linarith)
  linarith

private theorem four_mul_le_ceil {xVal2 : ℝ} : 4 * xVal2 ≤ iterationCount xVal2 := Nat.le_ceil _

private theorem three_le_aux_size {xVal2 : ℝ} (hL : 100 ≤ xVal2) : 3 ≤ shaveRate xVal2 := by
  unfold shaveRate iterationCount
  have : 1 ≤ ⌈4 * xVal2⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h; rw [Nat.ceil_eq_zero] at h; linarith)
  omega

private theorem aux_size_le_sq {xVal2 : ℝ} (hL : 100 ≤ xVal2) : (shaveRate xVal2 : ℝ) ≤ xVal2 ^ 2 := by
  unfold shaveRate
  push_cast
  have := ceil_four_mul_le (show 0 ≤ xVal2 by linarith)
  nlinarith

private theorem aux_bounds_le_pow_max_add_five {xVal2 : ℝ} (hL : 100 ≤ xVal2) {c₀ sExponent : ℕ} {N : ℕ} (hN : (N : ℝ) ≤ 4 * xVal2 + 1) :
    xVal2 ^ c₀ + (2 * N + 1) * (360 * xVal2 + 2 + xVal2 ^ sExponent) ≤ xVal2 ^ (max c₀ sExponent + 5) ∧
      xVal2 ^ c₀ + (12 * N + 2) ≤ xVal2 ^ (max c₀ sExponent + 5) := by
  have hOneLeL4 : (1 : ℝ) ≤ xVal2 := by linarith
  set M := max c₀ sExponent
  set A := xVal2 ^ (M + 2) with hA
  have hA1 : 1 ≤ A := one_le_pow₀ hOneLeL4
  have hLLeA : xVal2 ≤ A := by
    calc xVal2 = xVal2 ^ 1 := (pow_one xVal2).symm
      _ ≤ A := pow_le_pow_right₀ hOneLeL4 (by omega)
  have hLSqLeA : xVal2 ^ 2 ≤ A := pow_le_pow_right₀ hOneLeL4 (by omega)
  have hLPowCZeroLeA : xVal2 ^ c₀ ≤ A := pow_le_pow_right₀ hOneLeL4 (by omega)
  have hLPowLeA : xVal2 ^ sExponent ≤ A := pow_le_pow_right₀ hOneLeL4 (by omega)
  have hLMulPowLeA : xVal2 * xVal2 ^ sExponent ≤ A := by
    calc xVal2 * xVal2 ^ sExponent = xVal2 ^ (sExponent + 1) := by ring
      _ ≤ A := pow_le_pow_right₀ hOneLeL4 (by omega)
  have hMillionLeCube : (10 : ℝ) ^ 6 ≤ xVal2 ^ 3 := by
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ xVal2 ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
  have hsplit : xVal2 ^ (M + 5) = A * xVal2 ^ 3 := by rw [hA, ← pow_add]
  have hNNonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hLPowNonneg : (0 : ℝ) ≤ xVal2 ^ sExponent := by positivity
  have hSumNonneg : (0 : ℝ) ≤ 360 * xVal2 + 2 + xVal2 ^ sExponent := by positivity
  have h1 : (2 * N + 1) * (360 * xVal2 + 2 + xVal2 ^ sExponent) ≤ (8 * xVal2 + 3) * (360 * xVal2 + 2 + xVal2 ^ sExponent) :=
    mul_le_mul_of_nonneg_right (by linarith) hSumNonneg
  have hAMulCube : 4000 * A ≤ A * xVal2 ^ 3 := by nlinarith
  constructor
  · rw [hsplit]; nlinarith
  · rw [hsplit]; nlinarith

theorem exists_smoothed_bump_exponent (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c₀ : ℕ) :
    ∃ c : ℕ, ∀ (w : Setup2 L) (ω : PrimeWeights2) (β : L ≃ₐ[ℚ] L) (S G xVal2 l : ℝ) (b : ℕ) [NeZero b]
    (e₀ : ℝ → ℝ≥0),
    w.GrowthScale ω S G → w.supportedSet ≤ xVal2 → 100 ≤ xVal2 → Real.log S ≤ xVal2 → (∀ P ∈ ω.S, Real.log P ≤ xVal2) →
    xVal2 ^ c ≤ S ^ (1 / 4 : ℝ) →
    S ^ 60 ≤ l → l ^ 2 ≤ G → (∀ P ∈ ω.S, l ^ 2 ≤ P) →
    Measurable e₀ → (∀ x, e₀ x ≤ 1) → (∀ x, 0 ≤ x → (e₀ x : ℝ) ≤ x) → (∀ x, e₀ x ≠ 0 → x ∈ Set.Icc (1 / l) 2) →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * xVal2 →
    w.Has2 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile fun μ => e₀ (μ / l)) β (fun _ => b ^ 6)
      (l * xVal2 ^ c₀) (xVal2 ^ c₀ / S) →
    ∀ (q : ℕ) [NeZero q], w.SizeParams ω S 1 (fun _ : Unit => q) → b ≤ q → Real.log q ≤ S ^ (1 / 4 : ℝ) →
      w.Has2 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile fun μ => iteratedShave xVal2 e₀ (μ / l)) β
        (fun _ => q) (l * (∫ x, (iteratedShave xVal2 e₀ x : ℝ)) * Real.log q + l * xVal2 ^ c) (xVal2 ^ c / S) := by
  obtain ⟨sExponent, hD⟩ := ImportedChain.exists_profile_reduction_bound L
  refine ⟨max c₀ sExponent + 5, ?_⟩
  intro w ω β S G xVal2 l b _ e₀ hreg hcLarge hL hLogLeS hLogP hLc hl hGScale hLogPLe2 hem he1 hex hLogDerivRel hbBound hbL hbase q _ hMemAll hbq hq
  set c := max c₀ sExponent + 5 with hc
  have hOneLeL4 : (1 : ℝ) ≤ xVal2 := by linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have hS0 : (0 : ℝ) < S := by linarith
  have hFourthRootLeS : S ^ (1 / 4 : ℝ) ≤ S := by
    have := Real.rpow_le_rpow_of_exponent_le hS1 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have hLLePow : xVal2 ≤ xVal2 ^ c := le_self_pow₀ hOneLeL4 (by omega)
  have hLPowLeS : xVal2 ^ sExponent ≤ S := le_trans (pow_le_pow_right₀ hOneLeL4 (by omega)) (hLc.trans hFourthRootLeS)
  have hLogPLeS : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP => by linarith [hLogP P hP]
  have hs : ImportedChain.ProductCompatibility w ω S G xVal2 l b sExponent (shaveRate xVal2) :=
    { reg := hreg, hDepth7 := hcLarge, hKGe := three_le_aux_size hL, hKLe24 := aux_size_le_sq hL, hLLarge := hL, hLogSLe9 := hLogLeS,
      hLogPLe := hLogP, hLPowLe3 := hLPowLeS, hSPowLe := hl, hLSqLeG := hGScale, hLSqLeP := hLogPLe2, hBLarge2 := hbBound, bL := hbL, step := hD,
      shrink := ImportedChain.exists_chain_of_growth_scale hreg hLogPLeS }
  clear hD
  have he₀ : ImportedChain.IsAdmissibleScaledProfile l e₀ := ⟨hem, he1, hex, hLogDerivRel⟩
  have hsLeft := hs.l_pos2
  have hsRight := hs.one_le_log_b
  have hOneLeBPowSix : (1 : ℝ) ≤ ((b ^ 6 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (NeZero.ne b))
  have h0 : ImportedChain.HasBoundedCover w ω S l e₀ β (b ^ 6) (l * xVal2 ^ c₀) (xVal2 ^ c₀ / S) :=
    ⟨_, _, hbase, by nlinarith [ImportedChain.profileMass_nonneg hsLeft.le e₀, Real.log_nonneg hOneLeBPowSix], le_rfl⟩
  set N := iterationCount xVal2 with hNEq3
  have hNLe : (N : ℝ) ≤ 4 * xVal2 + 1 := ceil_four_mul_le (by linarith)
  have hFourLLeN : 4 * xVal2 ≤ N := four_mul_le_ceil
  have hSRootLeExp : S ^ (1 / 4 : ℝ) ≤ Real.exp (xVal2 / 4) := by
    rw [Real.rpow_def_of_pos hS0]
    exact Real.exp_le_exp.mpr (by linarith)
  have hExpLeTwoPow : Real.exp (xVal2 / 4) ≤ (2 : ℝ) ^ N := by
    have : (2 : ℝ) ^ N = Real.exp (N * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [this]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.log_two_gt_d9])
  have hTwoPowNPos : (0 : ℝ) < 2 ^ N := by positivity
  have hLogQBound : Real.log q < 2 ^ N * (2 * Real.log b) + 2 * Real.log b := by nlinarith
  obtain ⟨hLPowBound, hNAuxBound⟩ := aux_bounds_le_pow_max_add_five hL (c₀ := c₀) (sExponent := sExponent) hNLe
  have hLinLePow : 180 * xVal2 ≤ xVal2 ^ c := by
    have hCubeLePow : xVal2 ^ 3 ≤ xVal2 ^ c := pow_le_pow_right₀ hOneLeL4 (by omega)
    have h2 : 180 ≤ xVal2 * xVal2 := by nlinarith
    have : 180 * xVal2 ≤ xVal2 ^ 3 := by
      calc 180 * xVal2 ≤ (xVal2 * xVal2) * xVal2 := mul_le_mul_of_nonneg_right h2 (by linarith)
        _ = xVal2 ^ 3 := by ring
    linarith
  have hSixLogBLeFourthRoot : 6 * Real.log b ≤ S ^ (1 / 4 : ℝ) := by linarith
  have hU : hs.U = l * (360 * xVal2 + 2 + xVal2 ^ sExponent) := rfl
  have hMainBound : 2 * l * S ^ (1 / 4 : ℝ) + (l * xVal2 ^ c₀ + (2 * N + 1) * hs.U) ≤ l * S := by
    rw [hU]
    have : l * xVal2 ^ c₀ + (2 * N + 1) * (l * (360 * xVal2 + 2 + xVal2 ^ sExponent)) =
        l * (xVal2 ^ c₀ + (2 * N + 1) * (360 * xVal2 + 2 + xVal2 ^ sExponent)) := by ring
    rw [this]
    have hHundredLeFourthRoot : 100 ≤ S ^ (1 / 4 : ℝ) := by linarith
    have hSt : S = (S ^ (1 / 4 : ℝ)) ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hS0.le]; norm_num
    have hThreeFourthRootsLeS : 3 * S ^ (1 / 4 : ℝ) ≤ S := by
      have hHundredCubeLeRootCube := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hHundredLeFourthRoot 3
      have hFourthRootPowSplit : (S ^ (1 / 4 : ℝ)) ^ 4 = S ^ (1 / 4 : ℝ) * (S ^ (1 / 4 : ℝ)) ^ 3 := by ring
      calc 3 * S ^ (1 / 4 : ℝ) ≤ S ^ (1 / 4 : ℝ) * (S ^ (1 / 4 : ℝ)) ^ 3 := by nlinarith
        _ = S := by rw [← hFourthRootPowSplit, ← hSt]
    nlinarith [mul_le_mul_of_nonneg_left hLPowBound hsLeft.le, mul_le_mul_of_nonneg_left hLc hsLeft.le]
  have hInvSqrtMulSEqSqrt : S ^ (-(1 / 2) : ℝ) * S = S ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add_one hS0.ne']; norm_num
  have hFourthRootLeSqrt : S ^ (1 / 4 : ℝ) ≤ S ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
  have hFracSumLe : xVal2 ^ c₀ / S + (12 * N + 2) / S ≤ xVal2 ^ c / S := by
    rw [← add_div]; exact div_le_div_of_nonneg_right hNAuxBound hS0.le
  have hFracSumLeRoot : xVal2 ^ c₀ / S + (12 * N + 2) / S ≤ S ^ (-(1 / 2) : ℝ) := by
    refine hFracSumLe.trans ?_
    rw [div_le_iff₀ hS0, hInvSqrtMulSEqSqrt]
    exact hLc.trans hFourthRootLeSqrt
  have hInvSqrtLeOne : S ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS1 (by norm_num)
  obtain ⟨B, err, hH, hB, hErrBound⟩ := hs.iterate_bound_of_nonneg_gain he₀ h0 q hbq hq hLogQBound hSixLogBLeFourthRoot hFourthRootLeS hMainBound hFracSumLeRoot hInvSqrtLeOne
  refine ImportedChain.has_mono2 w hH ?_ (hErrBound.trans hFracSumLe)
  rw [hU] at hB
  unfold ImportedChain.profileMass at hB
  have : l * xVal2 ^ c₀ + (2 * N + 1) * (l * (360 * xVal2 + 2 + xVal2 ^ sExponent)) ≤ l * xVal2 ^ c := by
    have e1 : l * xVal2 ^ c₀ + (2 * N + 1) * (l * (360 * xVal2 + 2 + xVal2 ^ sExponent)) =
        l * (xVal2 ^ c₀ + (2 * N + 1) * (360 * xVal2 + 2 + xVal2 ^ sExponent)) := by ring
    rw [e1]; exact mul_le_mul_of_nonneg_left hLPowBound hsLeft.le
  have e2 : l * (∫ x, (iteratedShave xVal2 e₀ x : ℝ)) * Real.log q =
      l * (∫ x, ((reduceProfile (shaveRate xVal2))^[N] e₀ x : ℝ)) * Real.log q := rfl
  rw [e2]
  linarith

end ZeroEstimates.Field.Quantitative2
