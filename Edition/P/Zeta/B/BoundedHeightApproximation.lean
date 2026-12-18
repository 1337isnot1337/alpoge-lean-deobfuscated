/- Reading edition
Proves standalone logarithm and power estimates, including lower bounds for
`PrimePowerApproximation.lowDigitSum sc 6` and `PrimePowerApproximation.lowDigitSum sc 7`
for large `sc.T`, and separately approximates `partitionValue` and `filterFamily` values
for injective `gridLiftInt` encodings by elements bounded by Θ⁸ or Θ¹⁰, under `Uniform2`
and stated size and logarithm bounds. Despite its name,
`dist_partition_le_of_disagreement` assumes no disagreement. It gives a Θ⁸-bounded
approximant within δ of `partitionValue`.
-/

module
public import P.Zeta.F.FoldAndEncodingBoundedApproximation
public import P.Zeta.E.EntropyBoundForEncodings
public import P.Zeta.P.PrimePowerApproximationConditions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.Supply.BoundedHeightApprox

open ZetaTheory.Filter
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells

theorem le_rpow_inv_thousand_of_pow_le {a T : ℝ} (ha : 0 ≤ a) (h : a ^ 1000 ≤ T) : a ≤ T ^ (1 / 1000 : ℝ) := by
  calc a = (a ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
    _ ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)

theorem lowDigitSum_six_ge_of_large (sc : InfiniteDepthScaling) (hT : 62500 ≤ sc.T) : 250 / sc.T ≤ PrimePowerApproximation.lowDigitSum sc 6 := by
  have hTPos : 0 < sc.T := by linarith
  have hs : (250 : ℝ) ≤ Real.sqrt sc.T := by
    have := Real.abs_le_sqrt (show (250 : ℝ) ^ 2 ≤ sc.T by norm_num; linarith)
    rwa [abs_of_pos (by norm_num)] at this
  have hSqrtTPos : 0 < Real.sqrt sc.T := by linarith
  have h1 : sc.T ^ (-(1 / 2 : ℝ)) ≤ PrimePowerApproximation.lowDigitSum sc 6 := by
    unfold PrimePowerApproximation.lowDigitSum
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h2 : 250 / sc.T ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hTPos.le, ← Real.sqrt_eq_rpow, div_le_iff₀ hTPos]
    have hSqrtTMulSelf : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt hTPos.le
    calc (250 : ℝ) ≤ Real.sqrt sc.T := hs
      _ = (Real.sqrt sc.T)⁻¹ * sc.T := by
        rw [eq_inv_mul_iff_mul_eq₀ hSqrtTPos.ne']; exact hSqrtTMulSelf
  exact h2.trans h1

theorem lowDigitSum_seven_ge_of_large (sc : InfiniteDepthScaling) (hT : 100 ≤ sc.T) : 2 * (sc.T ^ 2)⁻¹ ≤ PrimePowerApproximation.lowDigitSum sc 7 := by
  have hTPos : 0 < sc.T := by linarith
  have hi : sc.T⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hT
  have hInvTNonneg : 0 ≤ sc.T⁻¹ := inv_nonneg.mpr hTPos.le
  have h1 : sc.T ^ (-1 : ℝ) ≤ PrimePowerApproximation.lowDigitSum sc 7 := by
    unfold PrimePowerApproximation.lowDigitSum
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [Real.rpow_neg_one] at h1
  have e : (sc.T ^ 2)⁻¹ = sc.T⁻¹ * sc.T⁻¹ := by rw [sq, mul_inv]
  rw [e]
  nlinarith

theorem log_inv_div_le_sq {o a Θ : ℝ} (ho : 0 < o) (ha : 1 ≤ a) (hlo : Real.log o⁻¹ ≤ Θ)
    (hALe : a ≤ Θ ^ 2 / 2) (hΘ : 100 ≤ Θ) : Real.log (o / a)⁻¹ ≤ Θ ^ 2 := by
  have ha0 : 0 < a := by linarith
  rw [inv_div, div_eq_mul_inv, Real.log_mul ha0.ne' (inv_pos.mpr ho).ne']
  have : Real.log a ≤ a - 1 := Real.log_le_sub_one_of_pos ha0
  nlinarith

theorem coeff_bound_log_le {A κ Θ : ℝ} {j C : ℕ} (hΘ : 100 ≤ Θ) (hA : 1 ≤ A) (hLogALe : Real.log A ≤ Θ) (hOneLeC9 : 1 ≤ C)
    (hCLeTheta : (C : ℝ) ≤ Θ) (hOneLeKappa : 1 ≤ κ) (hKappaLeTheta : κ ≤ Θ) (hj1 : 1 ≤ j) (hjLeTheta : (j : ℝ) ≤ Θ) :
    1 ≤ A * (C : ℝ) ^ j * (κ * j) ^ C ∧ Real.log (3 * (A * (C : ℝ) ^ j * (κ * j) ^ C)) ≤ 4 * Θ ^ 3 := by
  have hOneLeC : (1 : ℝ) ≤ C := by exact_mod_cast hOneLeC9
  have hOneLeJ : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hOneLeKappaJ : 1 ≤ κ * j := one_le_mul_of_one_le_of_one_le hOneLeKappa hOneLeJ
  have hP1 : 1 ≤ (C : ℝ) ^ j := one_le_pow₀ hOneLeC
  have hP2 : 1 ≤ (κ * j) ^ C := one_le_pow₀ hOneLeKappaJ
  have hOneLeACPow : 1 ≤ A * (C : ℝ) ^ j := one_le_mul_of_one_le_of_one_le hA hP1
  refine ⟨one_le_mul_of_one_le_of_one_le hOneLeACPow hP2, ?_⟩
  have n1 : A * (C : ℝ) ^ j ≠ 0 := (lt_of_lt_of_le one_pos hOneLeACPow).ne'
  have hKappaPowNe : (κ * j) ^ C ≠ 0 := (lt_of_lt_of_le one_pos hP2).ne'
  have hProdNe : A * (C : ℝ) ^ j * (κ * j) ^ C ≠ 0 := mul_ne_zero n1 hKappaPowNe
  have hANe : A ≠ 0 := by linarith
  have hCPowNe : (C : ℝ) ^ j ≠ 0 := (lt_of_lt_of_le one_pos hP1).ne'
  rw [Real.log_mul (by norm_num) hProdNe, Real.log_mul n1 hKappaPowNe, Real.log_mul hANe hCPowNe, Real.log_pow, Real.log_pow]
  have hLogThreeLe : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have hLogCLe : Real.log C ≤ Θ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hLogKappaJLe : Real.log (κ * j) ≤ Θ ^ 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < κ * j by linarith)
    have : κ * j ≤ Θ * Θ := mul_le_mul hKappaLeTheta hjLeTheta (by linarith) (by linarith)
    nlinarith
  have hLogCNonneg : 0 ≤ Real.log C := Real.log_nonneg hOneLeC
  have hLogKappaJNonneg : 0 ≤ Real.log (κ * j) := Real.log_nonneg hOneLeKappaJ
  have e1 : (j : ℝ) * Real.log C ≤ Θ * Θ := mul_le_mul hjLeTheta hLogCLe hLogCNonneg (by linarith)
  have e2 : (C : ℝ) * Real.log (κ * j) ≤ Θ * Θ ^ 2 := mul_le_mul hCLeTheta hLogKappaJLe hLogKappaJNonneg (by linarith)
  have hThetaMulSelfLeCube : Θ * Θ ≤ Θ ^ 3 := by nlinarith
  have hThetaLeCube : Θ ≤ Θ ^ 3 := by nlinarith
  have hThetaMulSqEqCube : Θ * Θ ^ 2 = Θ ^ 3 := by ring
  have hTwoLeThetaCube : (2 : ℝ) ≤ Θ ^ 3 := by nlinarith
  linarith

theorem dist_partition_le_of_disagreement {w : ZeroEstimates.Setup2} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (CoordIndex2 κ m → ℤ)}
    (hinj : Function.Injective (gridLiftInt 𝓔 N)) {radius Θ δ : ℝ} (h1 : 1 ≤ radius)
    (hR : ∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius) (hΘ : 100 ≤ Θ) (hKappaLe : (κ : ℝ) * (m + 1) ≤ 2 * Θ ^ 2)
    (hLogBoundLe : Real.log (3 * radius) ≤ 4 * Θ ^ 3) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hLogInvDelta2 : Real.log δ⁻¹ ≤ Θ ^ 2)
    (X : SampleDomain → weightedSimplex 𝓔 N) (hX : Uniform2 X) :
    ∃ u : w.A.M.F, IsBoundedBy u (Θ ^ 8) ∧ dist u (partitionValue w.A.toEquivariantModel X) ≤ δ := by
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = 2 * Θ ^ 3 := ⟨_, rfl⟩
  have hThetaCube3 : (100 : ℝ) ≤ Θ ^ 3 := by nlinarith
  have hσ1 : 1 ≤ σ := by rw [hσ]; linarith
  have hSigmaPos : 0 < σ := by linarith
  have hH : AuxiliaryTheory.PrimeCoordinates.H X ≤ σ ^ 2 := by
    have hb := ZetaTheory.Filter.EntropyEstimate.entropy_le_log_three_bound hinj h1 hR X hX
    have hLogNonneg : 0 ≤ Real.log (3 * radius) := Real.log_nonneg (by linarith)
    have e1 : (κ : ℝ) * (m + 1) * Real.log (3 * radius) ≤ 2 * Θ ^ 2 * (4 * Θ ^ 3) :=
      mul_le_mul hKappaLe hLogBoundLe hLogNonneg (by positivity)
    have e2 : σ ^ 2 = Θ * (4 * Θ ^ 5) := by rw [hσ]; ring
    have hProdEq : 2 * Θ ^ 2 * (4 * Θ ^ 3) = 8 * Θ ^ 5 := by ring
    have h5 : 0 ≤ Θ ^ 5 := by positivity
    nlinarith
  obtain ⟨y, hy, hyAux, -⟩ := exists_rat_near_partition w.additionLawsExistIff (Z := X) hX.1 hσ1 hδ hδ1 hH
  refine ⟨y, hy.range.mono ?_, hyAux⟩
  have hL : Real.log (σ / δ) = Real.log σ + Real.log δ⁻¹ := by
    rw [div_eq_mul_inv, Real.log_mul hSigmaPos.ne' (inv_pos.mpr hδ).ne']
  have hLogSigmaLe : Real.log σ ≤ σ - 1 := Real.log_le_sub_one_of_pos hSigmaPos
  have hA : 1 + Real.log (σ / δ) ≤ 3 * Θ ^ 3 := by
    rw [hL]
    have : Θ ^ 2 ≤ Θ ^ 3 := by nlinarith
    linarith
  have hThetaSixNonneg : 0 ≤ Θ ^ 6 := by positivity
  calc 20 * σ * (1 + Real.log (σ / δ)) ≤ 20 * σ * (3 * Θ ^ 3) :=
        mul_le_mul_of_nonneg_left hA (by positivity)
    _ = 120 * Θ ^ 6 := by rw [hσ]; ring
    _ ≤ Θ ^ 2 * Θ ^ 6 := mul_le_mul_of_nonneg_right (by nlinarith) hThetaSixNonneg
    _ = Θ ^ 8 := by ring

theorem exists_bounded_approx_filterFamily {w : ZeroEstimates.Setup2} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (CoordIndex2 κ m → ℤ)}
    (hinj : Function.Injective (gridLiftInt 𝓔 N)) {radius Θ δ : ℝ} (h1 : 1 ≤ radius)
    (hR : ∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius) (hΘ : 100 ≤ Θ) (hm1 : 1 ≤ m) (hmLeTheta : (m : ℝ) ≤ Θ)
    (hKappaLe : (κ : ℝ) * (m + 1) ≤ 2 * Θ ^ 2) (hLogBoundLe : Real.log (3 * radius) ≤ 4 * Θ ^ 3) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hLogInvDelta2 : Real.log δ⁻¹ ≤ Θ ^ 2) (v : IntegralProjectivePoint) (X : SampleDomain → weightedSimplex 𝓔 N) (hX : Uniform2 X) :
    ∃ u : w.A.M.F, IsBoundedBy u (Θ ^ 10) ∧ dist u ((filterFamily (w := w) m v (gridLiftInt 𝓔 N)).Y X) ≤ δ := by
  have hOneLeM : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm0 : (0 : ℝ) < m := by linarith
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = 2 * Θ ^ 3 := ⟨_, rfl⟩
  have hThetaCube3 : (100 : ℝ) ≤ Θ ^ 3 := by nlinarith
  have hσ1 : 1 ≤ σ := by rw [hσ]; linarith
  have hSigmaPos : 0 < σ := by linarith
  have hKappaLogLeSigmaSq : (κ : ℝ) * (m + 1) * Real.log (3 * radius) ≤ σ ^ 2 := by
    have hLogNonneg : 0 ≤ Real.log (3 * radius) := Real.log_nonneg (by linarith)
    have e1 : (κ : ℝ) * (m + 1) * Real.log (3 * radius) ≤ 2 * Θ ^ 2 * (4 * Θ ^ 3) :=
      mul_le_mul hKappaLe hLogBoundLe hLogNonneg (by positivity)
    have e2 : σ ^ 2 = Θ * (4 * Θ ^ 5) := by rw [hσ]; ring
    have hProdEq : 2 * Θ ^ 2 * (4 * Θ ^ 3) = 8 * Θ ^ 5 := by ring
    have h5 : 0 ≤ Θ ^ 5 := by positivity
    nlinarith
  have hDeltaDivMPos : 0 < δ / m := div_pos hδ hm0
  have hDeltaDivMLeOne : δ / m ≤ 1 := (div_le_one hm0).mpr (by linarith)
  have h := ZetaTheory.ImportedBelow.approx_bounded_of_encoding_bound (w := w) hinj h1 hR v 1 hσ1 hKappaLogLeSigmaSq hDeltaDivMPos hDeltaDivMLeOne
  obtain ⟨u, hu, hd⟩ := h X hX
  have hL : Real.log (σ / (δ / m)) = Real.log σ + Real.log m + Real.log δ⁻¹ := by
    rw [div_div_eq_mul_div, div_eq_mul_inv, Real.log_mul (mul_pos hSigmaPos hm0).ne' (inv_pos.mpr hδ).ne',
      Real.log_mul hSigmaPos.ne' hm0.ne']
  have hLogSigmaLe : Real.log σ ≤ σ - 1 := Real.log_le_sub_one_of_pos hSigmaPos
  have hlm : Real.log m ≤ m - 1 := Real.log_le_sub_one_of_pos hm0
  have hA : 1 + Real.log (σ / (δ / m)) ≤ 3 * Θ ^ 3 := by
    rw [hL]
    have : Θ + Θ ^ 2 ≤ Θ ^ 3 := by nlinarith
    linarith
  have hr : ((1 : ℝ≥0) : ℝ) * ((m : ℝ) * (20 * σ * (1 + Real.log (σ / (δ / m))))) ≤ Θ ^ 10 := by
    rw [NNReal.coe_one, one_mul]
    have hScaledLogBound : 20 * σ * (1 + Real.log (σ / (δ / m))) ≤ 20 * σ * (3 * Θ ^ 3) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have hScaledLogNonneg : 0 ≤ 20 * σ * (1 + Real.log (σ / (δ / m))) := by
      have : 0 ≤ Real.log (σ / (δ / m)) := by
        rw [hL]
        have a1 : 0 ≤ Real.log σ := Real.log_nonneg hσ1
        have a2 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hOneLeM
        have a3 : 0 ≤ Real.log δ⁻¹ := Real.log_nonneg (one_le_inv₀ hδ |>.mpr hδ1)
        linarith
      positivity
    have hMulScaledLogBound : (m : ℝ) * (20 * σ * (1 + Real.log (σ / (δ / m)))) ≤ Θ * (20 * σ * (3 * Θ ^ 3)) :=
      mul_le_mul hmLeTheta hScaledLogBound hScaledLogNonneg (by linarith)
    have hThetaSigmaProductEq : Θ * (20 * σ * (3 * Θ ^ 3)) = 120 * Θ ^ 7 := by rw [hσ]; ring
    have h7 : 0 ≤ Θ ^ 7 := by positivity
    have hScaledSeventhLeTenth : 120 * Θ ^ 7 ≤ Θ ^ 10 := by
      have hThetaTenthSplit : Θ ^ 10 = Θ ^ 3 * Θ ^ 7 := by ring
      have h120 : (120 : ℝ) ≤ Θ ^ 3 := by nlinarith
      rw [hThetaTenthSplit]; exact mul_le_mul_of_nonneg_right h120 h7
    linarith
  refine ⟨u, hu.mono hr, ?_⟩
  change dist u ((1 : ℝ≥0) • (filterFamily (w := w) m v (gridLiftInt 𝓔 N)).Y X) ≤ ((1 : ℝ≥0) : ℝ) * ((m : ℝ) * (δ / m)) at hd
  have e : (m : ℝ) * (δ / m) = δ := by field_simp
  rw [one_smul, NNReal.coe_one, one_mul, e] at hd
  exact hd

end ZetaTheory.BlockIndex3.Supply.BoundedHeightApprox
