/- Reading edition
Shows that the scaled filter family of an injective grid encoding with bounded entries
has a uniform bounded approximation under the stated parameter bounds. The name
filterFamily_witt_filtered states a Witt filtration. The conclusion is
HasUniformBoundedApproximation. The name hExpEqPow2 holds a logarithm expansion in one
place and an inequality in another.
-/

module
public import P.Zeta.D.DigitLiftConstantExistence
public import P.Zeta.F.FoldAndEncodingBoundedApproximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.Supply.MonotoneStep

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

theorem filterFamily_witt_filtered {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {κ m N C : ℕ} [NeZero N] {𝓔 : Finset (CoordIndex2 κ m → ℤ)}
    {ϖ : ℝ≥0} {R : ℕ} {Θ : ℝ} (hΘ : 100 ≤ Θ) (hκ : (κ : ℝ) ≤ Θ) (hm : (m : ℝ) ≤ Θ) (hm1 : 1 ≤ m)
    (hC : 8 ≤ C) (hCLeTheta : (C : ℝ) ≤ Θ) (hϖ : 0 < (ϖ : ℝ)) (hR : (ϖ : ℝ) * Θ ^ C ≤ R)
    (hinj : Function.Injective (gridLiftInt 𝓔 N))
    (hCoeffAbsBound : ∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) (hLogNLeTheta : Real.log N ≤ Θ)
    (hLogTLeTheta : Real.log sc.T ≤ Θ) (v : IntegralProjectivePoint) :
    TransferCertificate.HasUniformBoundedApproximation (StructuralData.smul (nodeWeight v) (filterFamily (w := w) m v (gridLiftInt 𝓔 N))) ((R : ℝ) / ϖ) (sc.T)⁻¹ := by
  have hOneLeM : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hThetaPos : (0 : ℝ) < Θ := by linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hLogThetaLeSubOne : Real.log Θ ≤ Θ - 1 := Real.log_le_sub_one_of_pos hThetaPos
  have hLogThetaNonneg : 0 ≤ Real.log Θ := Real.log_nonneg (by linarith)
  obtain ⟨A, hADef⟩ : ∃ A : ℝ, A = (N : ℝ) * Θ ^ m * Θ ^ (2 * C) := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by
    have h1 : (1 : ℝ) ≤ Θ ^ m := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ Θ ^ (2 * C) := one_le_pow₀ (by linarith)
    rw [hADef]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1 h1) h2
  have hR' : ∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ A + 1 := by
    intro x α
    refine (hCoeffAbsBound x α).trans ?_
    have hCPowLeThetaPow : (C : ℝ) ^ m ≤ Θ ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) hCLeTheta m
    have hKappaMLeThetaSq : (κ : ℝ) * m ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul hκ hm (Nat.cast_nonneg _) (by linarith)
    have hKappaMPowLeThetaPow : ((κ : ℝ) * m) ^ C ≤ Θ ^ (2 * C) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hKappaMLeThetaSq C
    have : (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C ≤ A := by
      rw [hADef]; gcongr
    linarith
  have h1 : (1 : ℝ) ≤ A + 1 := by linarith
  have hLogTripleBound : Real.log (3 * (A + 1)) ≤ 4 * Θ ^ 2 := by
    have e1 : 3 * (A + 1) ≤ 6 * A := by linarith
    have e2 : Real.log (3 * (A + 1)) ≤ Real.log (6 * A) := Real.log_le_log (by positivity) e1
    have hExpEqPow2 : Real.log (6 * A) = Real.log 6 + Real.log N + m * Real.log Θ + (2 * C : ℕ) * Real.log Θ := by
      rw [hADef, show (6 : ℝ) * (N * Θ ^ m * Θ ^ (2 * C)) = 6 * N * Θ ^ m * Θ ^ (2 * C) by ring,
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
    have hLogSixLe : Real.log 6 ≤ 6 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have hMLogThetaLe : (m : ℝ) * Real.log Θ ≤ Θ * Θ := mul_le_mul hm (by linarith) hLogThetaNonneg (by linarith)
    have hTwoCLogThetaLe : ((2 * C : ℕ) : ℝ) * Real.log Θ ≤ (2 * Θ) * Θ := by
      push_cast; exact mul_le_mul (by linarith) (by linarith) hLogThetaNonneg (by linarith)
    have hThetaAddFiveLeSq : Θ + 5 ≤ Θ ^ 2 := by nlinarith only [hΘ]
    linarith
  obtain ⟨σ, hSigmaDef⟩ : ∃ σ : ℝ, σ = 3 * Θ ^ 2 := ⟨_, rfl⟩
  have hσ : 1 ≤ σ := by rw [hSigmaDef]; nlinarith only [hΘ]
  have hLogProductLeSigmaSq : (κ : ℝ) * (m + 1) * Real.log (3 * (A + 1)) ≤ σ ^ 2 := by
    have hLogTripleNonneg : 0 ≤ Real.log (3 * (A + 1)) := Real.log_nonneg (by linarith)
    have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (2 * Θ) := mul_le_mul hκ (by linarith) (by positivity) (by positivity)
    have e2 : (κ : ℝ) * (m + 1) * Real.log (3 * (A + 1)) ≤ Θ * (2 * Θ) * (4 * Θ ^ 2) :=
      mul_le_mul e1 hLogTripleBound hLogTripleNonneg (by positivity)
    have hExpEqPow2 : Θ * (2 * Θ) * (4 * Θ ^ 2) ≤ σ ^ 2 := by rw [hSigmaDef]; nlinarith only [pow_pos hThetaPos 4]
    linarith
  have he0 : 0 < (sc.T)⁻¹ := inv_pos.mpr hTPos
  have he1 : (sc.T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  obtain ⟨δ, hDeltaDef⟩ : ∃ δ : ℝ, δ = (sc.T)⁻¹ / (4 * m) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hDeltaDef]; positivity
  have hδ₁ : δ ≤ 1 := by
    rw [hDeltaDef, div_le_one (by positivity)]; linarith
  have h := ZetaTheory.ImportedBelow.approx_bounded_of_encoding_bound (w := w) hinj h1 hR' v (nodeWeight v) hσ hLogProductLeSigmaSq hδ hδ₁
  have hFactorLeFour : ((nodeWeight v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [nodeWeight]
  have hFactorNonneg : (0 : ℝ) ≤ ((nodeWeight v : ℝ≥0) : ℝ) := (nodeWeight v).2
  have hL : Real.log (σ / δ) = Real.log σ + Real.log (4 * m) + Real.log sc.T := by
    have : σ / δ = σ * (4 * m) / (sc.T)⁻¹ := by rw [hDeltaDef]; field_simp
    rw [this, Real.log_div (by positivity) he0.ne', Real.log_mul (by positivity) (by positivity), Real.log_inv]
    ring
  have hLogSigmaLe : Real.log σ ≤ 2 + 2 * Θ := by
    rw [hSigmaDef, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    push_cast; linarith
  have hLogFourMLe : Real.log (4 * m) ≤ 4 * m - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hLogSigmaNonneg : 0 ≤ Real.log σ := Real.log_nonneg hσ
  have hLogFourMNonneg : 0 ≤ Real.log (4 * (m : ℝ)) := Real.log_nonneg (by linarith)
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
  have hA' : 1 + Real.log (σ / δ) ≤ 8 * Θ := by rw [hL]; linarith
  have hrange : ((nodeWeight v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ (R : ℝ) / ϖ := by
    have hSigmaLogRatioBound : 20 * σ * (1 + Real.log (σ / δ)) ≤ 20 * σ * (8 * Θ) :=
      mul_le_mul_of_nonneg_left hA' (by positivity)
    have hMSigmaLogRatioBound : (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))) ≤ Θ * (20 * σ * (8 * Θ)) :=
      mul_le_mul hm hSigmaLogRatioBound (by rw [hL]; positivity) (by positivity)
    have hScaledLogRatioBound : ((nodeWeight v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ 4 * (Θ * (20 * σ * (8 * Θ))) :=
      mul_le_mul hFactorLeFour hMSigmaLogRatioBound (by rw [hL]; positivity) (by norm_num)
    have hProductEq : 4 * (Θ * (20 * σ * (8 * Θ))) = 1920 * Θ ^ 4 := by rw [hSigmaDef]; ring
    have hScaledFourthLeEighth : 1920 * Θ ^ 4 ≤ Θ ^ 8 := by
      have : (1920 : ℝ) ≤ Θ ^ 4 := (by norm_num : (1920 : ℝ) ≤ 100 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hΘ 4)
      have h4 : (0 : ℝ) ≤ Θ ^ 4 := by positivity
      calc 1920 * Θ ^ 4 ≤ Θ ^ 4 * Θ ^ 4 := mul_le_mul_of_nonneg_right this h4
        _ = Θ ^ 8 := by ring
    have hThetaPowLeRDivVarpi : Θ ^ 8 ≤ (R : ℝ) / ϖ := by
      rw [le_div_iff₀ hϖ]
      have hThetaEighthLePowC : Θ ^ 8 ≤ Θ ^ C := pow_le_pow_right₀ (by linarith) hC
      have := mul_le_mul_of_nonneg_right hThetaEighthLePowC hϖ.le
      linarith
    linarith
  have hScaledMDeltaLeInvT : ((nodeWeight v : ℝ≥0) : ℝ) * (m * δ) ≤ (sc.T)⁻¹ := by
    have : (m : ℝ) * δ = (sc.T)⁻¹ / 4 := by rw [hDeltaDef]; field_simp
    rw [this]
    calc ((nodeWeight v : ℝ≥0) : ℝ) * ((sc.T)⁻¹ / 4) ≤ 4 * ((sc.T)⁻¹ / 4) := mul_le_mul_of_nonneg_right hFactorLeFour (by positivity)
      _ = (sc.T)⁻¹ := by ring
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, IsBoundedBy.mono hu hrange, hd.trans hScaledMDeltaLeInvT⟩

end ZetaTheory.BlockIndex3.Supply.MonotoneStep
