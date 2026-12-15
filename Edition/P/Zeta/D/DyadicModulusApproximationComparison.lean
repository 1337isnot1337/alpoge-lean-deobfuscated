/- Reading edition
Absorbs a scaling tail into a negative power of Θ and combines band approximants with the
main approximation hypothesis to bound stacked dyadic-modulus families against the base
family.
-/

module
public import P.Zeta.B.BaseWeightsAndAdmissibleData
public import P.Zeta.B.BaseGridBandAndWeightIdentities
public import P.Zeta.T.TransferCertificateApproximationAssembly
public import P.Zeta.D.DyadicTreeControlledApproximation
public import P.Zeta.D.DyadicTreeFamilyComparisonBound
public import P.Zeta.E.ExponentialAndPowerScaleBounds
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.B.BaseParameterMonotonicity
public import P.Zeta.M.ModulusSelectionForBandProfile

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.Filter ZetaTheory.BlockIndex3

theorem tail_add_theta_error_le (A : ℝ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (sc : InfiniteDepthScaling) (Θ M : ℝ), 100 ≤ Θ → Θ ^ c ≤ sc.T →
    1 ≤ M → PrimePowerApproximation.lowDigitSum sc 6 + 2 * (Θ ^ (-(A + 1)) * Real.sqrt M) ≤ Θ ^ (-A) * Real.sqrt M := by
  refine ⟨⌈729 * (|A| + 1)⌉₊, fun c hc sc Θ M hΘ hT hM => ?_⟩
  have hThetaPos : 0 < Θ := by linarith
  have hOneLeTheta : 1 ≤ Θ := by linarith
  have hsq : 1 ≤ Real.sqrt M := Real.one_le_sqrt.mpr hM
  have hScaledAAddOneLeC : 729 * (A + 1) ≤ (c : ℝ) :=
    le_trans (by linarith [le_abs_self A] : 729 * (A + 1) ≤ 729 * (|A| + 1)) (le_trans (Nat.le_ceil _) (by exact_mod_cast hc))
  have hu : 0 < Θ ^ (-A) := Real.rpow_pos_of_pos hThetaPos _
  have hsplit : Θ ^ (-(A + 1)) = Θ ^ (-A) / Θ := by
    rw [neg_add, Real.rpow_add hThetaPos, Real.rpow_neg_one, div_eq_mul_inv]
  have hLowDigitSumBound : PrimePowerApproximation.lowDigitSum sc 6 ≤ Θ ^ (-(A + 1)) := by
    unfold PrimePowerApproximation.lowDigitSum
    have hThetaPowPos : 0 < Θ ^ c := pow_pos hThetaPos c
    have hThirdPowSixEq : ((1 / 3 : ℝ) ^ 6) = 1 / 729 := by norm_num
    calc sc.T ^ (-((1 / 3 : ℝ) ^ 6)) ≤ (Θ ^ c) ^ (-((1 / 3 : ℝ) ^ 6)) :=
          Real.rpow_le_rpow_of_nonpos hThetaPowPos hT (by norm_num)
      _ = Θ ^ ((c : ℝ) * (-((1 / 3 : ℝ) ^ 6))) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hThetaPos.le]
      _ ≤ Θ ^ (-(A + 1)) := Real.rpow_le_rpow_of_exponent_le hOneLeTheta (by rw [hThirdPowSixEq]; linarith)
  rw [hsplit] at hLowDigitSumBound ⊢
  have hDivThetaLeDivHundred : Θ ^ (-A) / Θ ≤ Θ ^ (-A) / 100 := div_le_div_of_nonneg_left hu.le (by norm_num) hΘ
  have h1 : Θ ^ (-A) / Θ * Real.sqrt M ≤ Θ ^ (-A) / 100 * Real.sqrt M :=
    mul_le_mul_of_nonneg_right hDivThetaLeDivHundred (by linarith)
  have h2 : Θ ^ (-A) / 100 ≤ Θ ^ (-A) / 100 * Real.sqrt M := le_mul_of_one_le_right (by positivity) hsq
  have h3 : 0 ≤ Θ ^ (-A) * Real.sqrt M := mul_nonneg hu.le (by linarith)
  have h4 : Θ ^ (-A) / 100 * Real.sqrt M = Θ ^ (-A) * Real.sqrt M / 100 := by ring
  linarith

theorem model_integral_pos (hH : ZeroEstimates.BandApproximantExists) (hT : MainApproximation) : ∃ ceThreshold : ℕ, ∀ ce : ℕ, ceThreshold ≤ ce → ∀ degree11 cs : ℕ, ∀ A : ℝ, ∃ C c : ℕ, ∀ (B x : ℝ) (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling)
    (h η ε Θ : ℝ) (m κ kl logTwoSteps N R : ℕ) [NeZero N], ∀ hS : WideScaleApproximationBounds ce C c B x sc h η ε Θ m κ kl logTwoSteps N R,
    ∀ 𝓔 : Finset (CoordIndex2 κ m → ℤ), isBoundedInjectiveSet degree11 𝓔 N →
      ∀ e : ℕ, (N : ℝ) * (degree11 : ℝ) ^ m * ((κ : ℝ) * m) ^ degree11 * (h * sc.T) ^ c ≤ 2 ^ e → 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
        e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      ∀ J : ∀ α : CoordIndex2 κ m, w.VanishingWeights sc (2 ^ e) ((bandBlockWeight η m α.2).toBoundedStep h η),
        Le (addLiftMod 𝓔 N (2 ^ e)) (StructuralData.smul (m : ℝ≥0) (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData)) (truncatedSimplexFamily (w := w) 𝓔 N (twoFifths h) R)
          (Θ ^ (-A) * Real.sqrt (Fintype.card (CoordIndex2 κ m))) := by
  obtain ⟨ceOne, hLOne⟩ := FullBandAssembly.le_dyadic_tree_family hH
  obtain ⟨ceTwo, hL2⟩ := FullBandAssembly.controlledApprox_dyadic_tree_family hH hT
  refine ⟨max ceOne ceTwo, fun ce hce degree11 cs A => ?_⟩
  obtain ⟨C₁, hC₁⟩ := hLOne ce (le_trans (le_max_left _ _) hce) degree11
  obtain ⟨C₂, hC₂⟩ := hL2 ce (le_trans (le_max_right _ _) hce) (A + 1)
  obtain ⟨c₁, hc₁⟩ := hC₁ (max C₁ C₂) (le_max_left _ _)
  obtain ⟨c₂, hc₂⟩ := hC₂ (max C₁ C₂) (le_max_right _ _)
  obtain ⟨c₃, hc₃⟩ := ModulusSelection4.exists_modulus_for_band_profile hH ce (max C₁ C₂)
  obtain ⟨c₄, hc₄⟩ := tail_add_theta_error_le A
  refine ⟨max C₁ C₂, max (max c₁ c₂) (max (max c₃ c₄) 4), ?_⟩
  intro B x w sc h η ε Θ m κ kl logTwoSteps N R _ hS 𝓔 hE e hHeightBoundPow hlo hInd J
  have hx : 0 ≤ x := (Nat.ceil_pos.mp
    (lt_of_lt_of_le (lt_of_lt_of_le (by norm_num : 0 < 2) hS.hTwoLeN2) hS.scale9.scaled_linear_term_le_fourth_pow)).le
  have hCOneLeMax : c₁ ≤ max (max c₁ c₂) (max (max c₃ c₄) 4) := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCTwoLeMax : c₂ ≤ max (max c₁ c₂) (max (max c₃ c₄) 4) := le_trans (le_max_right _ _) (le_max_left _ _)
  have hCThreeLeMax : c₃ ≤ max (max c₁ c₂) (max (max c₃ c₄) 4) :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hCFourLeMax : c₄ ≤ max (max c₁ c₂) (max (max c₃ c₄) 4) :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hFourLeMax : 4 ≤ max (max c₁ c₂) (max (max c₃ c₄) 4) := le_trans (le_max_right _ _) (le_max_right _ _)
  have hη := hS.hη
  have hLogThetaNonneg : 0 ≤ Real.log Θ := Real.log_nonneg (by linarith [hS.theta_ge_hundred])
  have hi₀ : ((⌈((max C₁ C₂ : ℕ) : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η ≤ ((max C₁ C₂ : ℕ) : ℝ) * Real.log Θ + 1 := by
    have h1 := Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (Nat.cast_nonneg (max C₁ C₂)) hLogThetaNonneg) hη.le)
    have h2 := mul_lt_mul_of_pos_right h1 hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne'] at h2
    linarith [hS.eta_le_one_div_fifty]
  obtain ⟨hInitialBound, q, hq, hq₁, hq₂, ⟨J₀⟩⟩ := hc₃ _ hCThreeLeMax B x w sc h η ε Θ m κ kl logTwoSteps N R hS _ hi₀ e hInd
  have hOneLeT : 1 ≤ sc.T := le_trans (one_le_pow₀ (by linarith [hS.theta_ge_hundred])) hS.hThetaPowBound
  have hOneLeH : 1 ≤ h := le_trans (one_le_pow₀ hOneLeT) hS.scale9.hPowLeH
  have hProductLeTwoPow : (N : ℝ) * (degree11 : ℝ) ^ m * ((κ : ℝ) * m) ^ degree11 * sc.T ^ 4 ≤ 2 ^ e := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hHeightBoundPow
    calc sc.T ^ 4 ≤ sc.T ^ (max (max c₁ c₂) (max (max c₃ c₄) 4)) := pow_le_pow_right₀ hOneLeT hFourLeMax
      _ ≤ (h * sc.T) ^ (max (max c₁ c₂) (max (max c₃ c₄) 4)) :=
          pow_le_pow_left₀ (by linarith) (by nlinarith) _
  have hFirstEstimate := hc₁ B x w sc h η ε Θ m κ kl logTwoSteps N R (hS.mono hx le_rfl hCOneLeMax) e q hlo hInd hq₁ hq₂
    (fun _ => Full2.bandIndicatorProfile2 (baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty _ logTwoSteps)
      fun i => if i ∈ FullBandAssembly.activeBandIndices η ⌈((max C₁ C₂ : ℕ) : ℝ) * Real.log Θ / η⌉₊ logTwoSteps then m else 0)
    (fun _ => hInitialBound) (fun _ => J₀) 𝓔 hE hProductLeTwoPow
  have L2 := hc₂ B x w sc h η ε Θ m κ kl logTwoSteps N R (hS.mono hx le_rfl hCTwoLeMax) _ le_rfl hi₀ e q hlo hInd hq₁ hq₂
    (fun _ => J₀) J
  have hκ : 0 < κ := by
    rw [hS.hKeyEq]
    exact Nat.ceil_pos.mpr (by have := hS.ε_pos; positivity)
  have hcard : (1 : ℝ) ≤ Fintype.card (CoordIndex2 κ m) := by
    have : 0 < Fintype.card (CoordIndex2 κ m) := Fintype.card_pos_iff.mpr ⟨(⟨0, hκ⟩, 0)⟩
    exact_mod_cast this
  exact le_mono_error2 (le_of_close_left (le_smoothing hFirstEstimate (5 * m)) L2) (hc₄ _ hCFourLeMax sc Θ _ hS.theta_ge_hundred hS.hThetaPowBound hcard)

end ZetaTheory.Base
