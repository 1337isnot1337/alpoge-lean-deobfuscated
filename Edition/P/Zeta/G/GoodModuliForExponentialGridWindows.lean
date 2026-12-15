/- Reading edition
Uses band approximant existence and grid scale bounds to establish good modulus ranges for
prime-controlled windows and specializes to windows of ratio at most four.
-/

module
public import P.Zeta.P.PairedResidueBoxTransformations
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.B.BandApproximantsToVanishingWeights
public import P.Zeta.B.BoundedStepLogarithmicBands
public import P.Zeta.P.PrimeWindowBandApproximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.WeightedStepFiberCompatibility
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

private theorem grid_scale_and_growth_bounds {ce c : ℕ} {B x : ℝ} {sc : InfiniteDepthScaling} {h η : ℝ} (hS : ZetaTheory.ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h)
    (hh : 0 < h) (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 50) {k₀ k₁ : ℤ} (hk : k₀ ≤ k₁)
    (hCardNe2 : Real.exp (-(k₀ * η)) ≤ sc.T) (hOneLe29 : Real.exp (k₁ * η) ≤ sc.T) (hK : ((k₁ - k₀ : ℤ) : ℝ) ≤ sc.T)
    (hExpLeT2 : Real.exp ((k₁ - k₀) * η) ≤ sc.T) {c' : ℕ} (hc : 2 * c' + 2 ≤ c) :
    GridParameters c' sc (GridBandApproximation.shiftedGrid hh hη eta_le_one_div_fifty k₀ k₁) sc.T ∧
      ((GridBandApproximation.shiftedGrid hh hη eta_le_one_div_fifty k₀ k₁).β * sc.T) ^ c' ≤ sc.G := by
  have hOneLeT5 : 1 ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos4 : 0 < sc.T := by linarith
  have hKc : (((k₁ - k₀).toNat : ℕ) : ℝ) = (k₁ : ℝ) - k₀ := by
    have h1 := Int.toNat_of_nonneg (sub_nonneg.2 hk)
    exact_mod_cast h1
  have hβ : (GridBandApproximation.shiftedGrid hh hη eta_le_one_div_fifty k₀ k₁).β = h * Real.exp (k₀ * η) := rfl
  have hOneLeHT4 : 1 ≤ h := le_trans (one_le_pow₀ hOneLeT5) hS.hPowLeH
  have hOneLeHT : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hOneLeHT4 hOneLeT5
  have hp := Real.exp_pos (k₀ * η)
  have hExpMulBound : h * Real.exp (k₀ * η) * sc.T ≤ (h * sc.T) ^ 2 := by
    have e1 : Real.exp (k₀ * η) ≤ Real.exp (k₁ * η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hη.le)
    have e2 : h * Real.exp (k₀ * η) ≤ h * sc.T := mul_le_mul_of_nonneg_left (e1.trans hOneLe29) hh.le
    calc h * Real.exp (k₀ * η) * sc.T ≤ h * sc.T * sc.T := mul_le_mul_of_nonneg_right e2 hTPos4.le
      _ ≤ h * sc.T * (h * sc.T) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hTPos4.le hOneLeHT4) (by positivity)
      _ = (h * sc.T) ^ 2 := by ring
  have hHLeScaled : h ≤ h * Real.exp (k₀ * η) * sc.T := by
    have e1 : 1 ≤ Real.exp (k₀ * η) * sc.T := by
      rw [Real.exp_neg] at hCardNe2
      have := mul_le_mul_of_nonneg_left hCardNe2 hp.le
      rwa [mul_inv_cancel₀ hp.ne'] at this
    nlinarith
  have hScaledNonneg : 0 ≤ h * Real.exp (k₀ * η) * sc.T := by positivity
  have hScaledPowLe : (h * Real.exp (k₀ * η) * sc.T) ^ c' ≤ (h * sc.T) ^ c := by
    calc (h * Real.exp (k₀ * η) * sc.T) ^ c' ≤ ((h * sc.T) ^ 2) ^ c' := pow_le_pow_left₀ hScaledNonneg hExpMulBound c'
      _ = (h * sc.T) ^ (2 * c') := by rw [← pow_mul]
      _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ hOneLeHT (by omega)
  have hcc : c' ≤ c := by omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, hS.lowerBound4, ?_, hS.tauLe⟩, ?_⟩
  · show (((k₁ - k₀).toNat : ℕ) : ℝ) ≤ sc.T
    rw [hKc]
    exact_mod_cast hK
  · show Real.exp ((((k₁ - k₀).toNat : ℕ) : ℝ) * η) ≤ sc.T
    rw [hKc]
    exact hExpLeT2
  · rw [hβ]
    have e1 : sc.T ^ c' * sc.T ≤ h * Real.exp (k₀ * η) * sc.T := by
      calc sc.T ^ c' * sc.T = sc.T ^ (c' + 1) := by ring
        _ ≤ sc.T ^ c := pow_le_pow_right₀ hOneLeT5 (by omega)
        _ ≤ h := hS.hPowLeH
        _ ≤ _ := hHLeScaled
    exact le_of_mul_le_mul_right e1 hTPos4
  · rw [hβ]
    exact hScaledPowLe.trans hS.lamLower
  · rw [hβ]
    exact hScaledPowLe.trans hS.lambdaLe
  · intro P hP
    obtain ⟨hl, hr⟩ := hS.thin P hP
    refine ⟨hl, hr.trans ?_⟩
    have : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT5 hcc)
    gcongr
  · rw [hβ]
    exact hScaledPowLe.trans hS.scaleCondition

theorem exists_good_modulus (hH : BandApproximantExists) : ∃ ceMin2 : ℕ, ∀ ce : ℕ, ceMin2 ≤ ce → ∃ cS : ℕ, ∀ c : ℕ, cS ≤ c →
    ∀ (B x : ℝ) (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (m : ℕ) (k₀ k₁ : ℤ) (q₀ : ℕ) (lo U : ℝ),
    ZetaTheory.ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h → PrimePowerApproximation.isAdmissible2 sc → 0 < η → η ≤ 1 / 50 → k₀ ≤ k₁ →
    q₀.Prime → (q₀ : ℝ) ≤ sc.T → Real.exp ((k₁ - k₀) * η) ≤ q₀ * (1 - 1 / sc.T) →
    Real.exp (-(k₀ * η)) ≤ sc.T → (h * Real.exp (k₀ * η))⁻¹ ≤ sc.τ → Real.exp (k₁ * η) ≤ sc.T → ((k₁ - k₀ : ℤ) : ℝ) ≤ sc.T → m ≤ sc.n →
    ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ lo → U ≤ sc.T / 4 →
    HasUniformWeightApproximations w sc h η m k₀ k₁ lo U (m * Real.log q₀ + cS * Real.log sc.T) := by
  obtain ⟨constantValue, hC⟩ := ZetaTheory.SelectedCoordinatePairs.exists_good_prime_window_approx hH
  refine ⟨constantValue, fun ce hce => ?_⟩
  obtain ⟨cF, hF⟩ := GridBandApproximation.vanishing_weights_of_band_approximants hH ce
  refine ⟨2 * (cF + constantValue) + 2, fun c hc => ?_⟩
  intro B x w sc h η m k₀ k₁ q₀ lo U hS hCFirst hη eta_le_one_div_fifty hk hq₀ hKEta2 hProductLeU hCardNe2 hτ hOneLe29 hK hm hlo hU
  have hOneLeT5 : 1 ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos4 : 0 < sc.T := by linarith
  have hh : 0 < h := lt_of_lt_of_le (pow_pos hTPos4 c) hS.hPowLeH
  have hQ0GeOne : (1 : ℝ) ≤ q₀ := by exact_mod_cast hq₀.one_lt.le
  have hExpLeT2 : Real.exp ((k₁ - k₀) * η) ≤ sc.T := by
    have e1 : (q₀ : ℝ) * (1 - 1 / sc.T) ≤ q₀ := by
      have : 0 ≤ 1 / sc.T := by positivity
      nlinarith
    linarith
  have hKc : (((k₁ - k₀).toNat : ℕ) : ℝ) = (k₁ : ℝ) - k₀ := by
    have h1 := Int.toNat_of_nonneg (sub_nonneg.2 hk)
    exact_mod_cast h1
  obtain ⟨hScale, hScaleAux⟩ := grid_scale_and_growth_bounds hS hh hη eta_le_one_div_fifty hk hCardNe2 hOneLe29 hK hExpLeT2 (c' := cF) (by omega)
  obtain ⟨hOffsetScale, hOffsetScaleAux⟩ := grid_scale_and_growth_bounds hS hh hη eta_le_one_div_fifty hk hCardNe2 hOneLe29 hK hExpLeT2 (c' := constantValue) (by omega)
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT5
  have hOneLeHT4 : 1 ≤ h := le_trans (one_le_pow₀ hOneLeT5) hS.hPowLeH
  have hOneLeHT : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hOneLeHT4 hOneLeT5
  obtain ⟨memberS, hPBound⟩ :=
    Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.weightSum3]; norm_num)
  have hLoLeY : sc.lo ≤ sc.Y := ((sc.bounded2 memberS hPBound).1).trans (sc.bounded2 memberS hPBound).2
  have hHTPowLeLo : (h * sc.T) ^ c ≤ sc.lo := hS.lamLower
  have hOneLeY : 1 ≤ sc.Y := ((one_le_pow₀ hOneLeHT).trans hHTPowLeLo).trans hLoLeY
  have hYPos : 0 < sc.Y := by linarith
  intro P hP
  obtain ⟨hst, hLeOne, hOn, hJoin⟩ := GridBandApproximation.bounded_step_band_properties P hP hh hη eta_le_one_div_fifty
  have hBoundedStep : IsDecreasingProfile sc.n (P.toBoundedStep h η) :=
    ⟨hst.1, hst.2.1, hst.2.2.1, fun j hj => hst.2.2.2 j (hm.trans hj)⟩
  refine ⟨fun Q _ hLogQ hLogQUpper => ?_, fun q _ hqz hSizeEstimate => ?_⟩
  · have hQCastPos : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
    have hYPowLeQ : sc.Y ^ (sc.n + 2) ≤ Q := by
      rw [← Real.exp_log (pow_pos hYPos _), ← Real.exp_log hQCastPos]
      refine Real.exp_le_exp.2 ?_
      rw [Real.log_pow]
      push_cast at hlo ⊢
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (cF + constantValue) + 2) hLogTNonneg]
    have hBetaTPowLeYSq : ((GridBandApproximation.shiftedGrid hh hη eta_le_one_div_fifty k₀ k₁).β * sc.T) ^ cF ≤ sc.Y ^ 2 := by
      obtain ⟨-, -, -, hBetaTPowLeLo, -⟩ := hScale
      have e1 : ((GridBandApproximation.shiftedGrid hh hη eta_le_one_div_fifty k₀ k₁).β * sc.T) ^ cF ≤ sc.lo := hBetaTPowLeLo
      nlinarith
    refine hF w sc _ hScale hScaleAux hS.eEq hτ (P.toBoundedStep h η) Q hBoundedStep hOn hLeOne ?_ (by linarith)
    calc sc.Y ^ sc.n * ((GridBandApproximation.shiftedGrid hh hη eta_le_one_div_fifty k₀ k₁).β * sc.T) ^ cF
        ≤ sc.Y ^ sc.n * sc.Y ^ 2 := mul_le_mul_of_nonneg_left hBetaTPowLeYSq (by positivity)
      _ = sc.Y ^ (sc.n + 2) := by ring
      _ ≤ Q := hYPowLeQ
  · have hQPos : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
    refine hC w sc _ ⟨⟨?_, hτ⟩, hOffsetScale⟩ hOffsetScaleAux q₀ hq₀ hKEta2 0 (GridBandApproximation.shiftedGrid hh hη eta_le_one_div_fifty k₀ k₁).K
      (by simp) ?_ (P.toBoundedStep h η) m hm hst hLeOne hOn hJoin q ?_ (by linarith)
    · rw [hS.eEq]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT5 hce)
    · show Real.exp ((((k₁ - k₀).toNat : ℕ) : ℝ) * η) ≤ _
      rw [hKc]
      exact hProductLeU
    · have hQZeroCastPos : (0 : ℝ) < q₀ := by linarith
      rw [← Real.exp_log (by positivity  : (0 : ℝ) < (q₀ : ℝ) ^ m * sc.T ^ constantValue), ← Real.exp_log hQPos]
      refine Real.exp_le_exp.2 ?_
      rw [Real.log_mul (by positivity)   (by positivity), Real.log_pow, Real.log_pow]
      push_cast at hqz ⊢
      have : (constantValue : ℝ) ≤ 2 * (cF + constantValue) + 2 := by
        have : (0 : ℝ) ≤ cF := Nat.cast_nonneg _
        linarith
      nlinarith

theorem good_modulus_of_ratio_le_four (hH : BandApproximantExists) : ∃ ceMin2 : ℕ, ∀ ce : ℕ, ceMin2 ≤ ce → ∃ cS : ℕ, ∀ c : ℕ, cS ≤ c →
    ∀ (B x : ℝ) (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (m : ℕ) (k₀ k₁ : ℤ) (lo U : ℝ),
    ZetaTheory.ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h → PrimePowerApproximation.isAdmissible2 sc → 0 < η → η ≤ 1 / 50 → k₀ ≤ k₁ →
    Real.exp ((k₁ - k₀) * η) ≤ 4 →
    Real.exp (-(k₀ * η)) ≤ sc.T → (h * Real.exp (k₀ * η))⁻¹ ≤ sc.τ → Real.exp (k₁ * η) ≤ sc.T → ((k₁ - k₀ : ℤ) : ℝ) ≤ sc.T → m ≤ sc.n →
    ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ lo → U ≤ sc.T / 4 →
    HasUniformWeightApproximations w sc h η m k₀ k₁ lo U (m * Real.log 5 + cS * Real.log sc.T) := by
  obtain ⟨ceMin2, h1⟩ := exists_good_modulus hH
  refine ⟨ceMin2, fun ce hce => ?_⟩
  obtain ⟨cS, h2⟩ := h1 ce hce
  refine ⟨cS, fun c hc => ?_⟩
  intro B x w sc h η m k₀ k₁ lo U hS hCFirst hη eta_le_one_div_fifty hk hProductLeU hCardNe2 hτ hOneLe29 hK hm hlo hU
  have hT := sc.hundred_le_T
  have h5 : Real.exp ((k₁ - k₀) * η) ≤ ((5 : ℕ) : ℝ) * (1 - 1 / sc.T) := by
    have e1 : 1 / sc.T ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    push_cast
    nlinarith
  have := h2 c hc B x w sc h η m k₀ k₁ 5 lo U hS hCFirst hη eta_le_one_div_fifty hk (by norm_num)
    (by push_cast; linarith) h5 hCardNe2 hτ hOneLe29 hK hm hlo hU
  simpa using this

end ZetaTheory.WeightedStepFiberCompatibility
