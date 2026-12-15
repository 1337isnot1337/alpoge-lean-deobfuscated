/- Reading edition
Proves that for sufficiently large parameters, both the cardinality of the realization
index type and its auxiliary size invariant are bounded above by the regime parameter Z.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs
public import P.Zeta.M.ModulusAdmissibilityAndProfiles

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.RegimeChecks

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem eventually_card_and_size_le :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
      (Fintype.card R.ComponentIndex2 : ℝ) ≤ R.Z ∧ R.entropyBudget2 ≤ R.Z := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun bound5 _ windowProfileFamily2 upperExponent c B => ⟨8, fun Support2 R hx => ?_⟩⟩
  have hx1 : (1 : ℝ) ≤ Support2.x := by linarith
  have hx0 : (0 : ℝ) < Support2.x := by linarith
  have ha := R.ha0_2
  have hXPowNonneg : 0 ≤ Support2.x ^ a := Real.rpow_nonneg hx0.le _
  have hXPowLeShift : Support2.x ^ a ≤ Support2.x ^ (a + 3) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hEightXPowLe : 8 * Support2.x ^ (a + 3) ≤ Support2.x ^ (4 * (a + 30)) := by
    have h1 : Support2.x ^ (4 * (a + 30)) = Support2.x ^ (a + 3) * Support2.x ^ (3 * a + 117) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    have h2 : Support2.x ^ (1 : ℝ) ≤ Support2.x ^ (3 * a + 117) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    rw [Real.rpow_one] at h2
    rw [h1]
    have : 0 ≤ Support2.x ^ (a + 3) := Real.rpow_nonneg hx0.le _
    nlinarith
  have hOneLeQ : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.hqZeroPrime.one_lt.le
  have hEightLeQBase : (8 : ℝ) ≤ R.q₀ := by
    have hE : (1 : ℝ) ≤ (a + 12) * cH + 10 * (a + 8) := by
      have : (0 : ℝ) ≤ (a + 12) * cH := mul_nonneg (by linarith) (Nat.cast_nonneg _)
      linarith
    calc (8 : ℝ) ≤ Support2.x := hx
      _ = Support2.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ Support2.x ^ ((a + 12) * cH + 10 * (a + 8)) := Real.rpow_le_rpow_of_exponent_le hx1 hE
      _ ≤ R.q₀ := R.hqZeroLower
  have hTwoLeLogQBase : (2 : ℝ) ≤ Real.log R.q₀ := by
    have hLogEight2 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    have := Real.log_le_log (by norm_num) hEightLeQBase
    linarith
  have hAgreeOnPos : 0 < R.agreeOn := by
    unfold RefinedSetup.agreeOn
    exact div_pos (lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) Support2.hEtaLower4) (by exact_mod_cast R.hMZeroPos)
  have hRatioLeTenth : R.agreeOn ≤ 1 / 10 := by
    unfold RefinedSetup.agreeOn
    have : Support2.η / R.M₀ ≤ Support2.η :=
      div_le_self (le_trans (Real.rpow_pos_of_pos hx0 _).le Support2.hEtaLower4) (by exact_mod_cast R.hMZeroPos)
    linarith [Support2.etaLe]
  have hpc : (R.componentInterval : ℝ) ≤ 3 * R.logBaseModulus := blockCount_le hAgreeOnPos hRatioLeTenth (by simpa [RefinedSetup.logBaseModulus] using hTwoLeLogQBase)
  have hLogQBaseEq : R.logBaseModulus = Real.log R.q₀ := rfl
  have hlq : Real.log R.q₀ ≤ R.q₀ := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < R.q₀)]
  have hcard : (Fintype.card R.ComponentIndex2 : ℝ) = Support2.N + Support2.I * R.componentInterval := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hP : (Fintype.card R.ComponentIndex2 : ℝ) ≤ 4 * Support2.x ^ a * R.q₀ := by
    rw [hcard]
    have hCastLeThreeQBase : (R.componentInterval : ℝ) ≤ 3 * R.q₀ := by linarith
    have hCountNonneg2 : (0 : ℝ) ≤ R.componentInterval := Nat.cast_nonneg _
    have h1 : (Support2.N : ℝ) + Support2.I * R.componentInterval ≤ Support2.x ^ a + Support2.x ^ a * (3 * R.q₀) :=
      add_le_add Support2.hNLeTwoTheta (mul_le_mul Support2.index_le_pow hCastLeThreeQBase hCountNonneg2 hXPowNonneg)
    nlinarith [mul_le_mul_of_nonneg_left hOneLeQ hXPowNonneg]
  have hXPowQBaseLeZ : Support2.x ^ (4 * (a + 30)) * R.q₀ ≤ R.Z := by
    have hg : 0 < Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    have hq : (R.q₀ : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := le_self_pow₀ hOneLeQ (by omega)
    have := R.hZLower
    have hxp : 0 ≤ Support2.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
    nlinarith [mul_le_mul_of_nonneg_left hq hxp]
  have hQBaseNonneg : (0 : ℝ) ≤ R.q₀ := by linarith
  have hPowNonneg6 : 0 ≤ Support2.x ^ (a + 3) := Real.rpow_nonneg hx0.le _
  have hmid : 4 * Support2.x ^ a * R.q₀ ≤ Support2.x ^ (4 * (a + 30)) * R.q₀ := by
    nlinarith [mul_le_mul_of_nonneg_right hXPowLeShift hQBaseNonneg, mul_le_mul_of_nonneg_right hEightXPowLe hQBaseNonneg,
      mul_nonneg hPowNonneg6 hQBaseNonneg]
  have hd : (Fintype.card Support2.w.D : ℝ) ≤ Support2.x := by
    have hdc : (Fintype.card Support2.w.D : ℝ) ≤ Support2.w.supportedSet := Support2.w.growthBound4.filtrationScore_le_genericInner
    have hCardDUpper := Support2.hSieve2.scale_le_S
    have hLogXLeX : Real.log Support2.x ≤ Support2.x := by linarith [Real.log_le_sub_one_of_pos hx0]
    rcases le_or_gt 1 Support2.w.supportedSet with h1 | h1
    · have : Support2.w.supportedSet ≤ Support2.w.supportedSet ^ 10 := le_self_pow₀ h1 (by norm_num)
      linarith
    · linarith
  refine ⟨by linarith, ?_⟩
  have hx3 : Support2.x ^ (a + 3) = Support2.x ^ a * Support2.x ^ 3 := by
    rw [Real.rpow_add hx0]; congr 1; exact_mod_cast Real.rpow_natCast Support2.x 3
  have hP0 : (0 : ℝ) ≤ Fintype.card R.ComponentIndex2 := Nat.cast_nonneg _
  have hCardDNonneg : (0 : ℝ) ≤ Fintype.card Support2.w.D := Nat.cast_nonneg _
  have hLogQNonneg : 0 ≤ Real.log Support2.q := le_trans (sq_nonneg _) Support2.xsq_le_log
  have h4 : 0 ≤ 4 * Support2.x ^ a * R.q₀ := by positivity
  have hH : R.entropyBudget2 ≤ 4 * Support2.x ^ a * R.q₀ * Support2.x * (2 * Support2.x ^ 2) := by
    unfold RefinedSetup.entropyBudget2
    exact mul_le_mul (mul_le_mul hP hd hCardDNonneg h4) Support2.log_two_mul_cube_le hLogQNonneg (mul_nonneg h4 hx0.le)
  have hLogEight2 : 4 * Support2.x ^ a * R.q₀ * Support2.x * (2 * Support2.x ^ 2) = 8 * Support2.x ^ (a + 3) * R.q₀ := by
    rw [hx3]; ring
  nlinarith [mul_le_mul_of_nonneg_right hEightXPowLe hQBaseNonneg]

end ZetaTheory.RegimeChecks
