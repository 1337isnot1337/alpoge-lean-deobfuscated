/- Reading edition
Establishes half-unit correction formulas, subtraction identities, and interlacing
inequalities for lifted stage sequences, then identifies a scaled difference expression on
admissible windows.
-/

module
public import P.ZeroEstimates.M.MeasurableStageSequenceBounds
public import P.ZeroEstimates.S.ShearedPairMidpointsAndDigitLifting
public import P.ZeroEstimates.P.ProjectiveFiltrationProfilesAndDiscrepancy
public import P.ZeroEstimates.P.ProfileGramAndDistanceIdentities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.WeightParameters
open Cone

variable {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}

private theorem initial_depth_add_three_le (h : ProfileHypotheses t lam e S k i₀ n om) : i₀ + 3 ≤ n := by
  have h1 := h.hNBound5
  have h2 : 0 < 1 / (2 * e) := by have := h.tPowInvPos; positivity
  have h3 : (i₀ : ℝ) + 3 ≤ n := by linarith
  exact_mod_cast h3

private theorem stage_a_prime_nonneg {e al lamShift : ℝ} {ω : ℕ → ℝ} {n i₀ : ℕ} (H : ExceptionRate.satisfiesStageHypotheses e al lamShift ω n i₀) (j : ℕ) :
    0 ≤ ExceptionRate.a' e al lamShift ω n j := by
  unfold ExceptionRate.a'
  have h1 := H.nonneg5 j
  have h2 := (ExceptionRate.cumulative_bounds_and_interlacing H j).1
  linarith

private theorem stage_c_prime_nonneg {e al lamShift : ℝ} {ω : ℕ → ℝ} {n i₀ : ℕ} (H : ExceptionRate.satisfiesStageHypotheses e al lamShift ω n i₀) (j : ℕ) :
    0 ≤ ExceptionRate.c' e al lamShift ω n j := by
  unfold ExceptionRate.c'
  have h1 := H.nonneg5 j
  have h2 := (ExceptionRate.cumulative_bounds_and_interlacing H j).1
  have h3 := (ExceptionRate.cumulative_bounds_and_interlacing H j).2.1
  linarith

private theorem to_nnreal_eq_sub_half_add_half {x : ℝ} (hx : 1 / 2 ≤ x) : x.toNNReal = (x - 1 / 2).toNNReal + 1 / 2 := by
  apply NNReal.eq
  have h0 : 0 ≤ x - 1 / 2 := by linarith
  simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, Real.coe_toNNReal _ h0,
    Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ x)]
  ring

private theorem min_mid_to_nnreal_split_half {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hx : 1 / 2 ≤ min A ((A + C) / 2)) :
    min A.toNNReal ((A.toNNReal + C.toNNReal) / 2) = (min A ((A + C) / 2) - 1 / 2).toNNReal + 1 / 2 := by
  apply NNReal.eq
  have h0 : 0 ≤ min A ((A + C) / 2) - 1 / 2 := by linarith
  simp only [NNReal.coe_min, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    Real.coe_toNNReal _ hA, Real.coe_toNNReal _ hC, Real.coe_toNNReal _ h0]
  ring

private theorem max_mid_to_nnreal_split_half {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hx : 1 / 2 ≤ max C ((A + C) / 2)) :
    max C.toNNReal ((A.toNNReal + C.toNNReal) / 2) = (max C ((A + C) / 2) - 1 / 2).toNNReal + 1 / 2 := by
  apply NNReal.eq
  have h0 : 0 ≤ max C ((A + C) / 2) - 1 / 2 := by linarith
  simp only [NNReal.coe_max, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    Real.coe_toNNReal _ hA, Real.coe_toNNReal _ hC, Real.coe_toNNReal _ h0]
  ring

private theorem rescale_positive_excess {k t lam μ a b : ℝ} (ht : 0 < t) (hLamLowerBound : lam = k * t) (hLamPos9 : 0 < lam) :
    max (k * (2 * min (t * a - t * b) μ - (t * a - t * b)) - 2 * μ) 0 =
      lam * max (2 * min (a - b) (μ / t) - (a - b) - 2 * (μ / lam)) 0 := by
  have h1 : min (t * a - t * b) μ = t * min (a - b) (μ / t) := by
    rw [mul_min_of_nonneg _ _ ht.le]
    congr 1
    · ring
    · field_simp
  have hKtNeZero : k * t ≠ 0 := by rw [← hLamLowerBound]; exact hLamPos9.ne'
  rw [h1, mul_max_of_nonneg _ _ hLamPos9.le, mul_zero]
  congr 1
  have hkNeZero : k ≠ 0 := left_ne_zero_of_mul hKtNeZero
  have htNeZero : t ≠ 0 := ht.ne'
  rw [hLamLowerBound]
  field_simp

theorem lower_mid_eq_shifted_half_add_half (h : ProfileHypotheses t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    lowerMidProfile (upperStageProfile t lam e om n) (lowerStageProfile t lam e om n) i μ = shiftedHalfA t lam e om n i μ + glue2 (n + 1) Set.univ i μ / 2 := by
  have H := profile_hypothesis_holds h hμ
  have hn := initial_depth_add_three_le h
  cases i with
  | zero =>
    have h1 := (ExceptionRate.profile_half_bounds_and_interlacing H 0 (by omega)).1
    simp only [lowerMidProfile, upperStageProfile, shiftedHalfA, intStep, ite_eq_left hμ, ite_eq_left (Nat.zero_le n), ite_eq_left (show 0 < n by omega), glue2,
      ite_eq_left (show 0 < n + 1 by omega), Set.indicator_univ, Pi.one_apply]
    have e0 : ExceptionRate.upperProfile2 e (complementWeight t μ) (lamShift lam μ) (realProfile om μ) n 0 = ExceptionRate.a' e (complementWeight t μ) (lamShift lam μ) (realProfile om μ) n 0 := rfl
    rw [e0] at h1 ⊢
    exact to_nnreal_eq_sub_half_add_half h1
  | succ m =>
    have e1 : ExceptionRate.upperProfile2 e (complementWeight t μ) (lamShift lam μ) (realProfile om μ) n (m + 1) =
        min (ExceptionRate.a' e (complementWeight t μ) (lamShift lam μ) (realProfile om μ) n (m + 1))
          ((ExceptionRate.a' e (complementWeight t μ) (lamShift lam μ) (realProfile om μ) n (m + 1) + ExceptionRate.c' e (complementWeight t μ) (lamShift lam μ) (realProfile om μ) n m) / 2) :=
      rfl
    rcases lt_trichotomy (m + 1) n with hm | hm | hm
    · have h1 := (ExceptionRate.profile_half_bounds_and_interlacing H (m + 1) hm).1
      simp only [lowerMidProfile, upperStageProfile, shiftedHalfA, lowerStageProfile, intStep, ite_eq_left hμ, ite_eq_left hm.le, ite_eq_left hm, ite_eq_left (show m < n by omega), glue2,
        ite_eq_left (show m + 1 < n + 1 by omega), Set.indicator_univ, Pi.one_apply]
      rw [e1] at h1 ⊢
      exact min_mid_to_nnreal_split_half (stage_a_prime_nonneg H _) (stage_c_prime_nonneg H _) h1
    · have h1 : ExceptionRate.upperProfile2 e (complementWeight t μ) (lamShift lam μ) (realProfile om μ) n (m + 1) = 1 / 2 := by
        rw [hm]; exact ExceptionRate.upper_profile_at_n_eq_half H
      rw [e1] at h1
      simp only [lowerMidProfile, upperStageProfile, shiftedHalfA, lowerStageProfile, intStep, ite_eq_left hμ, ite_eq_left hm.le, ite_eq_right (show ¬ m + 1 < n by omega),
        ite_eq_left (show m < n by omega), glue2, ite_eq_left (show m + 1 < n + 1 by omega), Set.indicator_univ,
        Pi.one_apply, Real.toNNReal_zero, zero_add]
      rw [min_mid_to_nnreal_split_half (stage_a_prime_nonneg H _) (stage_c_prime_nonneg H _) h1.ge, h1]
      simp
    · simp only [lowerMidProfile, upperStageProfile, shiftedHalfA, intStep, ite_eq_left hμ, ite_eq_right (show ¬ m + 1 ≤ n by omega),
        ite_eq_right (show ¬ m + 1 < n by omega), glue2, ite_eq_right (show ¬ m + 1 < n + 1 by omega), Real.toNNReal_zero,
        Pi.zero_apply]
      simp

theorem upper_mid_eq_shifted_half_add_half (h : ProfileHypotheses t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    upperMidProfile (upperStageProfile t lam e om n) (lowerStageProfile t lam e om n) i μ = shiftedHalfB t lam e om n i μ + glue2 n Set.univ i μ / 2 := by
  have H := profile_hypothesis_holds h hμ
  by_cases hi : i < n
  · have h1 := (ExceptionRate.profile_half_bounds_and_interlacing H i hi).2.1
    simp only [upperMidProfile, upperStageProfile, lowerStageProfile, shiftedHalfB, intStep, ite_eq_left hμ, ite_eq_left hi, ite_eq_left (show i + 1 ≤ n by omega), glue2,
      Set.indicator_univ, Pi.one_apply]
    have e1 : ExceptionRate.lowerProfile e (complementWeight t μ) (lamShift lam μ) (realProfile om μ) n i =
        max (ExceptionRate.c' e (complementWeight t μ) (lamShift lam μ) (realProfile om μ) n i)
          ((ExceptionRate.a' e (complementWeight t μ) (lamShift lam μ) (realProfile om μ) n (i + 1) + ExceptionRate.c' e (complementWeight t μ) (lamShift lam μ) (realProfile om μ) n i) / 2) :=
      rfl
    rw [e1] at h1 ⊢
    exact max_mid_to_nnreal_split_half (stage_a_prime_nonneg H _) (stage_c_prime_nonneg H _) h1
  · simp only [upperMidProfile, upperStageProfile, lowerStageProfile, shiftedHalfB, intStep, ite_eq_left hμ, ite_eq_right hi, ite_eq_right (show ¬ i + 1 ≤ n by omega), glue2,
      Real.toNNReal_zero, Pi.zero_apply]
    simp

private theorem to_nnreal_sub_half_sub_error {x e y : ℝ} (he : 0 ≤ e) (hx : 1 / 2 ≤ x) (hy : max (x - ExceptionRate.exceptionRateNNReal e) 0 = y) :
    (x - 1 / 2).toNNReal - e.toNNReal = y.toNNReal := by
  apply NNReal.eq
  rw [NNReal.coe_sub_def, Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ he, ← hy,
    Real.coe_toNNReal _ (le_max_right _ _)]
  unfold ExceptionRate.exceptionRateNNReal
  congr 1
  ring

theorem shifted_halves_sub_error_eq_steps (h : ProfileHypotheses t lam e S k i₀ n om) (i : ℕ) (μ : ℝ) :
    shiftedHalfA t lam e om n i μ - e.toNNReal = rStep t lam e om n i μ ∧
      shiftedHalfB t lam e om n i μ - e.toNNReal = sStep t lam e om n i μ := by
  by_cases hμ : 0 < μ
  · have H := profile_hypothesis_holds h hμ
    by_cases hi : i < n
    · have hp := ExceptionRate.profile_pos_parts_eq_excesses H i hi
      have h1 := ExceptionRate.profile_half_bounds_and_interlacing H i hi
      simp only [shiftedHalfA, shiftedHalfB, rStep, sStep, intStep, ite_eq_left hμ, ite_eq_left hi]
      exact ⟨to_nnreal_sub_half_sub_error h.tPowInvPos.le h1.1 hp.1, to_nnreal_sub_half_sub_error h.tPowInvPos.le h1.2.1 hp.2⟩
    · have hs := first_profiles_decreasing h
      rw [congrFun (hs.2.2.1.2.2.2 i (not_lt.1 hi)) μ, congrFun (hs.2.2.2.2.2.2 i (not_lt.1 hi)) μ]
      simp [shiftedHalfA, shiftedHalfB, intStep, hμ, hi]
  · simp [shiftedHalfA, shiftedHalfB, rStep, sStep, intStep, hμ]

theorem profile_monotone_bounds (h : ProfileHypotheses t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    (qStep t lam e om n i μ ≤ pS t lam e om n i μ ∧ pS t lam e om n (i + 1) μ ≤ qStep t lam e om n i μ) ∧
    (sStep t lam e om n i μ ≤ rStep t lam e om n i μ ∧ rStep t lam e om n (i + 1) μ ≤ sStep t lam e om n i μ) ∧
    (shiftedHalfB t lam e om n i μ ≤ shiftedHalfA t lam e om n i μ ∧ shiftedHalfA t lam e om n (i + 1) μ ≤ shiftedHalfB t lam e om n i μ) ∧
    (ZeroEstimates.lowerThreshold2 e om i μ ≤ ZeroEstimates.upperThreshold2 (signedRampDifference t lam) e om i μ ∧
      ZeroEstimates.upperThreshold2 (signedRampDifference t lam) e om (i + 1) μ ≤ ZeroEstimates.lowerThreshold2 e om i μ) := by
  have H := profile_hypothesis_holds h hμ
  have hu : shiftedHalfB t lam e om n i μ ≤ shiftedHalfA t lam e om n i μ ∧
      shiftedHalfA t lam e om n (i + 1) μ ≤ shiftedHalfB t lam e om n i μ := by
    have hs := second_profiles_decreasing h
    by_cases hi : i < n
    · have h1 := ExceptionRate.profile_half_bounds_and_interlacing H i hi
      have c0 := (int_step_coe_eqs h hμ i).2.2.1 hi
      refine ⟨?_, ?_⟩
      · rw [← NNReal.coe_le_coe, c0.2.2.1, c0.2.2.2.1]
        linarith [h1.2.2.1]
      · by_cases hi1 : i + 1 < n
        · have c1 := (int_step_coe_eqs h hμ (i + 1)).2.2.1 hi1
          rw [← NNReal.coe_le_coe, c1.2.2.1, c0.2.2.2.1]
          linarith [h1.2.2.2]
        · rw [congrFun (hs.1.2.2.2 (i + 1) (not_lt.1 hi1)) μ]
          exact zero_le
    · rw [congrFun (hs.1.2.2.2 i (not_lt.1 hi)) μ, congrFun (hs.2.1.2.2.2 i (not_lt.1 hi)) μ,
        congrFun (hs.1.2.2.2 (i + 1) (by omega)) μ]
      exact ⟨le_rfl, le_rfl⟩
  have hx := shifted_halves_sub_error_eq_steps h i μ
  have hx1 := shifted_halves_sub_error_eq_steps h (i + 1) μ
  refine ⟨?_, ?_, hu, ?_⟩
  · have c0 := int_step_coe_eqs h hμ i
    have c1 := int_step_coe_eqs h hμ (i + 1)
    have hq := ExceptionRate.cumulative_bounds_and_interlacing H i
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe, c0.1, c0.2.1]
      exact hq.2.1
    · rw [← NNReal.coe_le_coe, c1.1, c0.2.1]
      exact hq.2.2.2
  · rw [← hx.1, ← hx.2, ← hx1.1]
    exact ⟨tsub_le_tsub_right hu.1 _, tsub_le_tsub_right hu.2 _⟩
  · have hb := ExceptionRate.average_interlacing H i
    have c0 := aux_profiles_coe_eq t lam e om i μ
    have c1 := aux_profiles_coe_eq t lam e om (i + 1) μ
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe, c0.1, c0.2]
      exact hb.1
    · rw [← NNReal.coe_le_coe, c1.1, c0.2]
      exact hb.2

theorem constant_step_excess_eq_stage_value {p : ℕ} [Fact p.Prime] (hw : StandardWindowConventions) (h : ProfileHypotheses t lam e S k i₀ n om)
    (N : Finset (OnePoint (ZMod p))) (hN : N.card = k) (m : ℕ) (hm : m < n) {μ : ℝ} (hμ : μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow p) :
    positiveWeightExcess N (fun _ i μ => t.toNNReal * rStep t lam e om n i μ - t.toNNReal * sStep t lam e om n i μ) m μ =
      Truncation3.lamScaledTauSum t lam e om n m μ := by
  have hμ0 : 0 < μ := by
    rw [hw.1 p] at hμ
    exact lt_trans one_pos hμ.1
  have H := profile_hypothesis_holds h hμ0
  have hc := int_step_coe_eqs h hμ0 m
  have hx := (hc.2.2.1 hm).1
  have hy := (hc.2.2.1 hm).2.1
  have hb := aux_profiles_coe_eq t lam e om m μ
  have hI := profile_monotone_bounds h m hμ0
  have ht := h.t_pos
  have hLamLowerBound : 0 < lam := by
    rw [h.logBalancedWordCount_eq_sum]
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.k_pos
    positivity
  have hUnitAEqMin : complementWeight t μ = min 1 (μ / t) := by simp [complementWeight, clippedRamp, max_eq_left hμ0.le]
  have hph : lamShift lam μ = μ / lam := by simp [lamShift, positivePartSlope, max_eq_left hμ0.le]
  have hRatioEstimate := ExceptionRate.hHomSmul H m hm (div_nonneg hμ0.le ht.le) hUnitAEqMin.symm
  unfold ExceptionRate.d at hRatioEstimate
  have hD : ((t.toNNReal * rStep t lam e om n m μ - t.toNNReal * sStep t lam e om n m μ : ℝ≥0) : ℝ) =
      t * ExceptionRate.upperExcess e (complementWeight t μ) (lamShift lam μ) (realProfile om μ) n m - t * ExceptionRate.lowerExcess e (complementWeight t μ) (lamShift lam μ) (realProfile om μ) n m := by
    rw [NNReal.coe_sub (by gcongr; exact hI.2.1.1), NNReal.coe_mul, NNReal.coe_mul, Real.coe_toNNReal _ ht.le,
      hx, hy]
  have hR : ((pS t lam e om n m μ - qStep t lam e om n m μ + ZeroEstimates.upperThreshold2 (signedRampDifference t lam) e om m μ -
      ZeroEstimates.lowerThreshold2 e om m μ : ℝ≥0) : ℝ) = ExceptionRate.tau2 e (complementWeight t μ) (lamShift lam μ) (realProfile om μ) m +
        ExceptionRate.scaledThreshold e (complementWeight t μ) (lamShift lam μ) (realProfile om μ) m - ExceptionRate.sideLength3 e (realProfile om μ) m := by
    rw [NNReal.coe_sub (le_trans hI.2.2.2.1 le_add_self), NNReal.coe_add, NNReal.coe_sub hI.1.1, hc.1, hc.2.1,
      hb.1, hb.2]
    unfold ExceptionRate.p
    ring
  apply NNReal.eq
  simp only [positiveWeightExcess, Truncation3.lamScaledTauSum, Truncation3.tauProfile, Truncation3.boundedXProfile, Truncation3.sideLengthProfile]
  rw [Finset.sum_const, hN, nsmul_eq_mul, Real.coe_toNNReal', NNReal.coe_mul, Real.coe_toNNReal _ hLamLowerBound.le, hR, hD,
    rescale_positive_excess ht h.logBalancedWordCount_eq_sum hLamLowerBound, ← hph, hRatioEstimate]

end ZeroEstimates.WeightParameters
