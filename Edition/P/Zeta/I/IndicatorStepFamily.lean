/- Reading edition
Defines the indicator step family equal to one on the window of levels and indices,
verifies its admissibility bounds, and computes averaged excess families built from it.
-/

module
public import P.Zeta.P.PeakWindowRampProfileDefinitions

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.SieveParams.ShearedNodeEstimates

open ZetaTheory.SieveParams

def indicatorStepFamily (η : ℝ) (r : ℕ) (k₀ : ℤ) : WeightSystem := fun j k =>
  if (k₀ ≤ k ∧ k < logTwoIndex η) ∧ j < r then 1 else 0

theorem indicatorStep_withinBounds (η : ℝ) (r : ℕ) (k₀ : ℤ) : (indicatorStepFamily η r k₀).withinBounds r k₀ (logTwoIndex η) := by
  refine ⟨fun k => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hjk => ?_⟩
  · intro i j hij
    simp only [indicatorStepFamily]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le_one | exact absurd (lt_of_le_of_lt hij h1.2) (by omega)
  · simp only [indicatorStepFamily]; split_ifs <;> simp
  · simp only [indicatorStepFamily]; split_ifs with h
    · omega
    · rfl
  · simp only [indicatorStepFamily] at hjk
    split_ifs at hjk with h
    · exact h.1
    · exact absurd rfl hjk

theorem averagedExcessFamily_eq {h η β : ℝ} {r : ℕ} {Φ : Type} {k₀ : ℤ} (hk : k₀ ≤ 0) (hr : 1 ≤ r) (hη : 0 < η)
    (x : GridParameters Φ β r) (j : ℕ) (k : ℤ) : averagedExcessFamily (β := β) h η k₀ x j k ≤ indicatorStepFamily η r k₀ j k := by
  have hρ : (0 : ℝ≥0) < (shiftedLevelCount β r : ℝ≥0) := by
    have : 1 ≤ shiftedLevelCount β r := by unfold shiftedLevelCount; omega
    exact_mod_cast this
  set ω := DefectVanishesOn.extendedProfile3 r η k₀ (x.1.2 : ℕ) with hω
  have hDefectZeroOfLe : ∀ i j k, r ≤ j → DefectVanishesOn.shiftedRampWeight r i j k = 0 := by
    intro i j k hj
    simp only [DefectVanishesOn.shiftedRampWeight, Real.toNNReal_eq_zero, sub_nonpos]
    rw [le_div_iff₀ (by exact_mod_cast hr)]
    have : (r : ℝ) ≤ j := by exact_mod_cast hj
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  have hom1 : ∀ i j k, DefectVanishesOn.shiftedRampWeight r i j k ≤ 1 := by
    intro i j k
    simp only [DefectVanishesOn.shiftedRampWeight]
    rw [Real.toNNReal_le_one]
    have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    linarith
  have hOmegaLeOne : ω j k ≤ 1 := by
    simp only [hω, DefectVanishesOn.extendedProfile3]
    split_ifs
    · exact hom1 _ _ _
    · exact le_rfl
    · exact zero_le_one
    · exact zero_le_one
  have hOmegaZeroOutside : (¬ (k₀ ≤ k ∧ k < logTwoIndex η) ∨ r ≤ j) → ω j k = 0 := by
    intro hc
    simp only [hω, DefectVanishesOn.extendedProfile3]
    split_ifs with h1 h2 h3
    · rcases hc with hc | hc
      · exact absurd ⟨hk.trans h1.1, h1.2⟩ hc
      · exact hDefectZeroOfLe _ _ _ hc
    · rcases hc with hc | hc
      · exact absurd ⟨h2.1, h2.2.trans_le (Int.ceil_nonneg (div_nonneg (Real.log_nonneg one_le_two) hη.le))⟩ hc
      · omega
    · rfl
    · rfl
  simp only [averagedExcessFamily, averagedWeightProfile, indicatorStepFamily]
  split_ifs with hw
  · rw [div_le_one hρ]
    have hb : modifiedWeights h η β r k₀ ω j k ≤ 1 := by
      simp only [modifiedWeights]; split_ifs
      · exact hOmegaLeOne
      · exact le_rfl
      · exact zero_le_one
      · exact zero_le_one
    have hc : extendedScaledWeights h η β r k₀ ω j k ≤ 2 * r := by
      simp only [extendedScaledWeights]; split_ifs
      · calc (r : ℝ≥0) * ω j k ≤ r * 1 := mul_le_mul_of_nonneg_left hOmegaLeOne (by positivity)
          _ ≤ 2 * r := by rw [mul_one]; exact le_mul_of_one_le_left (by positivity) one_le_two
      · push_cast [Nat.cast_sub (by omega : j ≤ 2 * r)]
        exact tsub_le_self
      · exact bot_le
      · exact bot_le
    calc ((segmentDegree β r - (x.2 : ℕ) : ℕ) : ℝ≥0) * modifiedWeights h η β r k₀ ω j k + extendedScaledWeights h η β r k₀ ω j k
        ≤ ((segmentDegree β r - (x.2 : ℕ) : ℕ) : ℝ≥0) * 1 + 2 * r := add_le_add (mul_le_mul_of_nonneg_left hb (by positivity)) hc
      _ ≤ (shiftedLevelCount β r : ℝ≥0) := by
        rw [mul_one]
        have : segmentDegree β r - (x.2 : ℕ) + 2 * r ≤ shiftedLevelCount β r := by unfold shiftedLevelCount; omega
        exact_mod_cast this
  · have h0 : ω j k = 0 := hOmegaZeroOutside (by by_contra hc; push Not at hc; exact hw ⟨hc.1, hc.2⟩)
    have hb : modifiedWeights h η β r k₀ ω j k = 0 := by
      simp only [modifiedWeights]; split_ifs with h1 h2 h3 <;> first | exact h0 | rfl | (exfalso; exact hw ⟨h2, h3⟩)
    have hc : extendedScaledWeights h η β r k₀ ω j k = 0 := by
      simp only [extendedScaledWeights]; split_ifs with h1 h2 h3 <;> first | (rw [h0, mul_zero]) | rfl | (exfalso; exact hw ⟨h2, h3⟩)
    rw [hb, hc, mul_zero, zero_add, zero_div]

end ZetaTheory.SieveParams.ShearedNodeEstimates
