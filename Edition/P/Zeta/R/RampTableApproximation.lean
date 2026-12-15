/- Reading edition
Shows rounding excess is at most one, locates the exponential shell index containing μ,
proves weights vanish outside the window from 6h/5 to 8h/5, and bounds the ramp table
approximation error.
-/

module
public import P.Zeta.R.RampProfileLayerConstruction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.RampTable

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams ZetaTheory.LayerDecomposition

private theorem rounding_excess_le_one (r : ℕ) (η : ℝ) (k₀ : ℤ) (i j : ℕ) (k : ℤ) : DefectVanishesOn.extendedProfile3 r η k₀ i j k ≤ 1 := by
  unfold DefectVanishesOn.extendedProfile3 DefectVanishesOn.shiftedRampWeight
  split_ifs
  · rw [Real.toNNReal_le_one]
    have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    linarith
  · exact le_rfl
  · exact zero_le_one
  · exact zero_le_one

private theorem exp_grid_bounds_of_ceil_log {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) :
    h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) < μ ∧
      μ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) := by
  obtain ⟨t, ht⟩ : ∃ t, t = Real.log (μ / h) / η := ⟨_, rfl⟩
  rw [← ht]
  have hc : (((⌈t⌉ - 1 : ℤ)) : ℝ) = (⌈t⌉ : ℝ) - 1 := by push_cast; ring
  have hlt : (⌈t⌉ : ℝ) - 1 < t := by linarith [Int.ceil_lt_add_one t]
  have hle : t ≤ (⌈t⌉ : ℝ) := Int.le_ceil t
  have hpos : 0 < μ / h := div_pos hμ hh
  have hExpTEtaEq : Real.exp (t * η) = μ / h := by
    rw [ht, div_mul_cancel₀ _ hη.ne', Real.exp_log hpos]
  rw [hc]
  constructor
  · have h1 : Real.exp (((⌈t⌉ : ℝ) - 1) * η) < Real.exp (t * η) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hlt hη)
    rw [hExpTEtaEq, lt_div_iff₀ hh] at h1
    linarith
  · have h1 : Real.exp (t * η) ≤ Real.exp (((⌈t⌉ : ℝ) - 1 + 1) * η) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hη.le)
    rw [hExpTEtaEq, div_le_iff₀ hh] at h1
    linarith

private theorem weight_zero_outside_window {h η μ : ℝ} {ω : WeightSystem} (hoff : ∀ j k, ¬ DefectVanishesOn.insideCentralWindow η k → ω j k = 0)
    (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) (hout : ¬ (6 / 5 * h < μ ∧ μ ≤ 8 / 5 * h)) (j : ℕ) :
    ω j (⌈Real.log (μ / h) / η⌉ - 1) = 0 := by
  apply hoff
  rintro ⟨h1, h2⟩
  obtain ⟨t1, t2⟩ := exp_grid_bounds_of_ceil_log hh hη hμ
  apply hout
  have a1 := mul_le_mul_of_nonneg_left h1 hh.le
  have a2 := mul_le_mul_of_nonneg_left h2 hh.le
  constructor <;> linarith

private theorem segment_value_zero_zero {h β : ℝ} {r : ℕ} (l : ℕ) {m : ℝ} (hm : 0 < m) : rampProfileValue h β r 0 0 l m = 0 := by
  unfold rampProfileValue
  have hz : max 0 (6 * min (scaledHeight2 h * 0) m - 3 * scaledHeight2 h * 0 - 2 * m) = (0 : ℝ) := by
    rw [mul_zero, min_eq_left hm.le]
    apply max_eq_left
    linarith
  rw [hz]
  simp

theorem rampTable_approx_error_le {h η β : ℝ} {r : ℕ} {k₀ : ℤ} {Φ : Type} {stepFamily : Φ × Fin (r + 1) → WeightSystem}
    (hN : ParameterSet h η β r k₀) (hle : ∀ α j k, stepFamily α j k ≤ DefectVanishesOn.extendedProfile3 r η k₀ α.2 j k)
    (hoff : ∀ α j k, ¬ DefectVanishesOn.insideCentralWindow η k → stepFamily α j k = 0) (α : Φ × Fin (r + 1)) (l : Fin (segmentDegree β r + 1))
    (j : ℕ) (μ : ℝ) :
    |((((3 : ℕ) : ℝ≥0) * Real.toNNReal (scaledHeight2 h * shiftedLevelCount β r))⁻¹ : ℝ≥0) *
        (highWeightTable (segmentDegree β r) (scaledHeight2 h) ((stepFamily α).toBoundedStep h η) (WeightSystem.toBoundedStep (fun j k => (r : ℝ≥0) * stepFamily α j k) h η) l j μ : ℝ) -
      ((liftedStepFamily (β := β) h η stepFamily (α, l)).toBoundedStep h η j μ : ℝ)| ≤ 10 * η := by
  have hh := hN.h_pos
  have hη := hN.etaPos
  have ha : 0 < scaledHeight2 h := by unfold scaledHeight2; positivity
  have hρ : (0 : ℝ) ≤ (shiftedLevelCount β r : ℝ) := Nat.cast_nonneg _
  have hScaledInvCastEq : (((((3 : ℕ) : ℝ≥0) * Real.toNNReal (scaledHeight2 h * shiftedLevelCount β r))⁻¹ : ℝ≥0) : ℝ) =
      (3 * scaledHeight2 h * shiftedLevelCount β r)⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, Real.coe_toNNReal _ (mul_nonneg ha.le hρ)]
    push_cast
    ring
  rw [hScaledInvCastEq, inv_mul_eq_div]
  by_cases hBounds2 : μ ∈ highRange (scaledHeight2 h) ∧ μ ≤ 3 * scaledHeight2 h
  · exact abs_highWeight_sub_rampProfile_le hN (fun j k => (hle α j k).trans (rounding_excess_le_one r η k₀ α.2 j k)) l j hBounds2.1 hBounds2.2
  have hDecimalEqFraction : (0.76 : ℝ) = 19 / 25 := by norm_num
  have hout : ¬ (6 / 5 * h < μ ∧ μ ≤ 8 / 5 * h) := by
    rintro ⟨h1, h2⟩
    apply hBounds2
    refine ⟨?_, ?_⟩
    · show (0.76 : ℝ) * scaledHeight2 h ≤ μ
      rw [hDecimalEqFraction, scaledHeight2]
      linarith
    · rw [scaledHeight2]
      linarith
  have hK : ((liftedStepFamily (β := β) h η stepFamily (α, l)).toBoundedStep h η j μ : ℝ) = 0 := by
    show ((rampGridProfile h η β r (stepFamily α) (fun j k => (r : ℝ≥0) * stepFamily α j k) l).toBoundedStep h η j μ : ℝ) = 0
    unfold WeightSystem.toBoundedStep
    split_ifs with hμ
    · have h0 := weight_zero_outside_window (hoff α) hh hη hμ hout j
      have hm : 0 < gridRightEndpoint h η (⌈Real.log (μ / h) / η⌉ - 1) := by unfold gridRightEndpoint; positivity
      simp only [rampGridProfile, h0, mul_zero, NNReal.coe_zero]
      rw [segment_value_zero_zero _ hm]
      simp
    · simp
  have hT : (highWeightTable (segmentDegree β r) (scaledHeight2 h) ((stepFamily α).toBoundedStep h η) (WeightSystem.toBoundedStep (fun j k => (r : ℝ≥0) * stepFamily α j k) h η) l j μ : ℝ)
      = 0 := by
    by_cases hs : μ ∈ highRange (scaledHeight2 h)
    · have hTripleLtMu : 3 * scaledHeight2 h < μ := by
        by_contra hc
        exact hBounds2 ⟨hs, not_lt.mp hc⟩
      have hμ : 0 < μ := by linarith
      have h0 : (stepFamily α).toBoundedStep h η j μ = 0 := by
        unfold WeightSystem.toBoundedStep
        rw [if_pos hμ]
        exact weight_zero_outside_window (hoff α) hh hη hμ hout j
      have hBoundedStepZero : WeightSystem.toBoundedStep (fun j k => (r : ℝ≥0) * stepFamily α j k) h η j μ = 0 := by
        unfold WeightSystem.toBoundedStep
        rw [if_pos hμ]
        simp only [weight_zero_outside_window (hoff α) hh hη hμ hout j, mul_zero]
      have hg : scaledTentWeight (scaledHeight2 h) ((stepFamily α).toBoundedStep h η) j μ = 0 := by
        unfold scaledTentWeight
        rw [h0, NNReal.coe_zero, mul_zero, min_eq_left hμ.le]
        apply max_eq_left
        linarith
      simp only [highWeightTable, Set.indicator_of_mem hs]
      rw [NNReal.coe_eq_zero, Real.toNNReal_eq_zero, hg, h0, hBoundedStepZero]
      simp
    · simp [highWeightTable, Set.indicator, hs]
  rw [hT, hK, zero_div, sub_zero, abs_zero]
  linarith

end ZetaTheory.SieveParams.RampTable
