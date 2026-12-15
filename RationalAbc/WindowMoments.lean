import RationalAbc.SizeConstruction
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The three moments in a level window

For a window (a,b) inside [1,p), the density 1/μ gives mass log(b/a).
The next two moments are the width and half the difference of squares.
These three numbers suffice to integrate the square of any affine
profile on the window. The formulas use only the window inclusion and
positivity, so the size bound in the original parameter record can be
checked separately.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open MeasureTheory
open scoped NNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange

-- Project 11 · P.M13756 · lines 21–22
def ValidProfile (p : ℕ) (γ : ℝ → ℝ≥0) : Prop :=
  Measurable γ ∧ BddAbove (γ '' Set.Ico 1 (p : ℝ))

def logMeasure (p : ℕ) : Measure ℝ :=
  (volume.restrict (Set.Ico 1 (p : ℝ))).withDensity fun μ => ENNReal.ofReal μ⁻¹

-- Project 11 · P.M68397 · line 22
def windowProfile (η l : ℝ) : ℝ → ℝ≥0 := (levelInterval η l).indicator 1

variable {p : ℕ} {η l : ℝ} (hη : 0 < η) (hη' : η < 1 / 4) (hl : 0 < l)
  (hw : levelInterval η l ⊆ Set.Ico 1 (p : ℝ))

-- Project 11 · P.M68397 · lines 31–38
include hη' in
theorem window_subset (hl' : 2 ≤ l) (hp : 2 * l ≤ p) :
    levelInterval η l ⊆ Set.Ico 1 (p : ℝ) := by
  have lo : 15 / 16 * l ≤ levelLo η l := by rw [levelLo]; nlinarith
  have hi : levelHi η l ≤ 9 / 8 * l := by rw [levelHi]; nlinarith
  exact fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩

-- Project 11 · P.M68397 · lines 44–51
include hη hl hw in
private theorem window_integral (f : ℝ → ℝ) :
    ∫ μ in levelInterval η l, f μ ∂logMeasure p =
      ∫ μ in levelLo η l..levelHi η l, μ⁻¹ * f μ := by
  have meas : MeasurableSet (levelInterval η l) := measurableSet_Ioo
  rw [logMeasure, setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop) (by simp) _ meas,
    Measure.restrict_restrict meas, Set.inter_eq_left.2 hw, intervalIntegral.integral_of_le (levelLo_le_levelHi hη hl),
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun meas fun μ hμ => ?_
  rw [ENNReal.toReal_ofReal (inv_nonneg.2 (zero_le_one.trans (hw hμ).1)), smul_eq_mul]

-- Project 11 · P.M68397 · lines 52–61
include hη hη' hl hw in
private theorem window_moment_succ (n : ℕ) :
    ∫ μ, μ ^ (n + 1) * (windowProfile η l μ : ℝ) ∂logMeasure p =
      (levelHi η l ^ (n + 1) - levelLo η l ^ (n + 1)) / (n + 1) := by
  have ind : (fun μ => μ ^ (n + 1) * (windowProfile η l μ : ℝ)) =
      (levelInterval η l).indicator fun μ => μ ^ (n + 1) := by
    funext μ
    by_cases hμ : μ ∈ levelInterval η l <;> simp [windowProfile, hμ]
  rw [ind, integral_indicator (s := levelInterval η l) measurableSet_Ioo, window_integral hη hl hw,
    ← integral_pow]
  refine intervalIntegral.integral_congr fun μ hμ => ?_
  rw [Set.uIcc_of_le (levelLo_le_levelHi hη hl)] at hμ
  have h0 := (lt_of_lt_of_le (levelLo_pos hη' hl) hμ.1).ne'
  rw [pow_succ', inv_mul_cancel_left₀ h0]

-- Project 11 · P.M68397 · lines 62–72
include hη hη' hl hw in
theorem window_moments :
    ∫ μ, (windowProfile η l μ : ℝ) ∂logMeasure p = logRatio η ∧
    ∫ μ, μ * (windowProfile η l μ : ℝ) ∂logMeasure p = levelHi η l - levelLo η l ∧
    ∫ μ, μ ^ 2 * (windowProfile η l μ : ℝ) ∂logMeasure p = (levelHi η l ^ 2 - levelLo η l ^ 2) / 2 := by
  refine ⟨?_, by simpa using window_moment_succ hη hη' hl hw 0,
    by simpa [one_add_one_eq_two] using window_moment_succ hη hη' hl hw 1⟩
  have ind : (fun μ => (windowProfile η l μ : ℝ)) = (levelInterval η l).indicator fun _ => 1 := by
    funext μ
    by_cases hμ : μ ∈ levelInterval η l <;> simp [windowProfile, hμ]
  have pos := levelLo_pos hη' hl
  rw [ind, integral_indicator (s := levelInterval η l) measurableSet_Ioo, window_integral hη hl hw]
  simp only [mul_one]
  rw [integral_inv_of_pos pos (pos.trans_le (levelLo_le_levelHi hη hl)), levelHi, levelLo,
    mul_div_mul_left _ _ hl.ne', logRatio]

-- Project 11 · P.M83176 · lines 14–15
theorem windowProfile_mem {μ : ℝ} (h : μ ∈ levelInterval η l) : windowProfile η l μ = 1 :=
  Set.indicator_of_mem h _

theorem windowProfile_notMem {μ : ℝ} (h : μ ∉ levelInterval η l) : windowProfile η l μ = 0 :=
  Set.indicator_of_notMem h _

-- Project 11 · P.M83176 · lines 26–34
private theorem integrable_window (p : ℕ) (η l : ℝ) (n : ℕ) :
    Integrable (fun μ => μ ^ n * (windowProfile η l μ : ℝ)) (logMeasure p) := by
  have hm : Measurable (windowProfile η l) :=
    measurable_const.indicator (show MeasurableSet (levelInterval η l) from measurableSet_Ioo)
  rw [logMeasure, integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)]
  refine Integrable.of_bound (C := (p : ℝ) ^ n) (by fun_prop) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet (Set.Ico 1 (p : ℝ)) from measurableSet_Ico)] with μ hμ
  have h0 := zero_le_one.trans hμ.1
  rw [ENNReal.toReal_ofReal (inv_nonneg.2 h0), smul_eq_mul]
  by_cases h : μ ∈ levelInterval η l
  · rw [windowProfile_mem h, NNReal.coe_one, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (inv_nonneg.2 h0) (pow_nonneg h0 _))]
    exact (mul_le_of_le_one_left (pow_nonneg h0 n) (inv_le_one_of_one_le₀ hμ.1)).trans
      (pow_le_pow_left₀ h0 hμ.2.le n)
  · simp [windowProfile_notMem h]

-- Scalar integral in P.M83176 lines 36–52. The distance law is a separate input.
include hη hη' hl hw in
theorem affine_energy (f : ℝ → ℝ) (A b : ℝ)
    (e : ∀ μ ∈ Set.Ico 1 (p : ℝ), f μ = (A + b * μ) * windowProfile η l μ) :
    ∫ μ, f μ ^ 2 ∂logMeasure p =
      A ^ 2 * logRatio η + 2 * A * b * (levelHi η l - levelLo η l) +
        b ^ 2 * ((levelHi η l ^ 2 - levelLo η l ^ 2) / 2) := by
  obtain ⟨i₀, i₁, i₂⟩ := window_moments hη hη' hl hw
  have n₀ : Integrable (fun μ => (windowProfile η l μ : ℝ)) (logMeasure p) := by
    simpa using integrable_window p η l 0
  have n₁ : Integrable (fun μ => μ * (windowProfile η l μ : ℝ)) (logMeasure p) := by
    simpa using integrable_window p η l 1
  rw [← i₀, ← i₁, ← i₂, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (n₀.const_mul _) (n₁.const_mul _)]
  refine Eq.trans (integral_congr_ae ?_)
    (integral_add ((n₀.const_mul _).add (n₁.const_mul _)) ((integrable_window p η l 2).const_mul _))
  have support : ∀ᵐ μ ∂logMeasure p, μ ∈ Set.Ico 1 (p : ℝ) := by
    rw [logMeasure, ae_withDensity_iff (by fun_prop)]
    filter_upwards [ae_restrict_mem measurableSet_Ico] with μ hμ
    exact fun _ => hμ
  filter_upwards [support] with μ hμ
  rw [e μ hμ]
  by_cases h : μ ∈ levelInterval η l
  · rw [windowProfile_mem h, NNReal.coe_one]
    ring
  · simp [windowProfile_notMem h]

end RationalAbcReading.Preliminary.Exchange
