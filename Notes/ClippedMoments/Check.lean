import Notes.ClippedMoments.Proof
import P.Auxiliary.T.TruncatedMomentConvergence
import Lean

open MeasureTheory Filter Topology BoundedContinuousFunction ClippedMoments
open AuxiliaryTheory

example : @clip = @MomentConvergence.cut2 := rfl

-- The source also assumes that f is square integrable for the limit. It is not needed.
theorem sourceLimit : type_of% @MomentConvergence.tendsto_integral_of_second_moment := by
  intro E _ _ _ f ν μ _ _ weak hf sq _ B bound
  exact means_converge weak hf sq bound

-- Equality in the pointwise estimate at a = 2R, and at a point mass there.
theorem pointwiseSharp {R : ℝ} (hR : 0 < R) : |2 * R - clip R (2 * R)| = (2 * R) ^ 2 / (4 * R) := by
  rw [clip, min_eq_left (by linarith), max_eq_right (by linarith), abs_of_pos (by linarith)]
  field_simp
  ring

theorem meanSharp {R : ℝ} (hR : 0 < R) :
    |∫ z, z ∂Measure.dirac (2 * R) - ∫ z, clipped continuous_id hR.le z ∂Measure.dirac (2 * R)| =
      (∫ z, z ^ 2 ∂Measure.dirac (2 * R)) / (4 * R) := by
  rw [integral_dirac, integral_dirac, integral_dirac]
  exact pointwiseSharp hR

-- Mass 1/(n+1) escapes to n+1. Bounded averages converge to the value at zero,
-- but every mean is 1. The second moment is n+1.
noncomputable def escape (n : ℕ) : Measure ℝ :=
  ENNReal.ofReal (1 - 1 / ((n : ℝ) + 1)) • Measure.dirac 0 +
    ENNReal.ofReal (1 / ((n : ℝ) + 1)) • Measure.dirac ((n : ℝ) + 1)

theorem escape_integral (n : ℕ) (g : ℝ → ℝ) :
    ∫ x, g x ∂escape n = (1 - 1 / ((n : ℝ) + 1)) * g 0 + 1 / ((n : ℝ) + 1) * g (n + 1) := by
  have small : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [n.cast_nonneg (α := ℝ)]
  rw [escape, integral_add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by positivity)]
  rfl

theorem escaping (n : ℕ) : IsProbabilityMeasure (escape n) ∧ ∫ x, x ∂escape n = 1 ∧
    ∫ x, |x| ∂escape n = 1 ∧ ∫ x, x ^ 2 ∂escape n = n + 1 := by
  have pos : (0 : ℝ) < n + 1 := by positivity
  have small : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one pos]
    linarith [n.cast_nonneg (α := ℝ)]
  refine ⟨⟨?_⟩, ?_, ?_, ?_⟩
  · simp only [escape, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) (by positivity)]
    simp
  · rw [escape_integral n fun x => x]
    field_simp
    simp
  · rw [escape_integral n fun x => |x|, abs_of_pos pos]
    field_simp
    simp
  · rw [escape_integral n fun x => x ^ 2]
    field_simp
    simp

theorem escape_weak (g : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, g x ∂escape n) atTop (𝓝 (∫ x, g x ∂Measure.dirac 0)) := by
  rw [integral_dirac]
  simp only [escape_integral]
  have mass := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have tail : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) * g (n + 1)) atTop (𝓝 0) :=
    squeeze_zero_norm (a := fun n : ℕ => 1 / ((n : ℝ) + 1) * ‖g‖) (fun n => by
      rw [norm_mul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (by positivity))
      (by simpa using mass.mul_const ‖g‖)
  simpa using ((mass.const_sub 1).mul_const (g 0)).add tail

theorem meansFail : ¬ Tendsto (fun n => ∫ x, x ∂escape n) atTop (𝓝 (∫ x, x ∂Measure.dirac (0 : ℝ))) := by
  simp only [(escaping _).2.1, integral_dirac, tendsto_const_nhds_iff]
  norm_num

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let source := ``MomentConvergence.tendsto_integral_of_second_moment
  for name in [``clip_error, ``mean_error, ``limit_moment, ``three_terms, ``means_converge,
      ``sourceLimit, ``meanSharp, ``escaping, ``escape_weak, ``meansFail, source] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
  for (name, steps) in [
      (``mean_error, [``clip_error]), (``three_terms, [``mean_error]),
      (``means_converge, [``limit_moment, ``three_terms]), (``sourceLimit, [``means_converge])] do
    let deps := (← getConstInfo name).getUsedConstantsAsSet
    for step in steps do
      unless deps.contains step do throwError "Missing step {step} in {name}"
    if deps.contains source then throwError "{name} uses the original conclusion"
