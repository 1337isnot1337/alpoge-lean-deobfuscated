import Notes.GaussianByParts.Proof
import Lean

open MeasureTheory ProbabilityTheory AuxiliaryTheory GaussianByParts

theorem sourceGaussian : type_of% @eq_gaussian_of_stein_identity := by
  intro μ _ c int tests
  exact isGaussian int tests

-- A fair sign: mean zero, variance one, and characteristic function cos.
noncomputable def coin : Measure ℝ :=
  (1 / 2 : ENNReal) • Measure.dirac (-1) + (1 / 2 : ENNReal) • Measure.dirac 1

instance : IsProbabilityMeasure coin := by
  constructor
  simp [coin, ENNReal.inv_two_add_inv_two]

theorem coin_integrable {E : Type*} [NormedAddCommGroup E] (g : ℝ → E) : Integrable g coin :=
  ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
    ((integrable_dirac (by simp)).smul_measure (by simp))

theorem coin_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : ℝ → E) : ∫ x, g x ∂coin = (1 / 2 : ℝ) • g (-1) + (1 / 2 : ℝ) • g 1 := by
  rw [coin, integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
    ((integrable_dirac (by simp)).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num

theorem coin_charFun (s : ℝ) : charFun coin s = Real.cos s := by
  rw [charFun_apply_real, coin_integral]
  simp only [Complex.real_smul, Complex.ofReal_cos, Complex.cos]
  push_cast
  ring_nf

-- With f(x) = sin(sx) the two sides are sin s and s cos s.
theorem coin_sine (s : ℝ) : ∫ x, x * Real.sin (s * x) ∂coin = Real.sin s ∧
    ∫ x, s * Real.cos (s * x) ∂coin = s * Real.cos s := by
  constructor <;> rw [coin_integral] <;> simp <;> ring

-- The coin has error at most 2L in every test.
theorem coin_tests (f f' : ℝ → ℝ) (L : ℝ) (h : SteinTest f f' L) :
    |∫ x, x * f x ∂coin - 1 * ∫ x, f' x ∂coin| ≤ L * 2 := by
  rw [coin_integral, coin_integral]
  have up := abs_le.1 (h.ev_add_taylor 0 1)
  have down := abs_le.1 (h.ev_add_taylor 0 (-1))
  have right := abs_le.1 (h.distBound2 1 0)
  have left := abs_le.1 (h.distBound2 (-1) 0)
  norm_num at up down right left ⊢
  rw [abs_le]
  constructor <;> linarith [up.1, up.2, down.1, down.2, right.1, right.2, left.1, left.2]

-- The general bound becomes an inequality between two familiar functions.
theorem cosine_near_gaussian (s : ℝ) :
    |Real.cos s - Real.exp (-(s ^ 2 / 2))| ≤ √2 * 2 * |s| ^ 3 / 3 := by
  have h := nearGaussian (coin_integrable id) zero_le_one coin_tests s
  rw [coin_charFun] at h
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  convert h using 2
  push_cast
  simp

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let source := ``eq_gaussian_of_stein_identity
  for name in [``charFun_deriv, ``corrected_deriv, ``distance, ``defect_le, ``nearGaussian,
      ``isGaussian, ``independentSum, ``sourceGaussian, ``coin_sine, ``cosine_near_gaussian, source] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
  for (name, steps) in [
      (``corrected_deriv, [``charFun_deriv]), (``distance, [``corrected_deriv]),
      (``nearGaussian, [``distance, ``defect_le]), (``isGaussian, [``nearGaussian]),
      (``independentSum, [``nearGaussian, ``SteinTest.val_sum_le_log_card]),
      (``sourceGaussian, [``isGaussian])] do
    let deps := (← getConstInfo name).getUsedConstantsAsSet
    for step in steps do
      unless deps.contains step do throwError "Missing step {step} in {name}"
    if deps.contains source then throwError "{name} uses the original conclusion"
