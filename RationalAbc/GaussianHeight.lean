import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gaussian moments and the height constant

Project 11, P.M11322 and P.M36161. Integration by parts gives the fourth
moment of the standard normal. A fourth-moment bound on the smaller tail
then controls binary entropy, even after moving the threshold by δ.
Integrating the resulting kernel explains the factor π in P.M61322.
-/

open MeasureTheory ProbabilityTheory
noncomputable section
namespace RationalAbcReading.Preliminary.GaussianHeight

-- P.M11322 lines 11–30. Use the negative exponential kernel as a
-- primitive of x times the kernel. All three integrability checks matter.
private theorem integrable_weighted_power (n : ℕ) : Integrable fun x : ℝ => x ^ n * Real.exp (-(1 / 2) * x ^ 2) := by
  simpa only [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (s := n) (by norm_num)
    (neg_one_lt_zero.trans_le (Nat.cast_nonneg n))

private theorem weighted_power_recurrence (n : ℕ) : ∫ x : ℝ, x ^ (n + 2) * Real.exp (-(1 / 2) * x ^ 2) =
    (n + 1) * ∫ x : ℝ, x ^ n * Real.exp (-(1 / 2) * x ^ 2) := by
  have hu : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ (n + 1)) ((n + 1) * x ^ n) x := fun x => by
    simpa using hasDerivAt_pow (n + 1) x
  have hKernel : ∀ x : ℝ, HasDerivAt (fun x : ℝ => -Real.exp (-(1 / 2) * x ^ 2)) (x * Real.exp (-(1 / 2) * x ^ 2)) x :=
    fun x => by
      convert (((hasDerivAt_pow 2 x).const_mul (-(1 / 2))).exp).neg using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
  have parts := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => hu x) (fun x _ => hKernel x)
    ((integrable_weighted_power (n + 2)).congr (.of_forall fun x => by simp only [Pi.mul_apply]; ring))
    (((integrable_weighted_power n).const_mul (-(n + 1))).congr (.of_forall fun x => by simp only [Pi.mul_apply]; ring))
    ((integrable_weighted_power (n + 1)).neg.congr (.of_forall fun x => by simp only [Pi.mul_apply, Pi.neg_apply]; ring))
  rw [← integral_neg] at parts
  rw [← integral_const_mul]
  convert parts using 3 <;> ring

-- P.M11322 lines 32–45. Normalize the kernel to probability one.
theorem integrable_standard_normal_power (n : ℕ) : Integrable (fun z : ℝ => z ^ n) (gaussianReal 0 1) :=
  integrable_pow_of_mem_interior_integrableExpSet (X := fun z => z) (by simp) n

theorem standard_normal_moment_recurrence (n : ℕ) :
    ∫ z, z ^ (n + 2) ∂gaussianReal 0 1 = (n + 1) * ∫ z, z ^ n ∂gaussianReal 0 1 := by
  have dens : ∀ m : ℕ, ∫ z, z ^ m ∂gaussianReal 0 1 =
      (√(2 * Real.pi))⁻¹ * ∫ x : ℝ, x ^ m * Real.exp (-(1 / 2) * x ^ 2) := fun m => by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
    rw [show -x ^ 2 / 2 = -(1 / 2) * x ^ 2 by ring]
    ring
  rw [dens, dens, weighted_power_recurrence]
  ring

-- P.M11322 lines 47–62. Each recurrence step contributes one odd factor.
theorem standard_normal_even_moment (k : ℕ) :
    ∫ z, z ^ (2 * k) ∂gaussianReal 0 1 = Nat.doubleFactorial (2 * k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mul_add_one, standard_normal_moment_recurrence, ih, show 2 * k + 2 - 1 = 2 * k + 1 from rfl,
      Nat.doubleFactorial_add_one, show 2 * k - 1 = 2 * k - 1 from rfl]
    push_cast
    ring

theorem doubleFactorial_le_power (k : ℕ) : Nat.doubleFactorial (2 * k - 1) ≤ (2 * k) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 from rfl, Nat.doubleFactorial_add_one, pow_succ']
    exact Nat.mul_le_mul (by omega) (ih.trans (Nat.pow_le_pow_left (by omega) k))

-- P.M89238 line 27. For σ = 0 this event is either empty or all of ℝ.
def tailProbability (d b : ℝ) : ℝ := (ProbabilityTheory.gaussianReal 0 1).real {z | b ≤ d * z}

-- P.M36161 lines 12–30. Bound each term in binary entropy separately.
theorem binEntropy_le_twice_sqrt {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q ≤ 1) : Real.binEntropy q ≤ 2 * √q := by
  have first : q * Real.log q⁻¹ ≤ 2 * √q - 2 * q := by
    rcases h₀.eq_or_lt with rfl | h
    · simp
    have hs : 0 < √q := Real.sqrt_pos.2 h
    have hl := Real.log_le_sub_one_of_pos (inv_pos.2 hs)
    rw [← Real.sqrt_inv, Real.log_sqrt (inv_pos.2 h).le, Real.sqrt_inv] at hl
    have e : q * (√q)⁻¹ = √q := by rw [← div_eq_mul_inv, Real.div_sqrt]
    nlinarith
  have second : (1 - q) * Real.log (1 - q)⁻¹ ≤ q := by
    rcases h₁.eq_or_lt with rfl | h
    · simp
    have hs : 0 < 1 - q := sub_pos.2 h
    have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.2 hs)) hs.le
    rw [mul_sub, mul_inv_cancel₀ hs.ne'] at hl
    linarith
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  rw [Real.log_inv] at first second
  linarith

-- P.M36161 lines 32–44. Markov's inequality with the fourth power.
def fourthMoment : ℝ := ∫ z, z ^ 4 ∂gaussianReal 0 1

theorem fourth_moment_tail_bound (σ b : ℝ) {s : Set ℝ} (hs : ∀ z ∈ s, |b| ≤ |σ * z|) :
    b ^ 4 * (gaussianReal 0 1).real s ≤ σ ^ 4 * fourthMoment := by
  have int : Integrable (fun z : ℝ => z ^ 4) (gaussianReal 0 1) := by
    have := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (p := 4) (by norm_num)
    simpa [(by decide : Even 4).pow_abs] using this
  have h := mul_meas_ge_le_integral_of_nonneg (μ := gaussianReal 0 1) (f := fun z => σ ^ 4 * z ^ 4)
    (.of_forall fun z => by positivity) (int.const_mul _) (b ^ 4)
  rw [integral_const_mul] at h
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun z hz => ?_) (by positivity)) h
  have := pow_le_pow_left₀ (abs_nonneg b) (hs z hz) 4
  rwa [(by decide : Even 4).pow_abs, (by decide : Even 4).pow_abs, mul_pow] at this

-- P.M36161 lines 46–62. For b < 0 bound the complement instead.
-- Binary entropy is unchanged when the two event probabilities swap.
theorem tail_entropy_times_sq (σ b : ℝ) :
    Real.binEntropy (tailProbability σ b) * b ^ 2 ≤ 2 * √fourthMoment * σ ^ 2 := by
  have key : ∀ s : Set ℝ, (∀ z ∈ s, |b| ≤ |σ * z|) →
      Real.binEntropy ((gaussianReal 0 1).real s) * b ^ 2 ≤ 2 * √fourthMoment * σ ^ 2 := fun s hs => by
    have h := Real.sqrt_le_sqrt (fourth_moment_tail_bound σ b hs)
    have e : ∀ x : ℝ, √(x ^ 4) = x ^ 2 := fun x => by
      rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg x)]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), e, e] at h
    have h' := binEntropy_le_twice_sqrt (measureReal_nonneg (μ := gaussianReal 0 1) (s := s)) measureReal_le_one
    nlinarith [sq_nonneg b]
  rcases le_total 0 b with hb | hb
  · exact key _ fun z hz => by rw [abs_of_nonneg hb]; exact le_trans hz (le_abs_self _)
  · have hm : MeasurableSet {z : ℝ | b ≤ σ * z} := measurableSet_le measurable_const (by fun_prop)
    rw [tailProbability, ← Real.binEntropy_one_sub, ← probReal_compl_eq_one_sub hm]
    exact key _ fun z hz => by
      rw [abs_of_nonpos hb]
      exact (neg_le_neg (not_le.1 (show ¬b ≤ σ * z from hz)).le).trans (neg_le_abs _)

-- P.M36161 lines 64–81. Pay for the shift using a² ≤ 2 b² + 2 δ².
theorem shifted_tail_entropy {σ δ a b : ℝ} (hσ : 0 ≤ σ) (hδ : 0 < δ) (h : |b - a| ≤ δ) :
    Real.binEntropy (tailProbability σ b) ≤ (3 + 4 * √fourthMoment) * (1 + (a / (σ + δ)) ^ 2)⁻¹ := by
  have h₀ : 0 ≤ Real.binEntropy (tailProbability σ b) := Real.binEntropy_nonneg measureReal_nonneg measureReal_le_one
  have h₁ : Real.binEntropy (tailProbability σ b) ≤ 1 :=
    Real.binEntropy_le_log_two.trans ((Real.log_le_sub_one_of_pos two_pos).trans (by norm_num))
  have h₂ := tail_entropy_times_sq σ b
  have hs : 0 < σ + δ := by positivity
  have ha : a ^ 2 ≤ 2 * b ^ 2 + 2 * δ ^ 2 := by
    have := sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
    nlinarith [sq_nonneg (2 * b - a)]
  have hδsq : δ ^ 2 ≤ (σ + δ) ^ 2 := by gcongr; linarith
  have hσ' : √fourthMoment * σ ^ 2 ≤ √fourthMoment * (σ + δ) ^ 2 := by gcongr; linarith
  have h₃ : Real.binEntropy (tailProbability σ b) * a ^ 2 ≤ (2 + 4 * √fourthMoment) * (σ + δ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left ha h₀
    nlinarith [sq_nonneg δ]
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_add, mul_one, div_pow, ← mul_div_assoc]
  have := (div_le_iff₀ (pow_pos hs 2)).2 h₃
  linarith

-- P.M36161 lines 83–88. The integral scales linearly in s.
theorem integrable_cauchy_kernel {s : ℝ} (hs : 0 < s) : Integrable fun a : ℝ => (1 + (a / s) ^ 2)⁻¹ :=
  integrable_inv_one_add_sq.comp_div hs.ne'

theorem cauchy_kernel_integral {s : ℝ} (hs : 0 < s) : ∫ a : ℝ, (1 + (a / s) ^ 2)⁻¹ = s * Real.pi := by
  rw [Measure.integral_comp_div (fun a : ℝ => (1 + a ^ 2)⁻¹), integral_univ_inv_one_add_sq, abs_of_pos hs,
    smul_eq_mul]

-- P.M61322 lines 10–22. These two numerical steps require no model.
theorem fourthMoment_eq_three : fourthMoment = 3 := by
  have h := standard_normal_even_moment 2
  norm_num [Nat.doubleFactorial] at h
  simpa [fourthMoment] using h

theorem entropy_constant_le : (3 + 4 * √fourthMoment) * Real.pi ≤ 2000 := by
  rw [fourthMoment_eq_three]
  have s0 : 0 ≤ √(3 : ℝ) := Real.sqrt_nonneg 3
  have s2 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s : √(3 : ℝ) ≤ 2 := by nlinarith
  have h := mul_le_mul (by linarith : 3 + 4 * √(3 : ℝ) ≤ 11) Real.pi_le_four
                             Real.pi_pos.le (by norm_num)
  linarith

end RationalAbcReading.Preliminary.GaussianHeight
