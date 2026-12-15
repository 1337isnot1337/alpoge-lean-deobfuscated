/- Reading edition
Derives scaling laws and a shifted asymptotic limit for Gaussian hinge expectations, then
proves integrability and vanishing integral of the centered Gaussian tail.
-/

module

public import P.Auxiliary.I.IntegratedStepDimension
public import P.Auxiliary.G.GaussianHingeDecay
import P.Auxiliary.S.SignedTailIntegralFormula

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory Set
noncomputable section
namespace AuxiliaryTheory

private theorem integrable_const_mul_gaussian (d : ℝ) : Integrable (fun z => d * z) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 1).integrable le_rfl |>.const_mul d

private theorem integrable_gaussian_hinge_integrand (d ϑ : ℝ) : Integrable (fun z => max (d * z - ϑ) 0) (gaussianReal 0 1) :=
  ((integrable_const_mul_gaussian d).sub (integrable_const ϑ)).sup (integrable_const 0)

theorem gaussianHinge_scale {d : ℝ} (hd : 0 ≤ d) (ϑ : ℝ) : gaussianHinge d (d * ϑ) = d * gaussianHinge 1 ϑ := by
  simp only [gaussianHinge, ← integral_const_mul, mul_max_of_nonneg _ _ hd, one_mul, mul_sub, mul_zero]

theorem integral_gaussianHinge_scale {d : ℝ} (hd : 0 ≤ d) :
    ∫ r in Ioi (0 : ℝ), gaussianHinge d r = d ^ 2 * ∫ r in Ioi (0 : ℝ), gaussianHinge 1 r := by
  rcases hd.eq_or_lt with rfl | hd
  · rw [setIntegral_eq_zero_of_forall_eq_zero fun r hr => by simp [gaussianHinge, le_of_lt hr]]
    simp
  · have := integral_comp_mul_left_Ioi (gaussianHinge d) 0 hd
    simp only [gaussianHinge_scale hd.le, integral_const_mul, mul_zero, smul_eq_mul] at this
    rw [sq, mul_assoc, this, mul_inv_cancel_left₀ hd.ne']

theorem tendsto_gaussianHinge_shift_sub (d β : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    Tendsto (fun ξ => gaussianHinge (ξ * d) (ξ * β - φ) - gaussianHinge (ξ * d) (ξ * β)) atTop
      (𝓝 (φ * scaledGaussianTail d β)) := by
  have hm : MeasurableSet {z : ℝ | β ≤ d * z} := measurableSet_le measurable_const (by fun_prop)
  simp only [gaussianHinge, ← integral_sub (integrable_gaussian_hinge_integrand _ _) (integrable_gaussian_hinge_integrand _ _)]
  rw [scaledGaussianTail, mul_comm φ, ← smul_eq_mul, ← integral_indicator_const φ hm]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => φ) (.of_forall fun ξ => ?_)
    (.of_forall fun ξ => .of_forall fun z => ?_) (integrable_const φ) (.of_forall fun z => ?_)
  · exact ((integrable_gaussian_hinge_integrand _ _).sub (integrable_gaussian_hinge_integrand _ _)).aestronglyMeasurable
  · refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
    rw [show ξ * d * z - (ξ * β - φ) - (ξ * d * z - ξ * β) = φ by ring, abs_of_nonneg hφ]
  · refine tendsto_const_nhds.congr' ?_
    by_cases h : β ≤ d * z
    · filter_upwards [eventually_ge_atTop 0] with ξ hξ
      have := mul_le_mul_of_nonneg_left h hξ
      rw [indicator_of_mem (show z ∈ {z | β ≤ d * z} from h), max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    · filter_upwards [(tendsto_id.atTop_mul_const (sub_pos.2 (not_le.1 h))).eventually_ge_atTop φ] with ξ hξ
      rw [id] at hξ
      rw [indicator_of_notMem (show z ∉ {z | β ≤ d * z} from h), max_eq_right (by linarith),
        max_eq_right (by linarith), sub_self]

theorem gaussianTail_zero (β : ℝ) : scaledGaussianTail 0 β = if β ≤ 0 then 1 else 0 := by
  split_ifs with h <;> simp [scaledGaussianTail, h]

theorem integrable_centered_gaussianTail (d : ℝ) : Integrable fun b => scaledGaussianTail d b - if b < 0 then (1 : ℝ) else 0 :=
  integrable_centered_tail (by fun_prop) (integrable_const_mul_gaussian d)

theorem integral_centered_gaussianTail_eq_zero (d : ℝ) : ∫ b, (scaledGaussianTail d b - if b < 0 then (1 : ℝ) else 0) = 0 := by
  refine (integral_centered_tail_eq_expectation (by fun_prop) (integrable_const_mul_gaussian d)).trans ?_
  rw [integral_const_mul, integral_id_gaussianReal, mul_zero]

end AuxiliaryTheory
