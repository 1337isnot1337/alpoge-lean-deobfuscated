/- Reading edition
Proves nonnegativity, exponential tail decay, and vanishing at infinity for the Gaussian
hinge integral, and deduces integrability on positive reals for antitone nonnegative
functions dominated by it.
-/

module

public import P.Auxiliary.P.PartitionPathsAndAdmissibleFunctionals

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
namespace AuxiliaryTheory

theorem gaussianHinge_nonneg (d ϑ : ℝ) : 0 ≤ gaussianHinge d ϑ :=
  integral_nonneg fun _ => le_max_right _ _

theorem gaussianHinge_le_mul_exp_neg (d ϑ : ℝ) :
    gaussianHinge d ϑ ≤ (∫ z, Real.exp (d * z) ∂gaussianReal 0 1) * Real.exp (-ϑ) := by
  rw [gaussianHinge, ← integral_mul_const]
  refine integral_mono_of_nonneg (.of_forall fun _ => le_max_right _ _)
    ((integrable_exp_mul_gaussianReal d).mul_const _) (.of_forall fun z => ?_)
  refine max_le ?_ (by positivity)
  simp only [← Real.exp_add, ← sub_eq_add_neg]
  linarith [Real.add_one_le_exp (d * z - ϑ)]

theorem tendsto_gaussianHinge_atTop (d : ℝ) : Tendsto (gaussianHinge d) atTop (𝓝 0) := by
  refine squeeze_zero (gaussianHinge_nonneg d) (gaussianHinge_le_mul_exp_neg d) ?_
  simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (∫ z, Real.exp (d * z) ∂gaussianReal 0 1)

theorem integrableOn_of_le_gaussianHinge {g : ℝ → ℝ} (anti : Antitone g) (h₀ : ∀ r, 0 ≤ g r) {d : ℝ}
    (h : ∀ r, g r ≤ gaussianHinge d r) : IntegrableOn g (Set.Ioi 0) := by
  refine Integrable.mono' ((integrableOn_exp_neg_Ioi 0).const_mul (∫ z, Real.exp (d * z) ∂gaussianReal 0 1))
    anti.measurable.aestronglyMeasurable (.of_forall fun r => ?_)
  rw [Real.norm_of_nonneg (h₀ r)]
  exact (h r).trans (gaussianHinge_le_mul_exp_neg d r)

end AuxiliaryTheory
