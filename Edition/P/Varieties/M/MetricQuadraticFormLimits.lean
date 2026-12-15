/- Reading edition
Shows Hermitian quadratic forms are nonnegative for positive semidefinite matrices, linear
in metric perturbations, and that integrals of continuous families converge as the
parameter tends to zero.
-/

import P.Varieties.P.ProjectiveGeometryInputPackage

set_option autoImplicit false

noncomputable section

open Filter Topology MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace ProjectiveVarieties2.OperatorModel.measureBound2
variable {n : ℕ}

theorem quadForm_nonneg_of_posSemidef {g : SquareMatrix n} (h : g.PosSemidef) (w : E n) : 0 ≤ hermQuadForm g w := by
  have h1 := h.dotProduct_mulVec_nonneg (star w)
  rw [star_star] at h1
  exact (Complex.nonneg_iff.1 h1).1

theorem quadForm_add_smul2 (g g' : SquareMatrix n) (ε : ℝ) (w : E n) : hermQuadForm (g + (ε : ℂ) • g') w = hermQuadForm g w + ε * hermQuadForm g' w := by
  unfold hermQuadForm
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, Complex.add_re, smul_eq_mul,
    Complex.re_ofReal_mul]

theorem tendsto_integral_nhdsWithin_zero {Z : KahlerManifold n} (μ : Measure Z.M) [IsFiniteMeasure μ] {u : ℝ × Z.M → ℝ} (h : Continuous u) :
    Tendsto (fun ε : ℝ => ∫ x, u (ε, x) ∂μ) (𝓝[>] 0) (𝓝 (∫ x, u (0, x) ∂μ)) := by
  have h1 := continuous_parametric_integral_of_continuous (μ := μ) (f := fun (ε : ℝ) (x : Z.M) => u (ε, x)) h isCompact_univ
  simp only [Measure.restrict_univ] at h1
  exact (h1.tendsto 0).mono_left nhdsWithin_le_nhds

end ProjectiveVarieties2.OperatorModel.measureBound2
