/- Reading edition
Proves the theta coordinates of a frame with nonzero determinant are algebraically
independent over ℚ, using a nonvanishing dependent Jacobian determinant.
-/

module
public import P.AbelianHeights.T.ThetaGeneratorsAndWeights
import P.Arithmetic.J.JacobianCriterionForHolomorphicFunctions

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Specialization12 ArithmeticCore.VarietyChartAndMorphismExistence Fintype
open scoped Nat

variable {g M : ℕ}
theorem algebraicIndependent_frame_theta {f : Frame g M} (hf : frameJacobianForm M f ≠ 0) :
    AlgebraicIndependent ℚ fun i => thetaFraction (g := g) M (f i) := by
  classical
  have hDetNe : ArithmeticCore.HeightUnderFieldExtension.holomorphicAlgebra.jacobianDet6 (fun s => thetaGenerator (g := g) M (f s)) ≠ 0 := by
    intro h0
    apply hf
    rw [frameJacobianForm, normalizedJacobian, h0, mul_zero, smul_zero]
  have hconv : Convex ℝ (siegelChartOpen g : Set (ExtendedSymmetricIndex g → ℂ)) :=
    fun x hx y hy a b ha hb hab => convex_siegel_coords hx hy ha hb hab
  have hq : AlgebraicIndependent ℚ fun s => thetaGenerator (g := g) M (f s) :=
    (ArithmeticCore.HeightUnderFieldExtension.holomorphicAlgebra.algebraic_independent_of_jacobian_ne hconv.isPreconnected hDetNe).restrictScalars
      (K := ℂ) (algebraMap ℚ ℂ).injective
  exact hq.map' (f := IsScalarTower.toAlgHom ℚ (SiegelChartAlgebra g) (FunctionField3 g))
    (IsFractionRing.injective (SiegelChartAlgebra g) (FunctionField3 g))

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
