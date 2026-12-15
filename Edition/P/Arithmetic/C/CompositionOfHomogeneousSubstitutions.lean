/- Reading edition
Computes substitution on linear forms and proves that matrix multiplication induces
composition in reverse order on homogeneous polynomials.
-/

module
public import P.Arithmetic.H.HomogeneousInterpolationAndDeterminantLaws

public section

noncomputable section

namespace ArithmeticCore.AmpleCotangent2.TangentHeightLowerBound

open MvPolynomial

theorem subst_linearForm {K : Type} [Field K] {n : ℕ} (G H : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    subst H (∑ j, C (G i j) * X j) = ∑ k, C ((G * H) i k) * X k := by
  simp only [subst, map_sum, map_mul, aeval_C, aeval_X, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
    mul_assoc]
  exact Finset.sum_comm

theorem subst_mul3 {K : Type} [Field K] {n : ℕ} (G H : Matrix (Fin n) (Fin n) K) (q : MvPolynomial (Fin n) K) :
    subst (G * H) q = subst H (subst G q) := by
  change _ = (aeval fun i => ∑ j, C (H i j) * X j) (aeval (fun i => ∑ j, C (G i j) * X j) q)
  rw [← AlgHom.comp_apply, comp_aeval]
  exact congrArg (fun f => aeval f q) (funext fun i => (subst_linearForm G H i).symm)

theorem homogeneous_subst_mul : HomogeneousSubstitutionComposition := by
  intro K _ n N G H
  refine LinearMap.ext fun q => Subtype.ext ?_
  exact subst_mul3 G H q

end ArithmeticCore.AmpleCotangent2.TangentHeightLowerBound
