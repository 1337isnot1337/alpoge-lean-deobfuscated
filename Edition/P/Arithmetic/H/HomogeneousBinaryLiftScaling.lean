/- Reading edition
Applies homogeneous polynomial evaluation to each coordinate to show that scaling the
input by a scales the lift by a raised to its degree.
-/

module
public import P.Arithmetic.B.BasicPreperiodicProperties

@[expose] public section

noncomputable section

namespace ArithmeticCore.UniformDegreeBound2

open MvPolynomial

private theorem eval_smul_of_isHomogeneous {σ F : Type} [Field F] {n : ℕ} {p : MvPolynomial σ F}
    (hp : p.IsHomogeneous n) (a : F) (x : σ → F) : eval (a • x) p = a ^ n * eval x p := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hp.degree_eq_sum_deg_support hd]
  ring

theorem lift_smul_of_homogeneous : LiftHomogeneous := by
  intro F _ δ f a x
  funext e
  simp only [HomogeneousMap2.lift, Pi.smul_apply, smul_eq_mul]
  exact eval_smul_of_isHomogeneous (f.homogeneous e) a x

end ArithmeticCore.UniformDegreeBound2
