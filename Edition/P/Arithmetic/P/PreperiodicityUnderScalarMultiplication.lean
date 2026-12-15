/- Reading edition
Computes how iterated homogeneous lifts and two-vector determinants scale to prove that
nonzero scalar multiplication preserves and reflects preperiodicity.
-/

import P.Arithmetic.B.BasicPreperiodicProperties

noncomputable section

namespace ArithmeticCore.UniformDegreeBound2

open MvPolynomial

variable {F : Type} [Field F] {δ : ℕ}

private theorem eval_smul_of_isHomogeneous {p : MvPolynomial (Fin 2) F} (hp : p.IsHomogeneous δ)
    (a : F) (x : Fin 2 → F) : eval (a • x) p = a ^ δ * eval x p := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hDegreeSum : ∑ i ∈ d.support, d i = δ := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hDegreeSum]
  ring

private theorem HomogeneousMap2.lift_smul (f : HomogeneousMap2 F δ) (a : F) (x : Fin 2 → F) :
    f.lift (a • x) = a ^ δ • f.lift x := by
  funext e
  simp only [HomogeneousMap2.lift, Pi.smul_apply, smul_eq_mul]
  exact eval_smul_of_isHomogeneous (f.homogeneous e) a x

private theorem HomogeneousMap2.iterate_lift_smul (f : HomogeneousMap2 F δ) (a : F) (x : Fin 2 → F) (n : ℕ) :
    f.lift^[n] (a • x) = a ^ (δ ^ n) • f.lift^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, f.lift_smul, ← pow_mul, pow_succ]

private theorem det_smul_smul2 (b c : F) (u v : Fin 2 → F) :
    wedge3 (b • u) (c • v) = b * c * wedge3 u v := by
  simp only [wedge3, Pi.smul_apply, smul_eq_mul]
  ring

theorem preperiodic_scale_invariant : PreperiodicScaleInvariant := by
  intro F _ δ f a x ha
  have key : ∀ i j : ℕ, wedge3 (f.lift^[i] (a • x)) (f.lift^[j] (a • x)) = 0 ↔
      wedge3 (f.lift^[i] x) (f.lift^[j] x) = 0 := by
    intro i j
    rw [f.iterate_lift_smul, f.iterate_lift_smul, det_smul_smul2]
    simp [ha]
  simp only [HomogeneousMap2.isPreperiodic, key, smul_ne_zero_iff_right ha]
end ArithmeticCore.UniformDegreeBound2
