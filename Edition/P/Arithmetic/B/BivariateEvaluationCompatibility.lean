/- Reading edition
Proves that evaluating the multivariate image of a bivariate polynomial at a pair agrees
with nested evaluation, by checking the composed coefficient homomorphism and applying
hom_eval2.
-/

module
public import P.Arithmetic.C.CurveCountingReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.SaturatedFiltration
open Polynomial

namespace BivariateEvalCompat

theorem aeval_pair_comp_coeff_hom {S : Type} [CommRing S] [Algebra ℚ S] (s t : S) :
    (MvPolynomial.aeval ![s, t]).toRingHom.comp (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) =
      eval₂RingHom (algebraMap ℚ S) s := by
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp
  · simp

end BivariateEvalCompat

theorem bivariate_eval_compat_holds : BivariateEvalCompat := by
  intro S _ _ G s t
  have h := Polynomial.hom_eval₂ G (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
    (MvPolynomial.aeval ![s, t]).toRingHom (MvPolynomial.X 1)
  rw [BivariateEvalCompat.aeval_pair_comp_coeff_hom] at h
  simpa [doublingHom] using h

end ArithmeticCore.IntegralPointCounting2.SaturatedFiltration
