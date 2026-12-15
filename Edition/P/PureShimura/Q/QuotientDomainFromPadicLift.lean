/- Reading edition
Proves a packaged statement about valued coordinate rings by feeding the graded span
denominator containment lemma with integrality data for algebraic integers, giving the
required bounds for each point family.
-/

import P.PureShimura.B.BoundedRepresentationsAndConjugateNorms
import P.PureShimura.B.BoundedIntegralityClosureProperties

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.Auxiliary56.A
open MvPolynomial
attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem integrality_holds2 : archimedeanSizeBoundInputs := fun e => ⟨0, fun R _ _ V x δ 𝔇 d h => ⟨fun B k r i ar A Y a b hy =>
  reduce_to_algebraic_setup h AlgebraicIntegers fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e₁ e₀ => by
  rw [PortIndex, ← e₀] at i
  obtain ⟨Q, q0, -, hIsFormula, hAdEqNeg⟩ := exists_minpoly_lift (closed_iff_common_zero_locus AlgebraicIntegers mem_algebraic_integers_of_integral) i
  refine (W.BoundedIntegralClosure.boundedIntegral_iff_integral_coeffs _ _ _ _ _).2 ⟨Q, hIsFormula, fun y m => ?_, fun τ p t z => ?_⟩
  · obtain ⟨χ, c1, c2⟩ := hy y m
    have := congrArg χ.toRingHom hAdEqNeg
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero, e₀] at this
    rw [← c1, ← c2, ← this]
    congr 1
    exact ringHom_ext (fun a => by simp [matrix_point_norm_two_sided]) fun i => by simp [matrix_point_norm_two_sided]
  obtain ⟨χ, c⟩ := ext (Polynomial.aeval r).toRingHom (RingHom.IsIntegral.tower_top Polynomial.C _ fun u => by
    rw [show (Polynomial.aeval r).toRingHom.comp Polynomial.C = algebraMap (MvPolynomial (Fin (e + 1)) ℂ) R from
      RingHom.ext fun a => Polynomial.aeval_C r a]
    exact Algebra.IsIntegral.isIntegral u)
    (Polynomial.eval₂RingHom (eval₂Hom τ.toRingHom p) t) fun P w => by
      obtain ⟨G, rfl⟩ := minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral r) w
      rw [map_mul, ← q0, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map]
      refine mul_eq_zero_of_left (.trans ?_ z) _
      congr 1
      exact ringHom_ext (fun a => (congrArg (eval₂Hom τ.toRingHom p) (map_C _ a)).trans (by simp; rfl))
        fun i => (congrArg (eval₂Hom τ.toRingHom p) (map_X _ i)).trans (by simp)
  have := ar τ χ fun a => by simpa [e₁] using c (.C (C a))
  rwa [show χ r = t by simpa using c .X, show χ ∘ x = p from funext fun i => by simpa [e₁] using c (.C (X i))] at this,
  fun _ _ => exists_relation_of_integral h⟩⟩

end PureShimura2.Auxiliary56.A
