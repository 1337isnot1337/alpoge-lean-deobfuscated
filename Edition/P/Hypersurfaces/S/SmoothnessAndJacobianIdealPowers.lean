/- Reading edition
Relates smoothness of positive-degree homogeneous forms to their complex gradient zeros
and shows that the Jacobian ideal contains a power of each variable.
-/

import P.Hypersurfaces.O.OperatorModelAndFormMatrixRepSpecs

open MvPolynomial

namespace SmoothHypersurfaces2.OperatorModel
namespace HomogeneousZeros
theorem exists_pow_X_mem_span_of_common_zero2 {n : ℕ} {G : Fin n → MvPolynomial (Fin n) ℂ} (h : ∀ x : Fin n → ℂ, (∀ i, eval x (G i) = 0) → x = 0) (i : Fin n) :
    ∃ N : ℕ, (X i : MvPolynomial (Fin n) ℂ) ^ N ∈ Ideal.span (Set.range G) :=
  (vanishingIdeal_zeroLocus_eq_radical (K := ℂ) (Ideal.span (Set.range G))).le fun x m => by
    rw [aeval_X, h x fun j => m _ (Ideal.subset_span ⟨j, rfl⟩), Pi.zero_apply]
theorem map_X_eq_zero_of_common_zero {n : ℕ} {G : Fin n → MvPolynomial (Fin n) ℂ} (h : ∀ x : Fin n → ℂ, (∀ i, eval x (G i) = 0) → x = 0) {k : Type} [Field k]
    (f : MvPolynomial (Fin n) ℂ →+* k) (z : ∀ i, f (G i) = 0) (i : Fin n) : f (X i) = 0 := by
  obtain ⟨N, m⟩ := exists_pow_X_mem_span_of_common_zero2 h i
  exact pow_eq_zero_iff'.1 ((map_pow f _ N).symm.trans ((Ideal.span_le.2 (Set.range_subset_iff.2 z) : _ ≤ RingHom.ker f) m)) |>.1
theorem eval_eq_zero_of_pderiv_eq_zero {n d : ℕ} {F : MvPolynomial (Fin n) ℂ} (d1 : 1 ≤ d) (h : F.IsHomogeneous d) {x : Fin n → ℂ} (z : ∀ i, eval x (pderiv i F) = 0) : eval x F = 0 := by
  have e := congrArg (eval x) h.sum_X_mul_pderiv
  simp only [map_sum, map_mul, z, mul_zero, Finset.sum_const_zero, map_nsmul, nsmul_eq_mul, map_natCast] at e
  exact (mul_eq_zero.1 e.symm).resolve_left (Nat.cast_ne_zero.2 (by omega))
end HomogeneousZeros

theorem smoothness_and_jacobian_powers : SmoothnessJacobianCriterion := fun _ _ _ d1 h => ⟨⟨fun s x z => s ℂ (RingHom.id ℂ) x (HomogeneousZeros.eval_eq_zero_of_pderiv_eq_zero d1 h z) z, fun s _ _ φ x _ z =>
  _root_.funext fun i => (eval₂_X φ x i).symm.trans (HomogeneousZeros.map_X_eq_zero_of_common_zero s (eval₂Hom φ x) z i)⟩, HomogeneousZeros.exists_pow_X_mem_span_of_common_zero2⟩

end SmoothHypersurfaces2.OperatorModel
