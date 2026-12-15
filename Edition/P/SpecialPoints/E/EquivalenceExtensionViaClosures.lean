/- Reading edition
Shows bounded-height numbers form a step-closed filtration and translates between fiber
equivalence and closure compatibility to extend equivalent tuples by one coordinate with
Ackermann-iterated bounds.
-/

import P.SpecialPoints.Q.QuantitativeAlgebraAndDefinabilityStatements
import P.SpecialPoints.B.BoundedAlgebraicInterface
import P.SpecialPoints.P.PolynomialControlOfFieldClosures

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.FieldClosureComparison
open Set AlgebraicHeight
variable {K : Type} [Field K] {R k : ℕ}
theorem finite_bounded_algebraic [CharZero K] (R : ℕ) : {z : K | flagWeightsSatisfy R z}.Finite := by
  classical
  refine (Polynomial.bUnion_roots_finite (algebraMap ℤ K) R (finite_Icc (-R : ℤ) R)).subset fun z ⟨P, o, d, c, e⟩ => ?_
  exact mem_biUnion (show P ∈ {f : Polynomial ℤ | _ ∧ ∀ i, _} from ⟨d, fun i => abs_le.1 (c i)⟩) (Multiset.mem_toFinset.2
    (Polynomial.mem_aroots.2 ⟨o, e⟩))
theorem bounded_height_filtration (h : 2 ≤ R) : StepClosedFiltration fun c => {z : K | flagWeightsSatisfy (scale2^[4 * c] R) z} := by
  have i : ∀ c, ∀ z : ℤ, |z| ≤ 1 → flagWeightsSatisfy (scale2^[c] R) (z : K) := fun c z a =>
    have := h.trans (ground_le_iterated_scale c R); of_int_cast_abs_le (a.trans (by omega)) (by omega)
  refine ⟨⟨by simpa using i 0 0 (by simp), by simpa using i 0 1 (by simp)⟩, fun c a p => ?_⟩
  simp only [mul_add, add_comm (4 * c), mul_one, Function.iterate_add_apply, mem_setOf_eq]
  exact ⟨alg_bound_mono p (ground_le_iterated_scale 4 _), by simpa only [Int.cast_neg, Int.cast_one, neg_one_mul] using bounded_mul6 (i _ (-1) (by simp)) p (h.trans (ground_le_iterated_scale _ R)),
    fun b q => ⟨bounded_add4 p q (h.trans (ground_le_iterated_scale _ R)), bounded_mul6 p q (h.trans (ground_le_iterated_scale _ R))⟩⟩
variable {T : thetaChar K} {α β : Type} [FiniteCoords K α] [FiniteCoords K β] {w w' : T.W} {a a' : α}
theorem eqv_mono2 {R' : ℕ} (h : Eqv T R' w a w' a') (l : R ≤ R') : Eqv T R w a w' a' := fun P Q p q => h P Q (permutation_expansion_mono p l) (permutation_expansion_mono q l)
theorem eqv_of_within_bounds_val_closure (c : lexKey K α ≤ 2 * R) (h : withinBounds (T.r w) (T.r w') (valClosure ((ack 4)^[5] R) (diagonalUnionCoordPairs {z | flagWeightsSatisfy R z} (FiniteCoords.e a) (FiniteCoords.e a')))) :
    Eqv T R w a w' a' := fun P Q p q => by
  have l : R + lexKey K α + 1 + (R + 1) ^ lexKey K α ≤ ack 4 (ack 4 (ack 4 (ack 4 (ack 4 R)))) := by
    have b := leading_block_matrix_bound (le_refl R)
    have := (Nat.pow_le_pow_left (Nat.succ_le_of_lt (@Nat.lt_two_pow_self R)) (lexKey K α)).trans ((pow_mul 2 _ _).ge.trans
      (two_pow_le_ack_four (ack_three_le_iterated_bound (y := ack 4 R) (by omega) (by omega))))
    have := leading_block_matrix_bound (leading_block_matrix_bound (leading_block_matrix_bound b))
    have := leading_block_matrix_bound (le_refl (ack 4 (ack 4 (ack 4 (ack 4 R)))))
    simp only [Nat.succ_eq_add_one] at *
    omega
  exact h _ (up (eval_mvPolynomial_mem _ _ p.1 p.2) l) _ (up (eval_mvPolynomial_mem _ _ q.1 q.2) l)
variable (ρ : ∀ w, UniformPowerComparison (T.r w))
include ρ
theorem within_bounds_val_closure_of_eqv (o : 2 ≤ R) (l : R ≤ k) (c : lexKey K α ≤ k) (h : Eqv T ((ack 4)^[9] k) w a w' a') :
    withinBounds (T.r w) (T.r w') (valClosure k (diagonalUnionCoordPairs {z | flagWeightsSatisfy R z} (FiniteCoords.e a) (FiniteCoords.e a'))) := by
  have b := leading_block_matrix_bound (le_refl k)
  have e := two_pow_le_ack_four (ack_three_le_iterated_bound (x := 2 * k + 2 + 1) (z := lexKey K α + 2) b (by omega))
  have t : ∀ P : MvPolynomial (FiniteCoords.ι K α) K, P.totalDegree ≤ 2 ^ (2 * k + 2) ∧ (∀ m, flagWeightsSatisfy (scale2^[4 * 2 ^ ((2 * k + 2 + 1) * (lexKey K α + 2))] R)
      (P.coeff m)) → productCoeff ((ack 4)^[9] k) P := fun P p => ⟨p.1.trans (hMulLeftLe (two_pow_le_ack_four (y := ack 4 k) (by omega)) 7), fun m => alg_bound_mono (p.2 m)
        ((iterate_tensorPow_le_ack_four _ R).trans (ack_mono_right 4 (le_trans (by
          have : _ ≤ ack 4 (ack 4 (ack 4 (ack 4 k))) := hMulLeftLe l 4
          omega) (leading_block_matrix_bound (leading_block_matrix_bound (leading_block_matrix_bound (leading_block_matrix_bound (le_refl (ack 4 (ack 4 (ack 4 (ack 4 k))))))))))))⟩
  refine closure_comparison_of_poly_eval _ _ (ρ w) (ρ w') (bounded_height_filtration o) ?_
  rintro _ ⟨P, p, rfl⟩ _ ⟨Q, q, rfl⟩
  exact h P Q (t P p) (t Q q)
variable [CharZero K] (c : ∀ w w', Core (T.r w) (T.r w'))
include c
theorem exists_extension_of_eqv (o : 2 ≤ R) (p : lexKey K α ≤ R) (q : lexKey K β ≤ R) (h : Eqv T ((ack 4)^[7 * lexKey K β + 14] R) w a w' a') (b : β) :
    ∃ b', Eqv T R w (a, b) w' (a', b') := by
  rw [show 7 * lexKey K β + 14 = 9 + (7 * lexKey K β + 5) by omega, Function.iterate_add_apply] at h
  have := within_bounds_val_closure_of_eqv ρ o (hMulLeftLe le_rfl _) (hMulLeftLe p _) h
  rw [Function.iterate_add_apply] at this
  obtain ⟨b', t⟩ := exists_extension_within_bounds (ρ w) (ρ w') (c w w') (((finite_bounded_algebraic R).image _).union (finite_range _)) (FiniteCoords.e b) Finset.univ _ this
  refine ⟨FiniteCoords.e.symm b', eqv_of_within_bounds_val_closure ((Fintype.card_sum.trans_le (add_le_add p q)).trans (two_mul R).ge) (t.mono (mono26 ?_))⟩
  rintro _ (m | ⟨i | i, rfl⟩)
  exacts [.inl (.inl m), .inl (.inr ⟨i, rfl⟩), .inr ⟨i, by simp, Prod.ext rfl (congrFun (FiniteCoords.e.apply_symm_apply b').symm i)⟩]
theorem equivalence_extension_of_closure : PureShimuraBounds2.K.equivalenceExtension T := fun _ _ _ _ R o p q _ _ _ _ h =>
  have : 65536 ≤ R := o
  exists_extension_of_eqv ρ c (by omega) p q (eqv_mono2 h (hGrowth10 (by omega) (by omega)))
end PureShimuraBounds2.FieldClosureComparison
