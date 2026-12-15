/- Reading edition
Combines the uncountability axiom and fiber lifting through Ackermann-bounded equivalences
to produce bounded fiber witnesses, then specializes to the complex structure using the
equality core statements.
-/

import P.SpecialPoints.C.ComplexEquivalenceExtensionInstance
import P.SpecialPoints.B.BoundedRootCountsForSpecializations

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.FieldClosureComparison
open Set AlgebraicHeight MvPolynomial
attribute [local irreducible] scale2
variable {K : Type} [Field K] [CharZero K] {R : ℕ} {T : thetaChar K} {α β : Type} [FiniteCoords K α] [FiniteCoords K β] {w : T.W} (a : α)
variable (ρ : ∀ w, UniformPowerComparison (T.r w)) (c : ∀ w w', Core (T.r w) (T.r w'))
include ρ c
theorem lift (o : 2 ≤ R) (p : lexKey K α ≤ R) (q : lexKey K β ≤ R) (b : β) (j) {z : K}
    (h : Eqv T ((ack 4)^[7 * lexKey K β + 14] R) w (a, FiniteCoords.e (K := K) b j) w (a, z)) : ∃ b' : β, Eqv T R w (a, b) w (a, b') ∧
      FiniteCoords.e b' j = z ∧ ∀ i, FiniteCoords.e (K := K) b i ∈ exists_finite_fiber_values (baseDim R a) → FiniteCoords.e (K := K) b' i ∈ exists_finite_fiber_values (baseDim R a) := by
  have l : lexKey K (α × K) ≤ 2 * R := Fintype.card_sum.trans_le ((add_le_add p (show lexKey K K ≤ R from
    Fintype.card_unit.trans_le (by omega))).trans (two_mul R).ge)
  rw [show 7 * lexKey K β + 14 = 9 + (7 * lexKey K β + 5) by omega, Function.iterate_add_apply] at h
  have := within_bounds_val_closure_of_eqv ρ o (hMulLeftLe le_rfl _) (hMulLeftLe (y := ack 4 R) (l.trans (le_trans (by omega) (leading_block_matrix_bound le_rfl))) (7 * lexKey K β + 4)) h
  rw [Function.iterate_add_apply] at this
  obtain ⟨b', t⟩ := exists_extension_within_bounds (ρ w) (ρ w) (c w w) (((finite_bounded_algebraic R).image _).union (finite_range _)) (FiniteCoords.e b) Finset.univ _ this
  obtain ⟨b', rfl⟩ := (FiniteCoords.e (K := K) (α := β)).surjective b'
  refine ⟨b', eqv_of_within_bounds_val_closure ((Fintype.card_sum.trans_le (add_le_add p q)).trans (two_mul R).ge) (t.mono (mono26 ?_)), sub_eq_zero.1
    ((t.z (ρ w) (ρ w) coe_coeff_ne_zero _ (up (sub2 (k := 0) (base_proof (.inr ⟨j, by simp, rfl⟩)) (base_proof (.inl (.inr ⟨.inr (), rfl⟩)))) (hMulLeftLe o _))).1 (sub_self _)),
    fun i ⟨_, ⟨P, u, e⟩, v, s⟩ => ⟨_, ⟨P, u, e⟩, v, ?_⟩⟩
  · rintro _ (m | ⟨i | i, rfl⟩)
    exacts [.inl (.inl m), .inl (.inr ⟨.inl i, rfl⟩), .inr ⟨i, by simp, rfl⟩]
  have g : Eqv T R w (a, FiniteCoords.e (K := K) b i) w (a, FiniteCoords.e (K := K) b' i) := eqv_of_within_bounds_val_closure l (t.mono (mono26 (by
    rintro _ (m | ⟨i | _, rfl⟩)
    exacts [.inl (.inl m), .inl (.inr ⟨.inl i, rfl⟩), .inr ⟨i, by simp, rfl⟩])))
  have z := boundedPoly_C (σ := FiniteCoords.ι K (α × K)) (bounded_zero3 (K := K) (show 1 ≤ R by omega))
  have := (g P _ u z).and (g _ P z u)
  simp only [PureShimuraBounds2.ev, eval_C, ← (ρ w).zero] at this
  rw [← e, eval_specialize_eq_ev] at s ⊢
  exact this.1 s
theorem bounded_fiber_witnesses_of_one (o : ∀ w, One (T.r w)) : PureShimuraBounds2.K.boundedFiberWitnesses T := fun α β _ _ R l p q S d w a b h => by
  classical
  replace l : 65536 ≤ R := l
  have on := fun R' (u : R ≤ R') => one2 (x := (ack 4)^[7 * lexKey K β + 14] R') a (o w) (hMulLeftLe (by omega) _)
    (hMulLeftLe (x := lexKey K α + 1) (y := ack 4 R') (le_trans (by omega) (leading_block_matrix_bound u)) (7 * lexKey K β + 13))
  have e' : ∀ k R', ack 4 (ack 4 ((ack 4)^[k] R')) = (ack 4)^[k + 2] R' := fun k R' =>
    (Function.iterate_add_apply _ 2 k R').symm.trans (by rw [add_comm])
  have e : ∀ R', ack 4 (ack 4 ((ack 4)^[7 * lexKey K β + 14] R')) = (ack 4)^[7 * lexKey K β + 16] R' := e' _
  have rr := Nat.le_mul_self R
  have n : ∀ k, k ≤ 99 * (R * R) → (ack 4)^[k] R ≤ A 2 R := fun k u =>
    have := (ack_three_le_iterated_bound (le_refl R) le_rfl).trans (hGrowth10 (R := R) (c := 2) (by omega) (by omega))
    have := lt_ack_right 6 R
    ((ack_mono_right 4).iterate k this.le).trans (hGrowth10 (by omega) (by omega))
  simp only [e] at on
  refine ⟨?_, fun f => ?_⟩
  · suffices ∀ s : Finset (FiniteCoords.ι K β), ∃ b', S w (a, b') ∧ ∀ j ∈ s, FiniteCoords.e (K := K) b' j ∈ exists_finite_fiber_values (baseDim ((ack 4)^[(7 * lexKey K β + 16) * s.card] R) a)
      from (this .univ).imp fun b' t => ⟨t.1, dependent_of_nontrivial_root a fun j => roots_mono_of_le (n _ ((Nat.mul_le_mul (show _ ≤ 99 * R by omega) q).trans
        (mul_assoc _ _ _).le)) (t.2 j (by simp))⟩
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨b, h, by simp⟩
    | insert j s m t =>
      obtain ⟨b, h, t⟩ := t
      obtain ⟨z, u, v⟩ := (on _ (hMulLeftLe le_rfl ((7 * lexKey K β + 16) * s.card)) (FiniteCoords.e b j)).2
      obtain ⟨b', v1, rfl, v3⟩ := lift a ρ c (hMulLeftLe (by omega) _) (hMulLeftLe p _) (hMulLeftLe q _) b j v
      rw [Finset.card_insert_of_notMem m, mul_add_one, add_comm (_ * _), Function.iterate_add_apply]
      exact ⟨b', d _ _ _ _ (eqv_mono2 v1 (hMulLeftLe le_rfl _)) h, Finset.forall_mem_insert _ _ _ |>.2
        ⟨u, fun i r => roots_mono_of_le (hMulLeftLe le_rfl _) (v3 i (t i r))⟩⟩
  have t : ∀ b ∈ {b' | S w (a, b')}, ∀ j, FiniteCoords.e (K := K) b j ∈ exists_finite_fiber_values (baseDim ((ack 4)^[7 * lexKey K β + 16] R) a) := fun b h j =>
    (on R le_rfl _).1.resolve_right (not_not.2 ((f.image fun b => FiniteCoords.e (K := K) b j).mono fun z v =>
      (lift a ρ c (by omega) p q b j v).imp fun b' v => ⟨d _ _ _ _ v.1 h, v.2.1⟩))
  obtain ⟨u, v⟩ := bounded_roots_finite_card_le (K := K) a (hMulLeftLe p (7 * lexKey K β + 16))
  have g := hMulLeftLe l (7 * lexKey K β + 16)
  exact ⟨dependent_of_nontrivial_root a fun j => roots_mono_of_le (n _ (by omega)) (t b h j), (left_independent_input_proof (root_set_finite_card_le u).1 _ t (FiniteCoords.e (K := K) (α := β)).injective.injOn).2.trans
    ((twice_pow_le (v.trans (Nat.le_add_right _ 2)) ((hMulLeftLe q _).trans ((ground_le_iterated_scale 5 _).trans (Nat.le_add_right _ 2)))).trans ((iterate_tensorPow_le_ack_four 6 _).trans
      ((ack_mono_right 4 (le_trans (by omega) (leading_block_matrix_bound (le_refl ((ack 4)^[7 * lexKey K β + 16] R))))).trans
        ((e' _ R).trans_le (n _ (by omega))))))⟩
omit ρ c in
theorem complex_fiber_witnesses : PureShimuraBounds2.K.complexFiberWitnesses := bounded_fiber_witnesses_of_one (T := complexEquality) (fun _ => comparison_unique2) (fun _ _ => equality_core_holds) fun _ => complex_eq_satisfies_one
end PureShimuraBounds2.FieldClosureComparison
