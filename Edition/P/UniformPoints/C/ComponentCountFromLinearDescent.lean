/- Reading edition
Uses a linear descent input for trivial torsion fibers to bound the number of irreducible
components of an algebraic set cut out by polynomials of bounded degree.
-/

import P.UniformPoints.S.SpecializationOfGeneralTypeSubfields
import P.UniformPoints.I.IsolatedPointsOfVarieties

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.ProductDescentBounds.S
open MvPolynomial Set

theorem component_count_of_linear_descent (iso : UniformPoints2.S.BezoutIsolatedPoints) : UniformPoints2.S.componentCountBound := by
  intro k _ _ _ ι _ δ T h
  classical
  refine ⟨_, (encard_image_le _ _).trans ?_, cast_val_of_dvd T, ?_⟩
  · obtain ⟨Ω, _, _, _, t, ht⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω) (t : ι → Ω), AlgebraicIndependent k t := ⟨_, _, _, inferInstance, _, algebraic_independent_X_in_algebraic_closure⟩
    have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
    choose T' a b using fun I : Set ι => exists_bounded_equations_fixing_coordinates T I t h
    refine (encard_le_encard fun p m => ?_).trans ((left_independent_input_proof Finset.univ _ _ fun I : Set ι =>
      (encard_image_le (fun x : ι → Ω => RingHom.ker (aeval x : MvPolynomial ι k →ₐ[k] Ω)) _).trans (iso Ω ι (δ + 1) (T' I) (a I))).trans_eq ?_)
    · obtain ⟨I, x, e, q⟩ := exists_isolated_point_of_minimal_prime ht m
      refine mem_iUnion₂.2 ⟨I, Finset.mem_univ I, x, ?_, e.symm⟩
      rw [b I]
      exact q
    · rw [Finset.card_univ, Fintype.card_set, ← Nat.cast_mul, ← mul_pow]
      rfl
  · rintro _ ⟨p, m, rfl⟩
    have := m.1.1
    refine ⟨⟨p, Set.ext fun x => ⟨fun a => ⟨trivial, a⟩, fun a => a.2⟩⟩, nonempty_iff_ne_empty.2 fun e => this.one_notMem ((vanishes_on_zero_locus_iff_mem_prime p 1).1 (by simp [e])), fun A B z => ?_⟩
    exact (this.mem_or_mem ((vanishes_on_zero_locus_iff_mem_prime p _).1 z)).imp (vanishes_on_zero_locus_iff_mem_prime p A).2 (vanishes_on_zero_locus_iff_mem_prime p B).2
end UniformPoints2.ProductDescentBounds.S
