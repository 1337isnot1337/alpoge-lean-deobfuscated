/- Reading edition
Restricts automorphisms of the algebraic closure of ℚ to a finite extension containing a
prescribed finite set and obtains a positive power fixing that set.
-/

import P.AdditionalResults.A.AlgebraicNumberInertiaPredicates

namespace AbelianVarietyArithmetic.FiniteGaloisRestriction

variable {p : ℕ} [Fact p.Prime]

instance instIsAlgClosure2 : IsAlgClosure ℚ AlgNumbers := by
  convert AlgebraicClosure.instIsAlgClosure ℚ
  all_goals first | rfl | exact Subsingleton.elim _ _

instance instIsGalois : IsGalois ℚ AlgNumbers := IsAlgClosure.isGalois ℚ AlgNumbers

noncomputable def toRatAlgAut : RingAut AlgNumbers →* (AlgNumbers ≃ₐ[ℚ] AlgNumbers) where
  toFun g := { g with commutes' := fun q => by simp }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem exists_finite_galois_restriction (S : Finset AlgNumbers) : ∃ (L : ComplexSubfield) (_ : FiniteDimensional ℚ L)
    (r : RingAut AlgNumbers →* (L ≃ₐ[ℚ] L)), (∀ a ∈ S, a ∈ L) ∧ ∀ g (y : L), (r g y : AlgNumbers) = g y := by
  let L := FiniteGaloisIntermediateField.adjoin ℚ (S : Set AlgNumbers)
  have : Normal ℚ L.toIntermediateField := L.isGalois.to_normal
  exact ⟨L.toIntermediateField, inferInstance, (AlgEquiv.restrictNormalHom L).comp toRatAlgAut,
    fun a ha => FiniteGaloisIntermediateField.subset_adjoin ℚ (S : Set AlgNumbers) ha,
    fun g y => AlgEquiv.restrictNormalHom_apply _ _ y⟩

theorem exists_pow_fixes_finset (S : Finset AlgNumbers) (g : RingAut AlgNumbers) :
    ∃ n ≠ 0, ∀ a ∈ S, (g ^ n) a = a := by
  obtain ⟨L, _, r, hS, hr⟩ := exists_finite_galois_restriction S
  refine ⟨Nat.card (L ≃ₐ[ℚ] L), Nat.card_pos.ne', fun a ha => ?_⟩
  have := hr (g ^ Nat.card (L ≃ₐ[ℚ] L)) ⟨a, hS a ha⟩
  rw [map_pow, pow_card_eq_one'] at this
  exact this.symm

end AbelianVarietyArithmetic.FiniteGaloisRestriction
