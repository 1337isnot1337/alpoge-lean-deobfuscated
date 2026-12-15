/- Reading edition
Shows that the constraint operator on integer matrices coincides with subobject mapping
and proves a relative-distance adjunction between the constraint operator and its
pullback.
-/

module
public import P.ZeroEstimates.L.LocalPlaceAndReductionStructures

@[expose] public section

noncomputable section
open scoped ENNReal
namespace ZeroEstimates.Field.IntegralModelData
open AuxiliaryTheory
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : IntegralModelData 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem constraintOp_intCast_eq_map (t : Matrix κ ι ℤ) (S : B.T.Sub ι) : B.map25 (toCoordPolynomial t) S = S.map t := by
  rw [map25, B.iso_map, OrderIso.apply_symm_apply]

theorem rel_constraintOp_sup_eq_rel_pullback (t : Matrix κ ι O) (A : B.T.Sub ι) (C : B.T.Sub κ) :
    B.T.rel (B.map25 t A ⊔ C) C = B.T.rel A (B.comap9 t C) := by
  have h1 : B.map25 t A ⊔ C = B.iso κ (((B.iso ι).symm A).map t ⊔ (B.iso κ).symm C) := by
    rw [OrderIso.map_sup, OrderIso.apply_symm_apply]; rfl
  calc B.T.rel (B.map25 t A ⊔ C) C
      = B.T.rel (B.iso κ (((B.iso ι).symm A).map t ⊔ (B.iso κ).symm C)) (B.iso κ ((B.iso κ).symm C)) := by
        rw [h1, OrderIso.apply_symm_apply]
    _ = B.embed6.rel (((B.iso ι).symm A).map t ⊔ (B.iso κ).symm C) ((B.iso κ).symm C) := B.mapRefl _ _
    _ = B.embed6.rel ((B.iso ι).symm A) (((B.iso κ).symm C).comap2 t) := B.embed6.rel_map _ _ _
    _ = B.T.rel A (B.comap9 t C) := by
        rw [← B.mapRefl, OrderIso.apply_symm_apply]; rfl

end ZeroEstimates.Field.IntegralModelData
