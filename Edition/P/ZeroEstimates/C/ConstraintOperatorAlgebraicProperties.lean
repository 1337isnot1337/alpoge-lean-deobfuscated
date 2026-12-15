/- Reading edition
Establishes functoriality, identity action, subadditivity under matrix addition, and the
Galois connection with pullback for the matrix constraint operator in grid geometry.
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

theorem constraint_op_comp (s : Matrix μ κ O) (t : Matrix κ ι O) (S : B.T.Sub ι) : B.map25 s (B.map25 t S) = B.map25 (s * t) S := by
  simp only [map25, OrderIso.symm_apply_apply, SubmoduleModel.Sub.map_map2]

theorem constraint_op_one [DecidableEq ι] (S : B.T.Sub ι) : B.map25 (1 : Matrix ι ι O) S = S := by
  simp only [map25, SubmoduleModel.Sub.map_one2, OrderIso.apply_symm_apply]

theorem gc_constraintOp_pullback (t : Matrix κ ι O) : GaloisConnection (B.map25 t) (B.comap9 t) := by
  intro S S'
  simp only [map25, comap9]
  rw [← OrderIso.le_symm_apply]
  exact (SubmoduleModel.Sub.gc_map_comap2 t _ _).trans (OrderIso.symm_apply_le (B.iso ι))

theorem constraintOp_add_le (t t' : Matrix κ ι O) (S : B.T.Sub ι) : B.map25 (t + t') S ≤ B.map25 t S ⊔ B.map25 t' S := by
  simp only [map25]
  rw [← map_sup (B.iso κ)]
  refine (B.iso κ).monotone ?_
  rw [SubmoduleModel.Sub.le_iff_pointwise, SubmoduleModel.Sub.val_sup, SubmoduleModel.Sub.val_map, SubmoduleModel.Sub.val_map, SubmoduleModel.Sub.val_map, arithmeticAction_add]
  exact Submodule.map_add_le _ _ _

end ZeroEstimates.Field.IntegralModelData
