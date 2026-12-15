/- Reading edition
Defines a lift from submodules of an interval system into the ambient system, proving it
is an injective lattice map onto submodules between the bottom and top powers that
preserves relative height.
-/

module

public import P.Auxiliary.D.DimensionTheoryConstructions
public import P.Auxiliary.K.KroneckerReindexAndBlockLemmas

@[expose] public section

open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.NormRealization
open SubmoduleModel SubmoduleModel.Sub SubobjectBounds
variable {M : StrictMeasuredSystem.{0} ℚ} {A B : M.toSubmoduleModel.Sub Unit} {h : B ≤ A} {hfin : M.rel A B ≠ ∞}
  {ι κ : Type} [Fintype ι] [Fintype κ]

def four_point_height_bound (T : (M.exists_lattice_matrix_factorization A B h hfin).Sub ι) : M.toSubmoduleModel.Sub ι := (up ι).symm (StrictMeasuredSystem.lift T)

def joinAt (h : B ≤ A) (hfin : M.rel A B ≠ ∞) (ι : Type) [Fintype ι] :
    M.toSubmoduleModel.Sub ι →o (M.exists_lattice_matrix_factorization A B h hfin).Sub ι where
  toFun S := StrictMeasuredSystem.upper_companion h hfin (up ι S)
  monotone' _ _ l := StrictMeasuredSystem.project_mono ((up ι).monotone l)

theorem up_embed_eq_lift (T : (M.exists_lattice_matrix_factorization A B h hfin).Sub ι) : up ι (four_point_height_bound T) = StrictMeasuredSystem.lift T :=
  (up ι).apply_symm_apply _

theorem submodule_embedding_injective :
    Function.Injective (four_point_height_bound : (M.exists_lattice_matrix_factorization A B h hfin).Sub ι → M.toSubmoduleModel.Sub ι) :=
  (up ι).symm.injective.comp StrictMeasuredSystem.lift_injective2

theorem above_inf (S T : (M.exists_lattice_matrix_factorization A B h hfin).Sub ι) : four_point_height_bound (S ⊓ T) = four_point_height_bound S ⊓ four_point_height_bound T := by
  rw [four_point_height_bound, StrictMeasuredSystem.lift_inf3, OrderIso.map_inf]; rfl

theorem above_sup (S T : (M.exists_lattice_matrix_factorization A B h hfin).Sub ι) : four_point_height_bound (S ⊔ T) = four_point_height_bound S ⊔ four_point_height_bound T := by
  rw [four_point_height_bound, StrictMeasuredSystem.lift_sup2, OrderIso.map_sup]; rfl

theorem above_top : four_point_height_bound (⊤ : (M.exists_lattice_matrix_factorization A B h hfin).Sub ι) = A.pow ι :=
  (up ι).symm_apply_eq.2 (by rw [StrictMeasuredSystem.lift_top3, up_pow_eq_replicate])

theorem above_bot : four_point_height_bound (⊥ : (M.exists_lattice_matrix_factorization A B h hfin).Sub ι) = B.pow ι :=
  (up ι).symm_apply_eq.2 (by rw [StrictMeasuredSystem.lift_bot2, up_pow_eq_replicate])

theorem interval_lift_map (t : Matrix κ ι ℚ) (S : (M.exists_lattice_matrix_factorization A B h hfin).Sub ι) :
    four_point_height_bound (S.map t : (M.exists_lattice_matrix_factorization A B h hfin).Sub κ) = (four_point_height_bound S).map t ⊔ B.pow κ :=
  (up κ).symm_apply_eq.2 (by rw [StrictMeasuredSystem.lift_map2, OrderIso.map_sup, up_map, up_embed_eq_lift, up_pow_eq_replicate])

theorem interval_lift_comap (t : Matrix κ ι ℚ) (S : (M.exists_lattice_matrix_factorization A B h hfin).Sub κ) :
    four_point_height_bound (S.comap2 t : (M.exists_lattice_matrix_factorization A B h hfin).Sub ι) = (four_point_height_bound S).comap2 t ⊓ A.pow ι :=
  (up ι).symm_apply_eq.2 (by rw [StrictMeasuredSystem.lift_comap, OrderIso.map_inf, up_comap, up_embed_eq_lift, up_pow_eq_replicate])

theorem lower_pow_le_interval_lift (T : (M.exists_lattice_matrix_factorization A B h hfin).Sub ι) : B.pow ι ≤ four_point_height_bound T :=
  above_bot (ι := ι) (hfin := hfin) ▸ (up ι).symm.monotone (StrictMeasuredSystem.lift_le_lift_iff.2 bot_le)

theorem interval_lift_le_upper_pow (T : (M.exists_lattice_matrix_factorization A B h hfin).Sub ι) : four_point_height_bound T ≤ A.pow ι :=
  above_top (ι := ι) (hfin := hfin) ▸ (up ι).symm.monotone (StrictMeasuredSystem.lift_le_lift_iff.2 le_top)

theorem rel_eq_rel_embed (S T : (M.exists_lattice_matrix_factorization A B h hfin).Sub ι) :
    (M.exists_lattice_matrix_factorization A B h hfin).rel S T = M.rel (four_point_height_bound S) (four_point_height_bound T) := by
  rw [StrictMeasuredSystem.rel_eq_rel_lift, ← up_embed_eq_lift S, ← up_embed_eq_lift T, rel_up]

theorem embed_restrict_of_between {S : M.toSubmoduleModel.Sub ι} (h₁ : B.pow ι ≤ S) (h₂ : S ≤ A.pow ι) :
    four_point_height_bound (joinAt h hfin ι S) = S := by
  refine (up ι).symm_apply_eq.2 ?_
  change StrictMeasuredSystem.lift (StrictMeasuredSystem.upper_companion h hfin (up ι S)) = _
  rw [StrictMeasuredSystem.lift_project, ← up_pow_eq_replicate, ← up_pow_eq_replicate, inf_eq_left.2 ((up ι).monotone h₂),
    sup_eq_left.2 ((up ι).monotone h₁)]

theorem restrict_embed (T : (M.exists_lattice_matrix_factorization A B h hfin).Sub ι) : joinAt h hfin ι (four_point_height_bound T) = T :=
  submodule_embedding_injective (embed_restrict_of_between (lower_pow_le_interval_lift T) (interval_lift_le_upper_pow T))

theorem restrict_eq_of_embed_eq {S : M.toSubmoduleModel.Sub ι} {T : (M.exists_lattice_matrix_factorization A B h hfin).Sub ι} (e : four_point_height_bound T = S) :
    joinAt h hfin ι S = T :=
  e ▸ restrict_embed T

end AuxiliaryTheory.PlanarValuation.NormRealization
