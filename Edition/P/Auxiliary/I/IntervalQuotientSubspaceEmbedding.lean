/- Reading edition
Embeds subspaces of an interval quotient between two subspaces into the ambient system,
showing it preserves lattice operations and relative sizes and inverts the restriction map
on subspaces lying between the bounds.
-/

module

public import P.Auxiliary.S.SubquotientsAndAssociatedGradedMaps
public import P.Auxiliary.S.SubmoduleReindexingAndGradedPieces

@[expose] public section

open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.NormRealization
open SubmoduleModel SubmoduleModel.Sub DimensionConstructions
variable {M : StrictMeasuredSystem.{0} ℚ} {A B : M.toSubmoduleModel.Sub Unit} {h : B ≤ A} {hfin : M.rel A B ≠ ∞}
  {ι κ : Type} [Fintype ι] [Fintype κ]

def four_point_height_bound (T : (M.exists_lattice_matrix_factorization A B h hfin).Sub ι) : M.toSubmoduleModel.Sub ι := (up ι).symm (StrictMeasuredSystem.lift T)

def joinAt (h : B ≤ A) (hfin : M.rel A B ≠ ∞) (ι : Type) [Fintype ι] : M.toSubmoduleModel.Sub ι →o (M.exists_lattice_matrix_factorization A B h hfin).Sub ι where
  toFun S := StrictMeasuredSystem.upper_companion h hfin (up ι S)
  monotone' _ _ l := StrictMeasuredSystem.project_mono ((up ι).monotone l)

theorem up_embed_eq_lift (T : (M.exists_lattice_matrix_factorization A B h hfin).Sub ι) : up ι (four_point_height_bound T) = StrictMeasuredSystem.lift T := (up ι).apply_symm_apply _
theorem submodule_embedding_injective : Function.Injective (four_point_height_bound : (M.exists_lattice_matrix_factorization A B h hfin).Sub ι → M.toSubmoduleModel.Sub ι) :=
  (up ι).symm.injective.comp StrictMeasuredSystem.lift_injective2
theorem above_inf (S T : (M.exists_lattice_matrix_factorization A B h hfin).Sub ι) : four_point_height_bound (S ⊓ T) = four_point_height_bound S ⊓ four_point_height_bound T :=
  (congrArg (up ι).symm (StrictMeasuredSystem.lift_inf3 S T)).trans ((up ι).symm.map_inf _ _)
theorem above_sup (S T : (M.exists_lattice_matrix_factorization A B h hfin).Sub ι) : four_point_height_bound (S ⊔ T) = four_point_height_bound S ⊔ four_point_height_bound T :=
  (congrArg (up ι).symm (StrictMeasuredSystem.lift_sup2 S T)).trans ((up ι).symm.map_sup _ _)
theorem above_top : four_point_height_bound (⊤ : (M.exists_lattice_matrix_factorization A B h hfin).Sub ι) = A.pow ι :=
  (up ι).symm_apply_eq.2 (StrictMeasuredSystem.lift_top3.trans (up_pow_eq_replicate A).symm)
theorem above_bot : four_point_height_bound (⊥ : (M.exists_lattice_matrix_factorization A B h hfin).Sub ι) = B.pow ι :=
  (up ι).symm_apply_eq.2 (StrictMeasuredSystem.lift_bot2.trans (up_pow_eq_replicate B).symm)
theorem interval_lift_map (t : Matrix κ ι ℚ) (S : (M.exists_lattice_matrix_factorization A B h hfin).Sub ι) :
    four_point_height_bound (S.map t : (M.exists_lattice_matrix_factorization A B h hfin).Sub κ) = (four_point_height_bound S).map t ⊔ B.pow κ :=
  (up κ).symm_apply_eq.2 <| (StrictMeasuredSystem.lift_map2 t S).trans <| by rw [OrderIso.map_sup, up_map, up_pow_eq_replicate, up_embed_eq_lift]
theorem interval_lift_comap (t : Matrix κ ι ℚ) (S : (M.exists_lattice_matrix_factorization A B h hfin).Sub κ) :
    four_point_height_bound (S.comap2 t : (M.exists_lattice_matrix_factorization A B h hfin).Sub ι) = (four_point_height_bound S).comap2 t ⊓ A.pow ι :=
  (up ι).symm_apply_eq.2 <| (StrictMeasuredSystem.lift_comap t S).trans <| by rw [OrderIso.map_inf, up_comap, up_pow_eq_replicate, up_embed_eq_lift]
theorem lower_pow_le_interval_lift (T : (M.exists_lattice_matrix_factorization A B h hfin).Sub ι) : B.pow ι ≤ four_point_height_bound T :=
  above_bot.ge.trans ((up ι).symm.monotone (StrictMeasuredSystem.lift_le_lift_iff.2 bot_le))
theorem interval_lift_le_upper_pow (T : (M.exists_lattice_matrix_factorization A B h hfin).Sub ι) : four_point_height_bound T ≤ A.pow ι :=
  ((up ι).symm.monotone (StrictMeasuredSystem.lift_le_lift_iff.2 le_top)).trans above_top.le
theorem rel_eq_rel_embed (S T : (M.exists_lattice_matrix_factorization A B h hfin).Sub ι) : (M.exists_lattice_matrix_factorization A B h hfin).rel S T = M.rel (four_point_height_bound S) (four_point_height_bound T) := by
  rw [StrictMeasuredSystem.rel_eq_rel_lift, ← up_embed_eq_lift, ← up_embed_eq_lift, rel_up]

theorem embed_restrict_of_between {S : M.toSubmoduleModel.Sub ι} (h₁ : B.pow ι ≤ S) (h₂ : S ≤ A.pow ι) : four_point_height_bound (joinAt h hfin ι S) = S :=
  (up ι).symm_apply_eq.2 <| (StrictMeasuredSystem.lift_project _).trans <| by
    rw [← up_pow_eq_replicate, ← up_pow_eq_replicate, ← OrderIso.map_inf, ← OrderIso.map_sup, inf_eq_left.2 h₂, sup_eq_left.2 h₁]
theorem restrict_embed (T : (M.exists_lattice_matrix_factorization A B h hfin).Sub ι) : joinAt h hfin ι (four_point_height_bound T) = T :=
  submodule_embedding_injective (embed_restrict_of_between (lower_pow_le_interval_lift T) (interval_lift_le_upper_pow T))
theorem restrict_eq_of_embed_eq {S : M.toSubmoduleModel.Sub ι} {T : (M.exists_lattice_matrix_factorization A B h hfin).Sub ι} (e : four_point_height_bound T = S) : joinAt h hfin ι S = T :=
  e ▸ restrict_embed T

end AuxiliaryTheory.PlanarValuation.NormRealization
