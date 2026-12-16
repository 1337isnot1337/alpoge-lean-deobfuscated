/- Reading edition
For B ≤ A with M.rel A B ≠ ∞ over ℚ, embeds interval quotient subspaces injectively
into [B^ι, A^ι], preserving ⊓, ⊔, and M.rel, transforming matrix map by ⊔ B^κ and
comap by ⊓ A^ι, and giving a bijection with restriction onto [B^ι, A^ι].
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

def embedSubquotient (T : (M.subquotientModel A B h hfin).Sub ι) : M.toSubmoduleModel.Sub ι := (up ι).symm (StrictMeasuredSystem.lift T)

def restrict (h : B ≤ A) (hfin : M.rel A B ≠ ∞) (ι : Type) [Fintype ι] : M.toSubmoduleModel.Sub ι →o (M.subquotientModel A B h hfin).Sub ι where
  toFun S := StrictMeasuredSystem.projectToSubquotient h hfin (up ι S)
  monotone' _ _ l := StrictMeasuredSystem.project_mono ((up ι).monotone l)

theorem up_embed_eq_lift (T : (M.subquotientModel A B h hfin).Sub ι) : up ι (embedSubquotient T) = StrictMeasuredSystem.lift T := (up ι).apply_symm_apply _
theorem submodule_embedding_injective : Function.Injective (embedSubquotient : (M.subquotientModel A B h hfin).Sub ι → M.toSubmoduleModel.Sub ι) :=
  (up ι).symm.injective.comp StrictMeasuredSystem.lift_injective2
theorem embed_inf (S T : (M.subquotientModel A B h hfin).Sub ι) : embedSubquotient (S ⊓ T) = embedSubquotient S ⊓ embedSubquotient T :=
  (congrArg (up ι).symm (StrictMeasuredSystem.lift_inf3 S T)).trans ((up ι).symm.map_inf _ _)
theorem embed_sup (S T : (M.subquotientModel A B h hfin).Sub ι) : embedSubquotient (S ⊔ T) = embedSubquotient S ⊔ embedSubquotient T :=
  (congrArg (up ι).symm (StrictMeasuredSystem.lift_sup2 S T)).trans ((up ι).symm.map_sup _ _)
theorem embed_top : embedSubquotient (⊤ : (M.subquotientModel A B h hfin).Sub ι) = A.pow ι :=
  (up ι).symm_apply_eq.2 (StrictMeasuredSystem.lift_top3.trans (up_pow_eq_replicate A).symm)
theorem embed_bot : embedSubquotient (⊥ : (M.subquotientModel A B h hfin).Sub ι) = B.pow ι :=
  (up ι).symm_apply_eq.2 (StrictMeasuredSystem.lift_bot2.trans (up_pow_eq_replicate B).symm)
theorem interval_lift_map (t : Matrix κ ι ℚ) (S : (M.subquotientModel A B h hfin).Sub ι) :
    embedSubquotient (S.map t : (M.subquotientModel A B h hfin).Sub κ) = (embedSubquotient S).map t ⊔ B.pow κ :=
  (up κ).symm_apply_eq.2 <| (StrictMeasuredSystem.lift_map2 t S).trans <| by rw [OrderIso.map_sup, up_map, up_pow_eq_replicate, up_embed_eq_lift]
theorem interval_lift_comap (t : Matrix κ ι ℚ) (S : (M.subquotientModel A B h hfin).Sub κ) :
    embedSubquotient (S.comap2 t : (M.subquotientModel A B h hfin).Sub ι) = (embedSubquotient S).comap2 t ⊓ A.pow ι :=
  (up ι).symm_apply_eq.2 <| (StrictMeasuredSystem.lift_comap t S).trans <| by rw [OrderIso.map_inf, up_comap, up_pow_eq_replicate, up_embed_eq_lift]
theorem lower_pow_le_interval_lift (T : (M.subquotientModel A B h hfin).Sub ι) : B.pow ι ≤ embedSubquotient T :=
  embed_bot.ge.trans ((up ι).symm.monotone (StrictMeasuredSystem.lift_le_lift_iff.2 bot_le))
theorem interval_lift_le_upper_pow (T : (M.subquotientModel A B h hfin).Sub ι) : embedSubquotient T ≤ A.pow ι :=
  ((up ι).symm.monotone (StrictMeasuredSystem.lift_le_lift_iff.2 le_top)).trans embed_top.le
theorem rel_eq_rel_embed (S T : (M.subquotientModel A B h hfin).Sub ι) : (M.subquotientModel A B h hfin).rel S T = M.rel (embedSubquotient S) (embedSubquotient T) := by
  rw [StrictMeasuredSystem.rel_eq_rel_lift, ← up_embed_eq_lift, ← up_embed_eq_lift, rel_up]

theorem embed_restrict_of_between {S : M.toSubmoduleModel.Sub ι} (h₁ : B.pow ι ≤ S) (h₂ : S ≤ A.pow ι) : embedSubquotient (restrict h hfin ι S) = S :=
  (up ι).symm_apply_eq.2 <| (StrictMeasuredSystem.lift_project _).trans <| by
    rw [← up_pow_eq_replicate, ← up_pow_eq_replicate, ← OrderIso.map_inf, ← OrderIso.map_sup, inf_eq_left.2 h₂, sup_eq_left.2 h₁]
theorem restrict_embed (T : (M.subquotientModel A B h hfin).Sub ι) : restrict h hfin ι (embedSubquotient T) = T :=
  submodule_embedding_injective (embed_restrict_of_between (lower_pow_le_interval_lift T) (interval_lift_le_upper_pow T))
theorem restrict_eq_of_embed_eq {S : M.toSubmoduleModel.Sub ι} {T : (M.subquotientModel A B h hfin).Sub ι} (e : embedSubquotient T = S) : restrict h hfin ι S = T :=
  e ▸ restrict_embed T

end AuxiliaryTheory.PlanarValuation.NormRealization
