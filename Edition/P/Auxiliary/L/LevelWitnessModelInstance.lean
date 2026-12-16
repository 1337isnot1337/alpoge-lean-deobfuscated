/- Reading edition
Builds S.heightModel from local place data. For bounded pairwise coprime places, col
expresses superadditivity of the depth-weighted sum of Busemann slopes minus the height D.
-/

module

public import P.Auxiliary.P.PlacePairingSuperadditivityAndLimits
public import P.Auxiliary.T.TaggedCombinationConstruction

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.GrowthScaleModels

open MetricCone
namespace AdmissibleModelData
variable {R : GrowthScale} (S : AdmissibleModelData R)
@[reducible] def heightModel : HeightModel R where
  X := S.X
  smul_box2 g x y := Subtype.ext (S.renameCone_box g x.1 y.1)
  smul_comm2 g t x := Subtype.ext (S.renameCone_smul g t x.1)
  inner_smul_smul2 g x y := S.gram_renameCone g x.1 y.1
  D := S.D
  D_nonneg := S.D_nonneg
  D_smul := S.D_smul
  D_act_eq := S.D_act_eq
  lowerSemicontinuous_D := S.lowerSemicontinuous_D
  bdd := S.boundedStepPoints
  clip := S.truncate2
  clip_mem a x := S.truncate_mem_boundedStepSet a x.1 x.2
  D_truncate_le2 := S.D_truncate_le2
  norm_truncate_le := S.norm_truncate_le
  tendsto_truncate2 := S.tendsto_truncate2
  bdd_smul _ t _ h := boundedStepSet.smul h t
  κ := S.κ
  kappa_pos := S.kappa_pos
  K := S.K
  exists_comb_eq_combination := S.exists_comb_eq_combination
  combination_comp_embedding := S.combination_comp_embedding
  smul_combination := S.smul_combination
  combination_congr_of_equiv := S.combination_congr_of_equiv
  combination_update_elementary := S.combination_update_elementary
  height_combination_single_le := S.height_combination_single_le
  B 𝔭 := (S.coneAtPlace 𝔭).B
  ν 𝔭 := (S.coneAtPlace 𝔭).ν
  busemannSlope 𝔭 := (S.coneAtPlace 𝔭).busemannSlope
  lift_equivariant _ g x h := (S.coneAxioms_of_isAdmissiblePlace h).lift_equivariant g x
  dist_lift_le _ x y h := (S.coneAxioms_of_isAdmissiblePlace h).dist_lift_le x y
  dist_lift_base _ x h := (S.coneAxioms_of_isAdmissiblePlace h).dist_lift_base x
  geodesicConcave_busemann _ x h := (S.coneAxioms_of_isAdmissiblePlace h).geodesicConcave_busemann x
  busemann_base _ x h := (S.coneAxioms_of_isAdmissiblePlace h).busemann_base x
  busemann_smul _ t x p h := (S.coneAxioms_of_isAdmissiblePlace h).busemann_smul t x p
  busemann_invariant _ g x p h := (S.coneAxioms_of_isAdmissiblePlace h).busemann_invariant g x p
  busemannSlope_mixed_sub_le_dist_mul_dist _ x y p q h := (S.coneAxioms_of_isAdmissiblePlace h).busemann_four_point_le x y p q
  gramLe _ x z h := (S.coneAxioms_of_isAdmissiblePlace h).gramLe x z
  dist_sq_le _ x p h := (S.coneAxioms_of_isAdmissiblePlace h).dist_sq_le x p
  col := S.neg_D_add_sum_pairing_superadd
  dist_prod_place_map_le := S.dist_prod_place_map_le
end AdmissibleModelData

end AuxiliaryTheory.GrowthScaleModels
