/- Reading edition
Packages the cone space, group action, height functional, truncation map, and place
comparisons of a level witness into a concrete instance of the abstract model structure.
-/

module

public import P.Auxiliary.P.PlacePairingSuperadditivityAndLimits
public import P.Auxiliary.T.TaggedCombinationConstruction

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

open MetricCone
namespace FinitePlace2
variable {R : GrowthScale} (S : FinitePlace2 R)
@[reducible] def exists_geometric_base_change : HeightModel R where
  X := S.X
  smul_box2 g x y := Subtype.ext (S.renameCone_box g x.1 y.1)
  smul_comm2 g t x := Subtype.ext (S.renameCone_smul g t x.1)
  inner_smul_smul2 g x y := S.gram_renameCone g x.1 y.1
  D := S.D
  D_nonneg := S.D_nonneg
  D_smul_translate := S.D_smul_translate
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
  growth := S.growth
  K := S.K
  exists_comb_eq_combination := S.exists_comb_eq_combination
  combination_comp_embedding := S.combination_comp_embedding
  smul_combination := S.smul_combination
  combination_congr_of_equiv := S.combination_congr_of_equiv
  combination_update_elementary := S.combination_update_elementary
  height_combination_single_le := S.height_combination_single_le
  B 𝔭 := (S.stageFactor 𝔭).B
  ν 𝔭 := (S.stageFactor 𝔭).ν
  busemannSlope 𝔭 := (S.stageFactor 𝔭).busemannSlope
  actOn _ g x h := (S.additionLawsExistIff h).actOn g x
  dist_le3 _ x y h := (S.additionLawsExistIff h).dist_le3 x y
  busemann _ x h := (S.additionLawsExistIff h).busemann x
  busemann_regular _ x h := (S.additionLawsExistIff h).busemann_regular x
  pairing_base _ x h := (S.additionLawsExistIff h).pairing_base x
  busemann_smul_shift _ t x p h := (S.additionLawsExistIff h).busemann_smul_shift t x p
  pairing3 _ g x p h := (S.additionLawsExistIff h).pairing3 g x p
  abs_pairing_sub_le_of_volume_zero _ x y p q h := (S.additionLawsExistIff h).abs_pairing_sub_le_of_volume_zero x y p q
  inner_le_pairing_proj _ x z h := (S.additionLawsExistIff h).inner_le_pairing_proj x z
  dist_sq_le _ x p h := (S.additionLawsExistIff h).dist_sq_le x p
  col := S.neg_D_add_sum_pairing_superadd
  dist_prod_place_map_le := S.dist_prod_place_map_le
end FinitePlace2

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
