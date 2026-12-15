/- Reading edition
Establishes the existence of proper integral models over ℚ admitting affine charts for
nonzero projective ratio subrings, together with chart refinement and compatible morphisms
induced by field embeddings.
-/

import P.Arithmetic.P.ProjectiveModelsFromCoordinates
import P.Arithmetic.M.ModelMorphismExistence

namespace ArithmeticCore.Pipeline
open VarietyModels

set_option linter.unusedVariables false in
theorem variety_chart_and_morphism_existence (h : HypFiniteAtlas) : VarietyChartAndMorphismExistence := by
  intro F _ _
  refine ⟨fun ι _ ρ hρ => ?_, fun M => ⟨fun U A hU h hA h0 => exists_chart_adjoin_inv M hU hA h0, fun F' _ i M' h => ?_⟩⟩
  · obtain ⟨M, U, hU⟩ := exists_projective_model_charts ρ hρ
    refine ⟨M, U, hU, fun y => ?_⟩
    obtain ⟨W, hW⟩ := exists_valuation_with_center M y
    exact ⟨W, hW.1, fun j hj hA => hW.mem_hom_iff_intertwines (hU j hj) hA⟩
  · obtain ⟨π, hπ, e⟩ := exists_compatible_morphism M i M' h
    exact ⟨π, hπ, fun y => (stalk_compat_iff_comp_eq M i M' π y).2 e⟩

end ArithmeticCore.Pipeline
