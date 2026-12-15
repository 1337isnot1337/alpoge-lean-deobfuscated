/- Reading edition
Combines function field, weighted tensor, global section, theta relation, dimension and
curve lift inputs to establish the height alternative statement for the adjoint separation
argument.
-/

import P.MixedShimura.T.TowerParameterAssembly
import P.SpecialSubvarieties.C.ConjugateCountAndSpanSizeBounds

set_option autoImplicit false
namespace MixedShimura2.Special2
theorem adjoint_separation_assembly (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (b : factorization3) (wt : WeightedTensor) (h0 : GlobalSections2) (hgZero2 : ZilberPink3.UniformThetaBoundsAndRelations) (al : dimensionFormula 8) (hLevelEight : nonconstantCurveLift 8) :
    ZilberPink3.HeightAlternativeFromEstimates :=
  main_assembly_from_count_and_size G l b.hThetaSum wt h0 (fun g M lv => ⟨_, _, (hgZero2 g M (lv.mono (by norm_num) le_rfl)).good⟩) al hLevelEight (conjugate_count_bound_holds G l b hgZero2) (size_bound_sup_closure_holds l)
end MixedShimura2.Special2
