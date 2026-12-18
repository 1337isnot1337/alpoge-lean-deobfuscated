/- Reading edition
Combines congruence counting, projective descent and separating form constructions with a
model pair construction to prove the existence of models with bounds under the analytic
hypotheses.
-/

import P.SpecialSubvarieties.D.DoubleExponentialReductionChoice
import P.SpecialPoints.P.ProjectiveModelConstructionInputs
import P.SpecialPoints.H.HomogeneousQuotientsForAugmentedForms
import P.SpecialPoints.A.AugmentedCoordinateConeEquations
import P.SpecialPoints.M.ModelPairAutomorphismTransfer

set_option autoImplicit false
namespace ZilberPinkAssembly4
open PureShimuraBounds2 PureShimuraBounds2.J PureShimuraBounds2.ThetaEval FinitenessBranchBridge
theorem exists_model_with_bounds_of_pair (h : AnalyticNumberTheoryHypotheses.ExplicitZetaAndFrobeniusBounds) (p : ModelPairConstruction) : existsModelWithBounds :=
  have o := to_combined_input h
  CongruenceCountingBounds.fin ProjectiveModelDescent.cut2 (exists_reduction_with_double_exp_bound h (p (ThetaEval.everyAtom.separating_forms_exist o) (ThetaEval.everyAtom.hSizeNonneg o) (ThetaEval.everyAtom.bounded_polynomial_data o) (AugmentedCoordinateCones.hFlatRep (canonical_heights_finiteness o) (local_expansion_chart_bound o) (numerical_bounds2 o) ProjectiveImageBounds.shiftDerivation)
    (AugmentedFormQuotients.reg2 (projective_theta_image_invariance2 o) (degree_height_comparison o) (canonical_heights_finiteness o) EquivariantFiberConstruction.sym ProjectiveImageBounds.shiftDerivation) (ThetaEval.everyAtom.projective_model_of_coordinates o))) (basic_companion h)
end ZilberPinkAssembly4
