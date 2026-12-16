/- Reading edition
Derives the chart derivation reduction from residue derivation data, records uniform plane
presentation bounds, and combines weighted copy family properties with ingredients to
obtain the scheme inputs and final consequences.
-/

import P.Arithmetic.M.MainExplicitInequalitiesAssembly
import P.Curves.S.ShafarevichFinalCorollaries
import P.Curves.H.HigherGenusBoundsFromSmallModels
import P.Curves.W.WeightedCopyIngredientAssembly
import P.Arithmetic.L.LogDifferentialDependenceConclusion
import P.SurfaceInequalities.B.BoundedPolynomialDerivationCriteria
import P.SurfaceInequalities.G.GaussValuationAndHeightInputAssembly
import P.SurfaceInequalities.S.SchemeLogChartInputs

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Inputs

open SmoothCurveData

theorem chart_derivation_reduction2 : ChartDerivationReduction := chart_derivation_reduction TangentBounds.explicit_inequalities_hold.2.1

theorem hLocalNames (g : ℕ) (h : 2 ≤ g) : UniformPlanePresentationBound g := importedSmallModelProof.hLocalNames h

theorem scheme_inputs_hold : Scheme.SchemeInputs :=
  have a := all_ingredients.second_effective_companion (curve_construction_steps.before curve_prerequisites_assembly)
  have b := WeightedCopyFamily.weighted_copy_family_properties curve_geometry_inputs a MilnorWood2.ArithmeticModel.height_base_change
  have s := WeightedCopyFamily.slope_one_ingredients
  ⟨a.words', a.cocycle2, a.sections', a.hChartInput2, a.hChartReduction, a.hKernelInput, b.baseChange7, b.basicInput,
    curve_geometry_inputs.gamma9 a b.exists_local_sheets_of_covering, b.powers, b.local_parameter_exists, a.hExtension12, a.hGeneratorData2, a.hNormalize4,
    a.hSecondCompanion2, a.hFieldAux14, s.torsion_bound b, s.formal_group b, s.height_upper b (s.base_change2 b), s.canonical_height b⟩

theorem final_consequence : CurveArithmeticPrerequisites ∧ WeightedCopyFamily.JacobianDerivationExists ∧ WeightedCopyFamily.IndependentDerivationsAtDualisingZero ∧ WeightedCopyFamily.BoundedLinearSystemSolution ∧ WeightedCopyFamily.SmoothLocusOfJacobianDerivation :=
  have a := curve_construction_steps.before curve_prerequisites_assembly
  have b := WeightedCopyFamily.weighted_copy_family_properties curve_geometry_inputs (all_ingredients.second_effective_companion a) MilnorWood2.ArithmeticModel.height_base_change
  have s := WeightedCopyFamily.slope_one_ingredients
  ⟨a, s.base_change2 b, s.torsion_bound b, s.formal_group b, s.height_lower b⟩

theorem change : CurveBaseChangeProperties2 := curve_base_change_properties

end ArithmeticCore.BogomolovMiyaokaYauTheory.Inputs
