/- Reading edition
Composes the proved step lemmas into a single implication from the curve, degree,
transport, model and growth hypotheses to the final positivity statement.
-/

import P.Arithmetic.H.HeightTheoremFinalAssembly
import P.Arithmetic.L.LaurentExpansionAxiomsProof
import P.Arithmetic.D.DerivationLiftProof
import P.Arithmetic.D.DerivationPoleBoundsProof
import P.Arithmetic.M.MeanResidueConstruction
import P.Arithmetic.P.PowerSeriesReductionGenerator
import P.Arithmetic.N.NodalCubicSectionGluing
import P.Arithmetic.R.ReductionSectionExistence
import P.Arithmetic.O.OrthonormalSpanAndLineFacts
import P.Arithmetic.G.GaloisOrthonormalFiniteness
import P.Arithmetic.D.DepthExponentLowerBound
import P.Arithmetic.U.UniformizerOrderFiltration
import P.Arithmetic.H.HeightIterationStepProofPart2
import P.Arithmetic.Q.QuadraticHeightGapBound
import P.Arithmetic.G.GradedFlagGrowthInduction
import P.Arithmetic.M.MultiplicationShiftOfSections
import P.Arithmetic.G.GlobalVolumeInequality
import P.Arithmetic.P.PluricanonicalDimensionCount
import P.Arithmetic.C.CombinedHeightBoundProof
import P.Arithmetic.P.PowerBoundAssemblyProof
import P.Arithmetic.R.RecurrenceThresholdProof

namespace ArithmeticCore.ValuedFunctionFields.Height

theorem done : FunctionFieldInputs → NormMeanDegreeAxioms → ModelProperties → Approximation3 → MainResults → SplitModelsExist → DeltaQuadraticGrowth → HeightGrowthBounds :=
  positivity_of_inputs Conjugation.laurent_expansion_axioms_hold Conjugation.derivation_lift_axioms Conjugation.derivation_pole_bounds Conjugation.mean_residue_existence local_jet_norm_bound nodal_section_gluing_holds reduction_section_holds generic_line_facts_of_axioms
    galois_orthonormal_step_holds depth_exponent_lower_holds vanishing_order_step_holds point_height_increment_bound quadratic_height_bound_holds height_bound_of_sum_estimates multiplication_shift_holds height_estimate_of_divisor_bound height_bound_of_local_estimates3 combined_height_bound_holds power_bound_step_holds
    positivity_of_height_bounds

end ArithmeticCore.ValuedFunctionFields.Height
