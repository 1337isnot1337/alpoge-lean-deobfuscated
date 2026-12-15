/- Reading edition
Assembles the proved stage lemmas into the tangent minor bound and then into the explicit
tower-type height bounds for hypersurfaces, specialised polynomials and unit equations.
-/

import P.Arithmetic.P.PointBoundInputBundlesPart2
import P.Arithmetic.S.SpecialisedGeneratorAssemblyPart2
import P.Arithmetic.K.KernelGeneratorAssemblyPart2
import P.Arithmetic.A.AuxiliaryAlternativeAssemblyPart2
import P.Arithmetic.G.GenericPolynomialEliminationStepPart2
import P.Arithmetic.Z.ZeroStageCoordinateHeightBoundPart2
import P.Arithmetic.I.InitialTangentSystemConstructionPart2
import P.Arithmetic.S.SuccessiveProductWeightStepPart2
import P.Arithmetic.I.IteratedDescentToExceptionalSetPart2
import P.Arithmetic.P.ProjectiveLevelReductionByMinorsPart2
import P.Arithmetic.T.TranslatedNonvanishingSystemExtensionPart2
import P.Arithmetic.F.FrameTowerBoundAssemblyPart2
import P.Arithmetic.Q.QuotientMinorReductionPart2
import P.Arithmetic.H.HypersurfaceGradientHeightReductionPart2
import P.Arithmetic.H.HypersurfaceTowerBoundAssemblyPart2
import P.Arithmetic.P.PairMinorBoundForDerivationsPart2
import P.Arithmetic.S.SpecialisedPolynomialReductionProofPart2
import P.Arithmetic.U.UnitEquationHeightBoundProofPart2

namespace ArithmeticCore.PointBounds2

theorem explicit_tangent_and_radical_bounds : ExplicitTangentAndRadicalBounds :=
  main_theorem_of_frames
    ⟨specialised_generator_bounds_hold, kernel_alternative_holds, auxiliary_alternative_holds, elimination_step_holds, zero_stage_height_bound_holds, initial_system_exists, successive_product_step_holds,
      iterated_descent_exceptional, tangent_bound_from_det_bound_holds, nonvanishing_extension_holds, point_bounds_main⟩

theorem tower_bound_instances_hold : TowerBoundInstances :=
  tower_instances_of_inputs
    ⟨quotient_reduction_holds, gradient_reduction_holds, conductor_consequence_holds, pair_minor_bound_holds, specialised_polynomial_reduction_holds, explicit_unit_equation_statement_holds⟩ explicit_tangent_and_radical_bounds

end ArithmeticCore.PointBounds2
