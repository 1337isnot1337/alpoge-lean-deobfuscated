/- Reading edition
Combines curve hypotheses, rational place facts, point prerequisites and frame facts
through a chain of reduction lemmas to prove the core inequality statement.
-/

import P.SurfaceInequalities.C.CoreStatementAssembly
import P.SurfaceInequalities.C.CoreInequalityAssembly
import P.SurfaceInequalities.P.PlaceOrderValuationBounds
import P.SurfaceInequalities.E.EntropyToObstructionReduction
import P.SurfaceInequalities.B.BoundedBadLocusReduction
import P.SurfaceInequalities.W.WeightedFinitePlaceSum
import P.SurfaceInequalities.B.BranchDataFromPlaceFacts

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

theorem core_of_inputs : ValuedFunctionFields.FunctionFieldInputs → PlaceProperties → PointPrerequisites → FrameFacts → Core :=
  core_of_reductions branch_data_of_place_facts valuation_bound_assembly_holds entropy_to_obstruction_reduction_holds bounded_bad_locus_reduction weighted_finite_place_sum_bound core_reduction

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
