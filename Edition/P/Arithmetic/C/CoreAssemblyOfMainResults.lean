/- Reading edition
Combines previously established block data, grid extension and pairing results to assemble
the bounded slope input and the final pointed statements, including the genus inequality
and strict pairing gap estimates.
-/

import P.Arithmetic.M.MainTheoremBlockAssembly
import P.Arithmetic.C.CoreHypothesesConstruction
import P.Arithmetic.M.MainComponentAssembly
import P.Arithmetic.I.IngredientAssemblyFinal
import P.Arithmetic.F.FinalAssemblyGroundToLocalRing
import P.Arithmetic.S.StatementsAssembly
import P.Arithmetic.F.FinalDependencyAssembly
import P.Arithmetic.L.LocalConcentrationTopLevelChain
import P.Arithmetic.H.HeightChainComposition
import P.Arithmetic.M.MainResultAssemblyChain
import P.Arithmetic.A.AssumedInputsCompletion
import P.Arithmetic.C.CoreAssembly
import P.Arithmetic.M.MainTheoremAssembly
import P.Arithmetic.C.CurveFieldFinalTheorem
import P.Arithmetic.V.VariantsMainAssembly

namespace ArithmeticCore.ValuedFunctionFields

theorem block_data : PermutationEigenspaceBound :=
  ⟨core_hypotheses_hold, assemble_main_structure, fun c a => (GluingAndGenusBound.done c a).2.2, LocalData.done, Statements3.done, SemistableReduction2.done,
    fun G _ _ _ => ⟨(GluingAndGenusBound.done G.saturated_of_lift_base G.degreeSub).2.1, (GluingAndGenusBound.done G.saturated_of_lift_base G.degreeSub).1⟩, Conjugation.done, Height.done,
    riemannRoch.done, CurveAutomorphisms.done, Pair.done, curve2.done⟩

theorem geometric_results : GeometricResults := block_data.geometric_results

open curve2 in
theorem point_bound_inputs : Slope3.GaloisBasis :=
  have c := core_hypotheses_hold
  have p := geometric_results.pairing
  have a := base_change_properties c
  have e : ScalarExtensionPackage := ⟨a, frame_index_compatible c a, expansion_transfer_fact c a (frame_index_compatible c a), derivation_descent_step_holds c derivation_extension_criterion a⟩
  ⟨c, p, derivation_extension_criterion, curve_base_change_reduction c, e, finite_field_model_exists c, moduli_field_invariance_holds e, bounded_block_shear c exists_exponential_series, pairing_nondegeneracy_holds c p, trivial_automorphism_step_holds c p,
    valuation_domination_step_holds (base_extension_range_unique c derivation_extension_criterion e) (finite_field_model_exists c), tower_extension_fact_holds⟩

theorem point_bounds_and_generic_curve_descent : Slope3.GenusFrameDegreeBound ∧ Slope3.GenusBoundedByGoodFamilyDegree ∧ Slope3.GoodFamilyLowDegreeGenerator ∧ GenericCurveDescent := Slope3.done point_bound_inputs geometric_results.bound

end ArithmeticCore.ValuedFunctionFields
