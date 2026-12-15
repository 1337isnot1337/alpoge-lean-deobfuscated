/- Reading edition
Starting from block data, this builds the ground structure and local ring existence step
by step. It then derives the existence of weighted copy families, Gaussian ray models,
comparable coordinates, the mean axioms and hypersurface primality.
-/

import P.Arithmetic.M.MainTheoremBlockAssembly
import P.Arithmetic.F.FrameToCurveAssembly
import P.Arithmetic.T.TraceApproximationAssembly
import P.Arithmetic.P.PushforwardSectionLiftAssembly
import P.Arithmetic.W.WeightedFamilyAdaptedProof

namespace ArithmeticCore.ValuedFunctionFields.Assembly6

theorem done (h : PermutationEigenspaceBound) : ExistsWeightedCopyFamily ∧ ExistsGaussianRayModel ∧ DimensionFormula2 ∧ NormMeanDegreeAxioms ∧ Approximation3 :=
  have c := h.saturated_of_lift_base
  have a := h.degreeSub c
  have G : GlobalGeometryInputs := ⟨c, a, h.ground c a⟩
  have K := h.loc G
  have W := (h.forms2 G K).1
  have m := (h.construct G K W).1
  have r := h.geometric_results
  ⟨frame_lifts_to_curve a, curve_witness_from_frame (frame_lifts_to_curve a) r.stability_of_bounds r.connected,
    norm_comparable_coordinates_holds c a m W.forms2 W.kernel2 r.elimination4 r.stability_of_bounds r.extension10 (pushforward_section_lift_holds c m W.forms2 W.kernel2 r.connected)
      (weighted_family_adapted_holds G K (h.nodal G K W m).2), a, W.forms2⟩

end ArithmeticCore.ValuedFunctionFields.Assembly6
