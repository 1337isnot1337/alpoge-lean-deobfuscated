/- Reading edition
Proves `combined_consequences` and `conductor_consequence` by composing imported theorems.
`combined_consequences` applies `radical_reduction_of_pair` to `exists_radical_height_reduction` and `combined_of_radical_height_reduction`.
`conductor_consequence` applies `non_density_of_hypersurface_inputs` to `extension_of_homogeneous_points`, `prime_of_smooth_homogeneous`, `exists_prime_hypersurface_model`, `coordinate_div_last_partial_is_log_form`, and `non_density_from_hypersurface_model`.
No new definitions are given. The imported results are assumed, not proved here.
-/

module
public import P.Vojta.H.HeightToPairAndSharpBoundSteps
public import P.Vojta.T.ThreePointLineRadicalHeightReduction
public import P.Vojta.C.ConsequencesOfRadicalHeightReduction
public import P.Vojta.H.HomogeneousPointExtension
public import P.Vojta.P.PrimalityOfSmoothHomogeneousPolynomials
public import P.Vojta.H.HypersurfaceModelConstruction
public import P.Vojta.S.SmoothHypersurfaceLogForms
public import P.Vojta.H.HypersurfaceNonDensityViaLogForms

@[expose] public section

namespace ArithmeticCore.V.importedCharts

theorem combined_consequences : CombinedConsequences :=
    radical_reduction_of_pair exists_radical_height_reduction combined_of_radical_height_reduction

theorem conductor_consequence : ConductorConsequence :=
  non_density_of_hypersurface_inputs extension_of_homogeneous_points prime_of_smooth_homogeneous
      exists_prime_hypersurface_model coordinate_div_last_partial_is_log_form non_density_from_hypersurface_model

end ArithmeticCore.V.importedCharts
