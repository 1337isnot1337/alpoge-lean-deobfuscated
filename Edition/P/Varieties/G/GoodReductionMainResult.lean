/- Reading edition
Assembles all proved intermediate steps into the bundled step structure and combines it
with established input facts to conclude good reduction away from a finite set of places.
-/

import P.AdditionalResults.H.HomogeneousIdealExponentExistence
import P.Varieties.I.IntegralModelCompleteIntersection
import P.Varieties.S.SplitPrimeExistenceStep
import P.Varieties.C.ComplementVariableIndependence
import P.Varieties.B.BoundedTorsionExponentFromLci
import P.Varieties.F.FixedDegreeReductionStep
import P.AdditionalResults.P.PrimeIdealBaseChangeTransfer
import P.Varieties.P.PrimeReductionAssembly
import P.Varieties.S.SmoothPrimeHeightTransfer
import P.Varieties.M.MaximalLinearFormDivisibility
import P.Varieties.G.GoodReductionAwayFromFiniteSet
import P.Varieties.R.ReductionInputAssembly
import P.Varieties.L.LocalizedPrimeAtPointProof

namespace ProjectiveVarieties2.F

theorem good_reduction_steps_proved : GoodReductionSteps where
  exponent8 := exists_exponent_of_homogeneous_ideal
  baseData8 := integral_model_isLci
  split := localPrime_of_goodReduction
  auxData5 := complement_variables_independent
  combineData2 := bounded_torsion_exponent_of_lci
  prime_eq_saturation_of_bounded := fixed_degree_of_regularity_and_torsion
  primeMap := prime_map_of_prime_alg_closed_map
  connected := prime_reduction_of_split_and_degree
  transfer := heightTransfer_of_goodReduction
  maximal := integralNormalization_of_goodReduction
  natural := good_reduction_away_from_S_of_inputs

theorem good_reduction_main : GoodReductionAwayFromS :=
  good_reduction_of_steps ⟨to_combined_input, D.core_hypotheses.additionLawsExistIff, W.localized_prime_holds to_combined_input E.arithmetic_toolkit_holds.addClosure, D.reduction_inputs.proper D.core_hypotheses, D.reduction_inputs.summand D.core_hypotheses⟩
    good_reduction_steps_proved

end ProjectiveVarieties2.F
