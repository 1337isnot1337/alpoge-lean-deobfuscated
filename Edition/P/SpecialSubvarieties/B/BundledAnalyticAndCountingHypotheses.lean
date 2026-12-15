/- Reading edition
Defines a propositional structure bundling eight external hypotheses, including base,
algebraicity, analytic-arc, and counting assumptions used as inputs to a larger argument.
-/

import P.PureShimura.W.WeaklySpecialStrataAndDefect
import P.PureShimura.Z.ZilberPinkReductionInputs

set_option autoImplicit false
namespace CoreInputs2

structure OrthogonalToBoth : Prop where
  interp : PureShimura2.WellDefinednessStatements
  st : PureShimura2.ProjectiveTransfer
  relfinrank_bounds_of_orbit_card : PureShimura2.AdaptedValuationEstimates
  alg : PureShimura2.ThetaAlgebraicityFromTorsion
  base : PureShimura2.ThetaBaseExistence
  as : PureShimura2.AnalyticUniformization
  finitenessCount : PureShimura2.PrimeFiltrationFamily
  count : PureShimura2.CountingImpliesAnalyticArc

end CoreInputs2
