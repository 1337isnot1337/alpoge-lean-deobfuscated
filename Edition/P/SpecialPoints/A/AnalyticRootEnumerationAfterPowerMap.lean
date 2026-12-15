/- Reading edition
Derives an injective analytic enumeration of all distinct polynomial roots on a punctured
polydisc after raising each coordinate to the factorial of the degree.
-/

import P.SpecialPoints.A.AnalyticChartAndGrowthStatements
import P.SpecialPoints.A.AnalyticRootParametrization

set_option autoImplicit false
namespace PureShimuraBounds2.HeightSizeComparisons.IndexBound

theorem exists_bounded_base_rep : ExistsBoundedBaseRep := fun a _ _ _ P p hA hD => (exists_fourth_root_of_vanishing a P p hA hD).imp fun _ h =>
  ⟨fun w m => (h w m).1, fun w m => ⟨(h w m).2.1, Set.ext_iff.1 (h w m).2.2⟩⟩

end PureShimuraBounds2.HeightSizeComparisons.IndexBound
