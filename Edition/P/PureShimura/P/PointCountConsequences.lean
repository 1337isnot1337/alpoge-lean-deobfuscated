/- Reading edition
Instantiates the bundled point count hypotheses to obtain the permutation expansion, local
approximation, and equivariant matrix form statements.
-/

import P.PureShimura.P.PoincareSeriesLocalApproximation
import P.PureShimura.P.PoincareSeriesConvergence
import P.PureShimura.P.PeakingSeriesAndChartCoverHypotheses

set_option autoImplicit false
namespace PureShimura2.EntrywiseAnalyticAt.P
variable (cn : ProjectiveThetaImageInvariance) (ch : N.BoundedFrobeniusPrime) (idealUnit : N.domainAutomorphismProperties) (hc : Lie.Comparison2) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (lv : F.CanonicalHeights2)
include cn ch idealUnit hc height_bound_of_offdiag lv
theorem permutation_expansion_holds : HasPermutationExpansion := compatibility_holds ⟨cn, ch, idealUnit, hc, height_bound_of_offdiag, lv⟩
theorem local_approx_holds : FinitelyGeneratedOfDegree2.PeakingApproximationHypothesis := exists_local_poincare_approx ⟨cn, ch, idealUnit, hc, height_bound_of_offdiag, lv⟩
theorem equivariant_matrix_form_of_hyps : existsEquivariantMatrixForm := equivariant_matrix_form_holds ⟨cn, ch, idealUnit, hc, height_bound_of_offdiag, lv⟩
end PureShimura2.EntrywiseAnalyticAt.P
