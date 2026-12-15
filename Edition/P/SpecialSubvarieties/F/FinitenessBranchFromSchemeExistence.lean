/- Reading edition
Combines four auxiliary conditions with the existence of a scheme to establish the
required intermediate statement in the finiteness branch.
-/

import P.PureShimura.A.AlgebraicCoordinateHeightMatching
import P.PureShimura.L.LocalApproximationFromFrames
import P.PureShimura.P.ProjectiveEmbeddingAlgebraicRatios

theorem PureShimura2.FiniteCoords.finiteness_step_of_nonempty_scheme (v : PureShimura2.FiniteCoords.Environment) (cn : PureShimura2.EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (hHeight14 : PureShimura2.H.ThetaRatioExponentialBounds) (hInertia6 : PureShimura2.F.InertiaFiniteness) (s : Nonempty PureShimura2.Scheme2) : PureShimura2.QuotientClosure :=
  PureShimura2.FiniteCoords.zero_dim_special_coding v (PureShimura2.FiniteCoords.Ingredients.frameworkReduction_holds v.lv v.fr v.ho) (PureShimura2.FiniteCoords.Encoding3.embed2 v cn hHeight14 hInertia6 s)
