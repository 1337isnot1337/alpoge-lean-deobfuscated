/- Reading edition
Combines the arithmetic hypotheses and adjoint stability criterion to express every
differential row through selected rows and normalized jet coefficients.
-/

import P.SpecialPoints.E.EffectiveChartAndFrameStatements
import P.SpecialPoints.A.AdjointStabilityAndJetRowExpansion

set_option autoImplicit false
namespace PureShimuraBounds2.C
open PureShimura2 PureShimura2.matrixSubring2
theorem jet_row_reconstruction_of_inputs (ch : N.BoundedFrobeniusPrime) (idealUnit : N.domainAutomorphismProperties) (lv : F.CanonicalHeights2) (aevalTower_aeval_scaled : DerivationFromBoundedRelations) (hInvariant17 : adjointStabilityOfLevelThree) : jetRowReconstruction :=
  fun D _ _ _ _ _ _ _ _ _ _ _ _ _ is ⟨f, _, _, e0, e1, le⟩ => U.row_eq_jet_combination ch idealUnit lv aevalTower_aeval_scaled (hInvariant17 D) is f e0 e1 le
end PureShimuraBounds2.C
