/- Reading edition
Defines a scale condition asserting that each point and bounded integer vector satisfying
an operator model admits curve specialization data for geometric point stabilizers.
-/

import P.SpecialPoints.F.FieldResultBoundStatements
import P.PureShimura.H.HeckeStabilizerDegreeBoundStatements

set_option autoImplicit false
namespace PureShimuraBounds2.ValuationMatrixBounds
open PureShimura2
def uniformPointStabilizerBound (F : ℕ → ℕ) := forAllPeriodPoints F fun D R b => ∀ x ∈ D.X, ∀ a : Vec2 D.n ℤ, LinearGroup.IsKilledByAd D x (matrixCentralizer a) → (∀ i, |a i| ≤ R) → ∃ G q m, GeometricPointStabilizers.PolynomialCertificate D a b G q m
end PureShimuraBounds2.ValuationMatrixBounds
