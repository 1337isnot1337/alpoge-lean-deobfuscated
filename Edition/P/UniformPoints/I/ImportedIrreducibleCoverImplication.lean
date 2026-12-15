/- Reading edition
Defines the implication from an imported hypothesis to uniform bounds on the number and
defining complexity of irreducible pieces covering an algebraic set.
-/

import P.UniformPoints.U.UniformFieldBoundStatements
import P.AdditionalResults.B.BoundedPolynomialAndFieldStatements
import P.AdditionalResults.A.AckermannBoundsForGrowthHierarchy

set_option autoImplicit false
namespace UniformPoints2.W
def IrreducibleCoverFromFramework : Prop := ImportedFramework.fiberIdealAndSubspaceBounds → HolomorphicCoordinateHeightComparison
end UniformPoints2.W
