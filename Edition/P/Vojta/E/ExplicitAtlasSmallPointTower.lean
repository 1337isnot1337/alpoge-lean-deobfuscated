/- Reading edition
Defines a tower of height five with a polynomial argument and uses it as the common bound
in two statements including a small point estimate.
-/

module
public import P.Arithmetic.A.AtlasHeightInequalities
public import P.AdditionalResults.E.ExplicitAbcTowerBounds

@[expose] public section

namespace ArithmeticCore.V.AtlasAssembly
open ArithmeticCore.Complete2

def atlasSmallPointTowerBound (b : ℕ) : ℕ := StatementData.expTower 5 (10 ^ 16 * (b + 1) ^ 5)

def positivity_explicit2 : Prop := SharpAtlasInequality atlasSmallPointTowerBound ∧ AtlasCoordinateBound atlasSmallPointTowerBound

end ArithmeticCore.V.AtlasAssembly
