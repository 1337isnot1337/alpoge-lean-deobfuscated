/- Reading edition
Defines the statement that the iterated exponential tower function is computable as a
function of two natural numbers.
-/

module
public import P.AdditionalResults.E.ExplicitAbcTowerBounds

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

def TowerComputable : Prop := Computable₂ StatementData.expTower

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
