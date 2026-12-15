/- Reading edition
Defines an explicit bound (K 9 + 1)^14 and the property that adjacent powerful and
cube-full integers are bounded by a given number.
-/

module
public import P.Arithmetic.I.IndexedArithmeticInequalityFamilies
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

open StatementData ArithmeticResults

def powerfulNeighborBound (K : ℕ → ℕ) : ℕ := (K 9 + 1) ^ 14

def PowerfulCubeFullNeighborBound (B : ℕ) : Prop :=
  ∀ n m : ℕ, IsPowerful2 n → IsKFull 3 m → (m = n + 1 ∨ n = m + 1) → n ≤ B

def AdjacentPowerfulCubefullBound : Prop :=
  ∀ K : ℕ, WeightedFullTripleInequalityAt (1 / 10) K → PowerfulCubeFullNeighborBound ((K + 1) ^ 14)

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
