/- Reading edition
Defines eventual uniqueness of ordered natural number pairs with equal sums of two high
powers and formulates its reduction to general power sum rigidity.
-/

module
public import P.Arithmetic.S.SquarefreeGapAndPrimePowerFunctions
public import P.Consequences.N.NTermAbcApplications

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances

open StatementData ArithmeticResults

def EventualTwoPowerSumUniqueness : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ a b a' b' : ℕ, a ≤ b → a' ≤ b' →
    a ^ N + b ^ N = a' ^ N + b' ^ N → a = a' ∧ b = b'

def RigidityToTwoPowerSumUniqueness : Prop := EqualPowerSumsRigidity → EventualTwoPowerSumUniqueness

end ArithmeticCore.ExplicitTowerInstances
