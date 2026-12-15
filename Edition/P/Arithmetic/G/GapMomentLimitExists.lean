/- Reading edition
Defines the property that each squarefree gap moment average converges to a limit with an
explicit rate controlled by a computable modulus.
-/

module
public import P.Arithmetic.S.SquarefreeSieveGapConstants

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

open Filter Topology

def GapMomentLimitExists (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a : ℕ) (A : ℝ), 0 < A → A ≤ a → ∃ L : ℝ, Tendsto (squarefreeGapMoment A) atTop (𝓝 L) ∧
    ∀ j N : ℕ, gapMomentConstant c a j ≤ N → |squarefreeGapMoment A N - L| ≤ 1 / ((j : ℝ) + 1)

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
