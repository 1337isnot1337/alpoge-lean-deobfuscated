/- Reading edition
Defines iterates of a jump operator on an Ackermann function and formulates computable
Mordell bounds after twenty-two and twenty-three iterations.
-/

import P.GeometricBounds.P.PlaneCurveHeightStatements
import P.Vojta.E.EffectiveGrowthAndPolynomialPredicates

namespace ArithmeticCore.MilnorWood2

def nestedBound2 (n : ℕ) : ℕ → ℕ := V.Vojta.jump2^[n] fun b => ack (4 * b + 21) (b + 5)

def PointHeightDiagonal2 : Prop := Computable (nestedBound2 22) ∧
  ∀ s g : ℕ, 0 < g → g ≤ s → PointHeightAt2 g s (1 / (s + 1)) (nestedBound2 22 s)

def MordellThreeStepConeBound : Prop := Computable (nestedBound2 23) ∧
  ∀ s δ : ℕ, 3 ≤ δ → δ ≤ s → PlaneCurveHeightBound δ s (1 / (s + 1)) (nestedBound2 23 s)

end ArithmeticCore.MilnorWood2
