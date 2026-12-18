/- Reading edition
States that the growth function class is closed under the fourfold jump operation
dominating the original, and that the summed height bound statement transfers from a
growth function to any pointwise larger one. Three further definitions are aliases for
statements stated elsewhere.
-/

module
public import P.Vojta.E.ExplicitCountingBoundsPart2

@[expose] public section

namespace ArithmeticCore.V.Bounded2.ExplicitInequalities2

open StatementData NumberField Height Module ArithmeticCore.V.Vojta

def JumpGrowthClosure : Prop :=
  GrowthClosureProperties → ∀ G : ℕ → ℕ, Good G → Good (fourfoldJump G) ∧ ∀ b, G b ≤ fourfoldJump G b

def SumBoundMonotone : Prop :=
  ∀ G H : ℕ → ℕ, (∀ b, G b ≤ H b) → PeriodHeightTruncatedCountBound G (growthValue G) → PeriodHeightTruncatedCountBound H (growthValue H)

def ImplicitDerivativeHeightFromQuotient : Prop := Lang2.ImplicitDerivativeHeightFromQuotient

def CoordinateHeightReduction2 : Prop := Lang2.CoordinateHeightReduction2

def SpecializationHeightFromSections : Prop := Lang2.SpecializationHeightFromSections

end ArithmeticCore.V.Bounded2.ExplicitInequalities2
