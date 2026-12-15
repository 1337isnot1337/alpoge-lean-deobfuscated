/- Reading edition
Defines the proposition that a rank zero family over the integers has an open set with
unit denominator and minor and points over every field.
-/

module
public import P.AbelianHeights.S.SmoothChartsToLogChartPatches

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.LogChartPatching

def trivialFamilyExists : Prop :=
  ∃ (F : ScaledDerivationSetup ℤ (RatFunc ℚ) 0) (i : F.Open) (E : Fin 0 → F.Target5),
    F.den i * F.minor E = 1 ∧ ∀ (k : Type) [Field k], Nonempty (F.GradedReduction2 k)

def trivialFamilyReduction : Prop := AlgebraicTools.EventualCechLiftOfFlat → trivialFamilyExists

end ArithmeticCore.AbelianHeights2.LogChartPatching
