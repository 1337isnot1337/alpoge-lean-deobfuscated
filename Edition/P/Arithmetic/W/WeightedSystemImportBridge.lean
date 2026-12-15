/- Reading edition
Converts a weighted equation system into the imported system format and shows that having
independent regular powers is equivalent in both formulations.
-/

import P.Arithmetic.L.LocalRingsOfAffineCharts
import P.Arithmetic.F.FinitenessOverFinitelyGeneratedFields

open ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.PluriformRegularity

variable {L K : Type} [Field L] [Field K] [Algebra L K] {X : ImportedModel L K}

def WeightedEquationSystem.toImported (Δ : WeightedEquationSystem X) : ImportedLogarithmicSpecialAck.WeightedEquationSystem X :=
  ⟨Δ.count, Δ.size, Δ.eqn, Δ.deg, Δ.level, Δ.weight, Δ.levelPos, Δ.homogeneous, Δ.proper⟩

theorem WeightedEquationSystem.has_independent_powers_iff (Δ : WeightedEquationSystem X) {p : ℕ} (m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) :
    Δ.HasIndependentRegularPowers m τ f ↔ Δ.toImported.HasIndependentRegularPowers m τ f := Iff.rfl

end ArithmeticCore.PluriformRegularity
