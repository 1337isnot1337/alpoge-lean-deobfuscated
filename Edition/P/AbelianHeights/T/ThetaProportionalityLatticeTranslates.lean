/- Reading edition
States that proportional level-N theta vectors at a Siegel point τ force z′ to differ from
z by N times a period-lattice point, and that the level-two case plus theta nonvanishing
gives even levels.
-/

module
public import P.AbelianHeights.T.ThetaAutomorphismReductionStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

def thetaLevelTwoEquivTranslate : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z z' : Fin g → ℂ), sourceSiegel τ →
    ProjectivelyEqualThetaVectors 2 τ τ z z' → ∃ p q : Fin g → ℤ, z' = z + (2 : ℂ) • periodVector2 τ p q

def thetaEvenLevelEquivTranslate : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z z' : Fin g → ℂ), 0 < N → 2 ∣ N → sourceSiegel τ →
    ProjectivelyEqualThetaVectors N τ τ z z' → ∃ p q : Fin g → ℤ, z' = z + (N : ℂ) • periodVector2 τ p q

def thetaEvenLevelFromLevelTwo : Prop :=
  thetaLevelTwoEquivTranslate → EvenLevelThetaNonvanishing → thetaEvenLevelEquivTranslate

end ArithmeticCore.AbelianHeights2
