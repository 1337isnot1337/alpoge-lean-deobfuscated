/- Reading edition
Defines a local lifting property saying scaled theta values near a nonvanishing reference
point come from nearby period matrices, arguments and scalars, and an implication using it
with other inputs.
-/

module
public import P.AbelianHeights.P.PerturbedThetaLocalStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

def thetaValuesLocalLiftProperty : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), sourceSiegel τ →
      (∃ c, thetaSeries M τ z₀ c ≠ 0) →
      ∀ ε : ℝ, 0 < ε → ∃ O ∈ nhds (thetaConstantsAndValues M τ z₀),
        ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ), sourceSiegel τ' →
          scaledThetaConstantsAndValues M τ' z s r ∈ O →
          ∃ (τ'' : Matrix (Fin g) (Fin g) ℂ) (z' : Fin g → ℂ) (s' r' : ℂ), sourceSiegel τ'' ∧
            scaledThetaConstantsAndValues M τ'' z' s' r' = scaledThetaConstantsAndValues M τ' z s r ∧
            (∀ i j, ‖τ'' i j - τ i j‖ < ε) ∧ (∀ j, ‖z' j - z₀ j‖ < ε) ∧
            ‖s' - 1‖ < ε ∧ ‖r' - 1‖ < ε

def localLiftImpliesConclusion : Prop :=
  ZariskiClosureCharacteristicRecovery → completeSystemMonomialNonzero → thetaValuesLocalLiftProperty → PerturbedThetaLocalSurjectivity

end ArithmeticCore.AbelianHeights2
