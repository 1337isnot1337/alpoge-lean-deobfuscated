/- Reading edition
Defines topological hypotheses on scaled theta constants and values, namely local
nonvanishing of scalars, continuity on the Siegel domain, local compactness, and local
approximation, and packages implications toward a descent statement.
-/

module

public import P.AbelianHeights.T.ThetaValueLocalApproximation
public import P.AbelianHeights.C.CongruenceThetaTransformationAssembly

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

def scaledThetaScalarsNonzeroNear : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ),
    (∃ c, thetaConstant M τ c ≠ 0) → (∃ c, thetaSeries M τ z₀ c ≠ 0) →
      ∃ O ∈ nhds (thetaConstantsAndValues M τ z₀), ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
        (s r : ℂ), scaledThetaConstantsAndValues M τ' z s r ∈ O → s ≠ 0 ∧ r ≠ 0

def scaledThetaContinuousOn : Prop :=
  ∀ g M : ℕ, ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ =>
    scaledThetaConstantsAndValues M p.1 p.2.1 p.2.2.1 p.2.2.2) {p | sourceSiegel p.1}

def scaledThetaLocallyCompact : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), sourceSiegel τ →
      (∃ c, thetaSeries M τ z₀ c ≠ 0) →
      ∃ K : Set (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ), IsCompact K ∧
        (∀ p ∈ K, sourceSiegel p.1) ∧ ∃ O ∈ nhds (thetaConstantsAndValues M τ z₀),
          ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ), sourceSiegel τ' →
            scaledThetaConstantsAndValues M τ' z s r ∈ O →
            ∃ p ∈ K, scaledThetaConstantsAndValues M p.1 p.2.1 p.2.2.1 p.2.2.2 = scaledThetaConstantsAndValues M τ' z s r

def scaledThetaLocalApproximation : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), sourceSiegel τ →
      (∃ c, thetaSeries M τ z₀ c ≠ 0) →
      ∀ p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ, sourceSiegel p.1 →
        scaledThetaConstantsAndValues M p.1 p.2.1 p.2.2.1 p.2.2.2 = thetaConstantsAndValues M τ z₀ →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ q in nhds p, sourceSiegel q.1 →
          ∃ (τ'' : Matrix (Fin g) (Fin g) ℂ) (z' : Fin g → ℂ) (s' r' : ℂ), sourceSiegel τ'' ∧
            scaledThetaConstantsAndValues M τ'' z' s' r' = scaledThetaConstantsAndValues M q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
            (∀ i j, ‖τ'' i j - τ i j‖ < ε) ∧ (∀ j, ‖z' j - z₀ j‖ < ε) ∧
            ‖s' - 1‖ < ε ∧ ‖r' - 1‖ < ε

def thetaDescentFromTopology : Prop :=
  scaledThetaContinuousOn → scaledThetaLocallyCompact → scaledThetaLocalApproximation →
    thetaValuesLocalLiftProperty

def thetaDescentFromAlternatives : Prop :=
  siegelReductionExists → ThetaConstantsDetermineVectorImage → ThetaProjectiveSeparation → thetaValuesLocalLiftProperty

end ArithmeticCore.AbelianHeights2
