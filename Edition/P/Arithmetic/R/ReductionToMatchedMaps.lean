/- Reading edition
States that a uniform preperiodic bound for matched normalized maps over fields of fixed
degree implies the full uniform boundedness statement.
-/

module
public import P.Arithmetic.B.BinaryFormDynamicsDefinitions

@[expose] public section

noncomputable section

namespace ArithmeticCore.UniformDegreeBound2

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def PreperiodicBoundImpliesUniform : Prop :=
  (∀ δ, 2 ≤ δ → ∀ d, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : HomogeneousMap2 F δ, f.MatchedGenerated → f.preperiodicCountAtMost B) → UniformBoundednessStatement

end ArithmeticCore.UniformDegreeBound2
