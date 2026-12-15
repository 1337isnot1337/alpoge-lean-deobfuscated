/- Reading edition
Defines a uniform bound for the logarithmic radical of δʲ distinct preperiodic points in
terms of the map size, δʲ and j.
-/

module
public import P.Arithmetic.B.BinaryFormDynamicsDefinitions

@[expose] public section

noncomputable section

namespace ArithmeticCore.UniformDegreeBound2

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def PreperiodicConfigurationRadicalBound : Prop :=
  ∀ δ : ℕ, 2 ≤ δ → ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j → ∀ (F : Type) [Field F] [NumberField F] (f : HomogeneousMap2 F δ)
    (x : Fin (δ ^ j) → Fin 2 → F), pairwiseNonproportional x → (∀ i, f.isPreperiodic (x i)) →
      badPrimeConductor x ≤ C * ((δ ^ j : ℕ) : ℝ) * j * f.size

end ArithmeticCore.UniformDegreeBound2
