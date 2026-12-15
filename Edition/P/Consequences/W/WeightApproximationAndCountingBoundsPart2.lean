/- Reading edition
Defines propositions for rational approximation of positive weights, fiber sizes of linear
functionals on SL2 over finite fields, and exponentially weighted divisor sums.
-/

module
public import P.Consequences.G.GaloisImageAndModularApproximationBounds

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Function.Periodic
open scoped MatrixGroups ModularForm Manifold

def RationalWeightApproximation : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (c₀ : V) (c : ℕ → V)
    (w : ℕ → ℝ), (∀ i, 0 < w i) →
    (∀ f : Module.Dual ℚ V, HasSum (fun i => w i * (f (c i) : ℝ)) (-(f c₀ : ℝ))) →
    ∀ m₁ k : ℕ, 0 < k → ∃ m₀ ≥ m₁, k ∣ m₀ + 1 ∧ ∃ w' : ℕ → ℚ,
      (∀ i ≤ m₀, w i / 2 ≤ w' i ∧ (w' i : ℝ) ≤ 2 * w i) ∧
      c₀ + ∑ i ∈ Finset.range (m₀ + 1), w' i • c i = 0

def SLTwoLinearFiberCardBound : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (f : Matrix (Fin 2) (Fin 2) F →ₗ[F] F),
    f ≠ 0 → ∀ t : F,
    (Finset.univ.filter fun g : Matrix.SpecialLinearGroup (Fin 2) F =>
      f (g : Matrix (Fin 2) (Fin 2) F) = t).card ≤ 2 * Fintype.card F ^ 2

def WeightedDivisorSumBound : Prop :=
  ∀ b : ℝ, 1 ≤ b → ∀ M : ℕ, ∑ m ∈ Finset.range M, (ArithmeticFunction.sigma 1 m : ℝ) *
    Real.log (2 * m) * Real.exp (-(m : ℝ) / b) ≤ 20 * b ^ 2 * Real.log (2 * b)

end ArithmeticResults
