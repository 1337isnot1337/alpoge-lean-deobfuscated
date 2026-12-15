/- Reading edition
Defines propositions asserting existence of dual derivations to a frame preserving
integrality and the maximal ideal, and a degree-reduction step for small-valued
polynomials whose unit coefficients have p-divisible exponents.
-/

module
public import P.AbelianHeights.M.ModularHypothesisChainStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual.GaussValuationFrame
open MvPolynomial
open scoped NNReal

def dualDerivationsExist : Prop := ∀ (F : Type) [Field F] [Algebra AlgebraicNumbers3 F] (s : FinitePlace5) (v : Valuation F ℝ≥0) (g : ℕ)
  (T : Fin g → F), TopFormCoordinates → IsLocallyDiscreteExtension s v → IsBoundedDifferentialFrame v T → ∃ D : Fin g → Derivation AlgebraicNumbers3 F F,
    (∀ i j, D j (T i) = if i = j then 1 else 0) ∧ (∀ j f, v f ≤ 1 → v (D j f) ≤ 1) ∧
      ∀ j f, v f < 1 → v (D j f) < 1

def degreeReductionStep : Prop := ∀ (F : Type) [Field F] [Algebra AlgebraicNumbers3 F] (s : FinitePlace5) (v : Valuation F ℝ≥0) (g : ℕ)
  (T : Fin g → F) (P : MvPolynomial (Fin g) AlgebraicNumbers3), (∀ c, v (algebraMap AlgebraicNumbers3 F c) = s.v c) → (∀ i, v (T i) ≤ 1) →
  (∀ c, s.v c ≤ 1 → ∃ n : ℕ, 0 < n ∧ s.v (c ^ s.p ^ n - c) < 1) →
  (∀ m, s.v (P.coeff m) ≤ 1) → (∃ m, s.v (P.coeff m) = 1) → (∀ m, s.v (P.coeff m) = 1 → ∀ j, s.p ∣ m j) →
  0 < P.totalDegree → v (aeval T P) < 1 →
    ∃ Q : MvPolynomial (Fin g) AlgebraicNumbers3, (∀ m, s.v (Q.coeff m) ≤ 1) ∧ (∃ m, s.v (Q.coeff m) = 1) ∧
      Q.totalDegree < P.totalDegree ∧ v (aeval T Q) < 1

end ArithmeticCore.AbelianHeights2.Dual.GaussValuationFrame
