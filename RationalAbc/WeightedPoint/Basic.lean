import RationalAbc.Factorization
import RationalAbc.PrimeSelection

/-!
# The two stages of prime selection for rational abc

Write each entry of (a, b, a + b) as a remainder times a product of
powers. The coordinates in VariableIndex store a and b, three remainders
and three rows of bases. Each relation subtracts the corresponding
factorization from one of the three linear forms.

FactorIndex keeps a fixed set of indices for the two stages. The first
uses the bases of the factorization. The second uses b and a + b.
An inactive index contributes a unit with exponent zero.
-/

open MvPolynomial

noncomputable section

namespace RationalAbcReading.WeightedPoint

-- Project 11 · P.M41697 · lines 18–31
def tripleForm (r : ℕ) : Fin 3 → MvPolynomial (VariableIndex r) ℤ := ![X (.inl 0), X (.inl 1), X (.inl 0) + X (.inl 1)]
def relationPoly (r : ℕ) (v : Fin 3) : MvPolynomial (VariableIndex r) ℤ :=
  tripleForm r v - X (.inr (.inl v)) * ∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1)

-- Stage zero uses the 3r factors. At positive stages the two active
-- forms are Y and X + Y. The unused factors are one.
def stageFactor (r : ℕ) : ℕ → FactorIndex r → MvPolynomial (VariableIndex r) ℤ
  | 0, .inl x => X (.inr (.inr x))
  | _ + 1, .inr i => tripleForm r i.succ
  | _, _ => 1

-- The subtraction in the first case is natural subtraction, truncated at zero.
def stageExponent (r m D κ : ℕ) : ℕ → FactorIndex r → ℕ
  | 0, .inl x => (x.2 : ℕ) * D - 4 * (m + 1) ^ 2 * ((x.2 : ℕ) + 1)
  | _ + 1, .inr _ => 3 * κ + 2
  | _, _ => 0

-- Each stage carries a threshold for the weighted logarithms of its factors.
def stageWeight {r : ℕ} (D N κ : ℕ) (τ : VariableIndex r → ℝ) : ℕ → ℝ
  | 0 => (τ (.inl 0) + τ (.inl 1)) * D + ((N : ℝ) - 2 * D) / 4
  | _ + 1 => (2 * κ + 1) / 2

-- Project 11 · P.M41697 · lines 91–92
-- The same degree and coefficient bounds apply to both stages.
def PolynomialBounds : Prop := ∀ (r k Q : ℕ) (J : ℝ), r ^ 2 + 1 ≤ k → 2 * Q ≤ J →
  (∀ v, PolynomialBound k Q J (relationPoly r v)) ∧ ∀ j f, PolynomialBound k Q J (stageFactor r j f)

-- Project 11 · P.M41697 · lines 96–102
-- Assume the logarithmic radical bound fails and order the summands a ≤ b.
-- The point z and weights τ must meet the input conditions for prime selection
-- at height 4 log c. The factor conditions are imposed separately at each stage.
def PointAndWeights : Prop := ∀ (j r m D N κ k a b c : ℕ), 0 < j → 0 < r → 2 * D ≤ N → DegreeBalance j r m D N → requiredSize r N κ ≤ k →
  0 < a → a ≤ b → a.Coprime b → a + b = c → 4 ≤ c → Real.log (naturalRadical (a * b * c)) ≤ (1 - 1 / j) * Real.log c →
  ∃ (z : VariableIndex r → ℤ) (τ : VariableIndex r → ℝ), z (.inl 0) = a ∧ z (.inl 1) = b ∧
    (∀ l, 0 ≤ τ l ∧ integerLogHeight (z l) ≤ τ l * (4 * Real.log c) ∧ τ l ≤ 1 / 4) ∧ (∀ v, eval z (relationPoly r v) = 0) ∧
    ∀ s < 2, (∀ f, stageExponent r m D κ s f ≤ k ∧ 0 < eval z (stageFactor r s f) ∧
      integerLogHeight (eval z (stageFactor r s f)) ≤ Real.log c) ∧
      Pairwise (fun f f' => IsCoprime (eval z (stageFactor r s f)) (eval z (stageFactor r s f'))) ∧
      0 ≤ stageWeight D N κ τ s ∧
      stageWeight D N κ τ s + 1 / k ≤
        ∑ f, stageExponent r m D κ s f * (integerLogHeight (eval z (stageFactor r s f)) / (4 * Real.log c))

-- Project 11 · P.M41697 · line 114
def PointAndWeightsReduction : Prop := FactorizationData → PointAndWeights

end RationalAbcReading.WeightedPoint
