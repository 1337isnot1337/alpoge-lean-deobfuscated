/- Reading edition
States that translated weight bounds on a finite integer grid extend to all integer points
with a threshold loss, and specifies growth bounds for the grid recursion.
-/

import P.Arithmetic.I.IntegerVanishingAndConstraintSpacesPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

def hTwoLeC : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], dimensionDepthBound d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : CoordPolynomial K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈ weightAtMost p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ dimensionDepthBound d n M) →
        Q ∈ translatedWeightAbove dep K (integerWittPoint p K fun l => eval ω (Ξ l)) (indicatorWeight2 T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ translatedWeightAbove dep K (integerWittPoint p K fun l => eval z (Ξ l)) (indicatorWeight2 T) θ'

def recursive_bound_spec : Prop := (∀ l l' M M', l ≤ l' → M ≤ M' → recursiveBound l M ≤ recursiveBound l' M') ∧
  ∀ l M, recursiveBound l M ≤ (8 * M + 8) ^ (3 ^ l)

end ArithmeticCore.ConstantTuple2
