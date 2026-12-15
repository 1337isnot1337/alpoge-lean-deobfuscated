/- Reading edition
Defines the property that rational solutions of bounded regular systems either satisfy a
small polynomial or have controlled logarithmic tangent minor heights, with explicit tower
bounds instantiating it.
-/

module
public import P.Vojta.A.ArithmeticHeightConjectureFormsPart2
public import P.AdditionalResults.E.ExplicitAbcTowerBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open StatementData NumberField Height MvPolynomial ArithmeticCore.V.Vojta

def hasLogMinorHeightBound (E : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Bounded2 (2 ^ 2 ^ g) (ρ i)) → ∀ (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ), IsTangentData ρ x v →
      Exceptional2 (E g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace ℚ → σ → σ ⊕ ν) (b : FinitePlace ℚ → σ → σ ⊕ ν),
        (∀ w, tangentLogMinor x v (a w) ≠ 0) → (∀ w, tangentLogMinor x v (b w) ≠ 0) →
        placeLogSum (tangentLogMinor x v) (fun I s => x (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + E g

def explicitLogMinorBound : Prop := hasLogMinorHeightBound fun g => expTower 3 (10 ^ 15 * (g + 1) ^ 5)

def explicitTowerBoundPair : Prop :=
  AbcRadicalBound (fun g => expTower 3 (10 ^ 18 * (g + 1) ^ 10)) fun g => expTower 4 (10 ^ 18 * (g + 1) ^ 10)

end ArithmeticCore.V.FourPointHypotheses
