/- Reading edition
Formulates reductions from pair heights and radical bounds to exceptional hypersurfaces
containing primitive unit or powerful values, with defining equations indivisible by the
original form.
-/

module
public import P.Consequences.S.SmoothFormRadicalReduction
public import P.Consequences.P.PolynomialAbcReductionsAndConsequences

@[expose] public section

namespace ArithmeticResults.DiscriminantIdealSquareCriterion

open StatementData MvPolynomial

def PrimitiveUnitLocusNonmultiple : Prop :=
  ∀ n N : ℕ, 2 ≤ n → n < N → ∀ F : MvPolynomial (Fin n) ℤ, F.IsHomogeneous N → HasOnlyTrivialSingularity F →
    ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧ ¬ F ∣ G ∧
      ∀ x : Fin n → ℤ, Finset.univ.gcd x = 1 → (eval x F = 1 ∨ eval x F = -1) → eval x G = 0

def PrimitivePowerfulLocusNonmultiple : Prop :=
  ∀ n N : ℕ, 2 ≤ n → 2 * n < N → ∀ F : MvPolynomial (Fin n) ℤ, F.IsHomogeneous N →
    HasOnlyTrivialSingularity F → ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
      ¬ F ∣ G ∧ ∀ x : Fin n → ℤ, Finset.univ.gcd x = 1 → eval x F ≠ 0 →
        IsPowerful (eval x F) → eval x G = 0

def PairHeightToUnitNonmultiple : Prop := PairHeightConjecture → PrimitiveUnitLocusNonmultiple

def PairHeightToPowerfulNonmultiple : Prop := PairHeightConjecture → PrimitivePowerfulLocusNonmultiple

def RadicalToUnitNonmultiple : Prop := SmoothFormRadicalBound → PrimitiveUnitLocusNonmultiple

def RadicalToPowerfulNonmultiple : Prop := SmoothFormRadicalBound → PrimitivePowerfulLocusNonmultiple

end ArithmeticResults.DiscriminantIdealSquareCriterion
