/- Reading edition
Updates a list by shifting and appending its dot product with the coefficient list in
forward order. The simple input condition requires equal lengths and a separable
characteristic polynomial with nonzero constant term. The recurrence term is the head
of the list after m steps, and the input height is the maximum absolute entry. Two
propositions then state, without proof, that a computable decision procedure for all
terms being nonnegative follows from computable infinite place and discriminant
bounds, or from a computable finite nonnegativity test bound. Warning:
positivityDecisionFromConstant and positivityDecisionFromFiniteBound decide
nonnegativity (0 ≤ each term), not strict positivity.
-/

module
public import P.Roth.C.ComputableRecurrencePositivityStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

def forwardDotRecurrenceStep (a w : List ℤ) : List ℤ := w.tail ++ [(List.zipWith (· * ·) a w).sum]

def forwardListRecurrenceTerm (a init : List ℤ) (m : ℕ) : ℤ := ((forwardDotRecurrenceStep a)^[m] init).headD 0

def recurrenceInputMaxAbs (a init : List ℤ) : ℕ := ((a ++ init).map Int.natAbs).foldr max 0

def SimpleRecurrenceListInput (a init : List ℤ) : Prop :=
  init.length = a.length ∧ (recurrenceCharPoly2 fun i : Fin a.length => a.get i).Separable ∧
    (recurrenceCharPoly2 fun i : Fin a.length => a.get i).coeff 0 ≠ 0

def positivityDecisionFromConstant : Prop :=
  ComputableInfinitePlaceSumBounds → ∀ C : ℕ × ℕ → ℕ, Computable C → GeneratorDiscriminantBounds (fun n d => C (n, d)) →
    ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, SimpleRecurrenceListInput a init →
      (f (a, init) = true ↔ ∀ m, 0 ≤ forwardListRecurrenceTerm a init m)

def positivityDecisionFromFiniteBound : Prop :=
  ∀ N : ℕ → ℕ → ℕ, Computable₂ N → FiniteNonnegativityTest N →
    ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, SimpleRecurrenceListInput a init →
      (f (a, init) = true ↔ ∀ m, 0 ≤ forwardListRecurrenceTerm a init m)

end ArithmeticCore.Roth2.Subspace2
