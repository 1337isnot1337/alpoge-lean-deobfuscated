/- Reading edition
Defines a single indexed tuple combining a distinguished field parameter, a matrix of
coefficients and the coordinates of a finite family of points.
-/

module
public import P.Consequences.P.ProductCompatibilityBoundStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.CoordinateHeightReduction

def coordinateGenerators {k E C : Type} [Field k] [Field E] [Field C] [Algebra k C] [Algebra E C] {p q N r : ℕ} (θ : k)
    (lam : Fin p × Fin q → E) (y : Fin N × Fin (r + 1) → C) :
    Option ((Fin p × Fin q) ⊕ (Fin N × Fin (r + 1))) → C :=
  fun i => i.elim (algebraMap k C θ) (Sum.elim (fun i => algebraMap E C (lam i)) y)

end ArithmeticResults.LogCotangent2.CoordinateHeightReduction
