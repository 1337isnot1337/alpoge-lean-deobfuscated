/- Reading edition
Defines the determinant obtained by evaluating selected cotangent generators at a point
and pairing them with an enumerated family of tangent vectors.
-/

module
public import P.Consequences.C.CotangentGenerationHeightBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2.LocalHeightEstimates
open MvPolynomial

def evaluatedCotangentMinor {k F : Type} [Field k] [Field F] [Algebra k F] {r : ℕ} {Index3 : Type}
    {ρ : Index3 → MvPolynomial (Fin (r + 1)) k} (ω : CotangentGenerators ρ) (z : Fin (r + 1) → F)
    (o : Fin (r + 1)) {ι : Type} {T : Finset ι} (v : T → ι → F) (indexedWittVariables : Fin (r + 1) → ι) {n : ℕ}
    (ν : Fin n ≃ T) (I : Fin n → Fin ω.g) : F :=
  (Matrix.of fun i s => ∑ l, aeval z (ω.c (I i) o l) * v (ν s) (indexedWittVariables l)).det

end ArithmeticResults.GeneratedCotangent2.LocalHeightEstimates
