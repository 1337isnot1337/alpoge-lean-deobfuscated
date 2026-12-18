/- Reading edition
Defines presentation variables and relations. Some indices are matrix indices
paired with bounded multi-indices. Other summands use finite index types. Eight
variable slots are unindexed. The file defines linear forms, signed deleted
column determinants, and products omitting a selected factor. The names energy
and squareInterp are only unindexed variable slots. No energy quantity, square,
or interpolation appears. The name one2 injects an unindexed slot. It is not the
number one.
-/

import P.ExplicitBounds.S.SubspacePolynomialPresentation
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open MvPolynomial

abbrev MatrixMultiIndex (N q r₁ : ℕ) : Type := Fin q × (Fin N → Fin (r₁ + 1))

abbrev MultiIndexPresentationVariable (N q d r₁ : ℕ) : Type :=
  (Fin (N - 1) × Fin N) ⊕ Fin d ⊕ (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ MatrixMultiIndex N q r₁ ⊕
    (MatrixMultiIndex N q r₁ × Fin N × Fin (N - 1)) ⊕ MatrixMultiIndex N q r₁ ⊕ Fin 8

namespace MultiIndexPresentationVariable
variable {N q d r₁ : ℕ}
abbrev y (b : Fin (N - 1)) (i : Fin N) : MultiIndexPresentationVariable N q d r₁ := .inl (b, i)
abbrev multiIndexScaleVar (ρ : Fin d) : MultiIndexPresentationVariable N q d r₁ := .inr (.inl ρ)
abbrev n (ρ : Fin d) (i : Fin N) (b : Fin (N - 1)) : MultiIndexPresentationVariable N q d r₁ := .inr (.inr (.inl (ρ, i, b)))
abbrev n' (ρ : Fin d) : MultiIndexPresentationVariable N q d r₁ := .inr (.inr (.inr (.inl ρ)))
abbrev u (g : MatrixMultiIndex N q r₁) : MultiIndexPresentationVariable N q d r₁ := .inr (.inr (.inr (.inr (.inl g))))
abbrev y' (g : MatrixMultiIndex N q r₁) (i : Fin N) (b : Fin (N - 1)) : MultiIndexPresentationVariable N q d r₁ :=
  .inr (.inr (.inr (.inr (.inr (.inl (g, i, b))))))
abbrev A (g : MatrixMultiIndex N q r₁) : MultiIndexPresentationVariable N q d r₁ := .inr (.inr (.inr (.inr (.inr (.inr (.inl g))))))
abbrev one2 (k : Fin 8) : MultiIndexPresentationVariable N q d r₁ := .inr (.inr (.inr (.inr (.inr (.inr (.inr k))))))
abbrev firstSingleton : MultiIndexPresentationVariable N q d r₁ := one2 0
abbrev energy : MultiIndexPresentationVariable N q d r₁ := one2 1
abbrev squareInterp : MultiIndexPresentationVariable N q d r₁ := one2 2
abbrev a : MultiIndexPresentationVariable N q d r₁ := one2 3
abbrev fifthSingleton : MultiIndexPresentationVariable N q d r₁ := one2 4
abbrev g : MultiIndexPresentationVariable N q d r₁ := one2 5
abbrev seventhSingleton : MultiIndexPresentationVariable N q d r₁ := one2 6
abbrev eighthSingleton : MultiIndexPresentationVariable N q d r₁ := one2 7
end MultiIndexPresentationVariable

abbrev MultiIndexRelationIndex (N q d r₁ : ℕ) : Type :=
  (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ Fin 2 ⊕ (MatrixMultiIndex N q r₁ × Fin N × Fin (N - 1)) ⊕ Fin 4

section
variable (R : Type) [CommRing R] {N q d r₁ : ℕ}

def matrixRowLinearForm2 (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N) (b : Fin (N - 1)) :
    MvPolynomial (MultiIndexPresentationVariable N q d r₁) R :=
  ∑ j : Fin N, C (B f i j) * X (MultiIndexPresentationVariable.y b j)

def signedMaximalMinor3 (j : Fin N) : MvPolynomial (MultiIndexPresentationVariable N q d r₁) R :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) =>
    (X (MultiIndexPresentationVariable.y b (skipColumn j i)) : MvPolynomial (MultiIndexPresentationVariable N q d r₁) R))

def productExceptIndex (G : MatrixMultiIndex N q r₁ → ℕ) (g : MatrixMultiIndex N q r₁) :
    MvPolynomial (MultiIndexPresentationVariable N q d r₁) R :=
  ∏ g' ∈ Finset.univ.erase g, X (MultiIndexPresentationVariable.u g') ^ G g'

def multiIndexRelations (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff : ℕ) (j₁ j₂
    : Fin N)
    (e : ℕ) (G : MatrixMultiIndex N q r₁ → ℕ) (mExponent : ℕ) : MultiIndexRelationIndex N q d r₁ →
        MvPolynomial (MultiIndexPresentationVariable N q d r₁) R
  | .inl (ρ, i, b) => X (MultiIndexPresentationVariable.n ρ i b) - X (MultiIndexPresentationVariable.multiIndexScaleVar ρ) *
      matrixRowLinearForm2 R B (matrixIndex ρ) i b
  | .inr (.inl ρ) => X (MultiIndexPresentationVariable.n' ρ) - X (MultiIndexPresentationVariable.multiIndexScaleVar ρ) *
      X MultiIndexPresentationVariable.firstSingleton
  | .inr (.inr (.inl k)) =>
    ![X MultiIndexPresentationVariable.energy - (∑ ρ : Fin d, X (MultiIndexPresentationVariable.multiIndexScaleVar ρ)) ^ e *
        X MultiIndexPresentationVariable.firstSingleton,
      X MultiIndexPresentationVariable.squareInterp - X MultiIndexPresentationVariable.energy * ∏ g :
          MatrixMultiIndex N q r₁, X (MultiIndexPresentationVariable.u g) ^ G g] k
  | .inr (.inr (.inr (.inl (g, i, b)))) =>
    C (M : R) ^ r₁ * matrixRowLinearForm2 R B g.1 i b - X (MultiIndexPresentationVariable.u g) ^ (g.2 i :
        ℕ) * X (MultiIndexPresentationVariable.y' g i b)
  | .inr (.inr (.inr (.inr k))) =>
    ![(∑ g : MatrixMultiIndex N q r₁, X (MultiIndexPresentationVariable.A g) * productExceptIndex R G g) - C (M : R) ^ mExponent,
      C (M₀ : R) * signedMaximalMinor3 R j₁ - X MultiIndexPresentationVariable.g * X MultiIndexPresentationVariable.a,
      C (M₀ : R) * (signedMaximalMinor3 R j₂ + C (shiftCoeff : R) * signedMaximalMinor3 R j₁) -
          X MultiIndexPresentationVariable.g * X MultiIndexPresentationVariable.fifthSingleton,
      X MultiIndexPresentationVariable.seventhSingleton * X MultiIndexPresentationVariable.a +
          X MultiIndexPresentationVariable.eighthSingleton *
          X MultiIndexPresentationVariable.fifthSingleton - C (M₀ : R)] k
end

def distinguishedPresentationVariable {N q d r₁ : ℕ} : ℕ → MultiIndexPresentationVariable N q d r₁
  | 0 => MultiIndexPresentationVariable.squareInterp
  | _ + 1 => MultiIndexPresentationVariable.fifthSingleton

end ArithBounds.SubspaceTheorem2
