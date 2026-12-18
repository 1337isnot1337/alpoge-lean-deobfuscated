/- Reading edition
Defines variable and relation index types and a relation family for a polynomial
presentation. The relations use matrix rows, signed minors and products over complementary
control blocks. Nothing is proved here. The slot names `energy`, `squareInterp`, `a` and
`g` label fixed variable slots. They do not state energy, interpolation or a function.
The name `alternatingVariable2` takes one value at zero and another at every positive input.
-/

module
public import P.Roth.S.SubspacePolynomialPresentation

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open MvPolynomial

abbrev ControlIndex (N q r₁ : ℕ) : Type := Fin q × (Fin N → Fin (r₁ + 1))

abbrev VariableIndex2 (N q d r₁ : ℕ) : Type :=
  (Fin (N - 1) × Fin N) ⊕ Fin d ⊕ (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ ControlIndex N q r₁ ⊕
    (ControlIndex N q r₁ × Fin N × Fin (N - 1)) ⊕ ControlIndex N q r₁ ⊕ Fin 8

namespace VariableIndex2
variable {N q d r₁ : ℕ}
abbrev y (b : Fin (N - 1)) (i : Fin N) : VariableIndex2 N q d r₁ := .inl (b, i)
abbrev multiIndexScalarVar (ρ : Fin d) : VariableIndex2 N q d r₁ := .inr (.inl ρ)
abbrev n (ρ : Fin d) (i : Fin N) (b : Fin (N - 1)) : VariableIndex2 N q d r₁ := .inr (.inr (.inl (ρ, i, b)))
abbrev n' (ρ : Fin d) : VariableIndex2 N q d r₁ := .inr (.inr (.inr (.inl ρ)))
abbrev u (g : ControlIndex N q r₁) : VariableIndex2 N q d r₁ := .inr (.inr (.inr (.inr (.inl g))))
abbrev y' (g : ControlIndex N q r₁) (i : Fin N) (b : Fin (N - 1)) : VariableIndex2 N q d r₁ :=
  .inr (.inr (.inr (.inr (.inr (.inl (g, i, b))))))
abbrev A (g : ControlIndex N q r₁) : VariableIndex2 N q d r₁ := .inr (.inr (.inr (.inr (.inr (.inr (.inl g))))))
abbrev one2 (k : Fin 8) : VariableIndex2 N q d r₁ := .inr (.inr (.inr (.inr (.inr (.inr (.inr k))))))
abbrev oneZero : VariableIndex2 N q d r₁ := one2 0
abbrev energy : VariableIndex2 N q d r₁ := one2 1
abbrev squareInterp : VariableIndex2 N q d r₁ := one2 2
abbrev a : VariableIndex2 N q d r₁ := one2 3
abbrev oneFour : VariableIndex2 N q d r₁ := one2 4
abbrev g : VariableIndex2 N q d r₁ := one2 5
abbrev oneSix : VariableIndex2 N q d r₁ := one2 6
abbrev oneSeven : VariableIndex2 N q d r₁ := one2 7
end VariableIndex2

abbrev RelationIndex2 (N q d r₁ : ℕ) : Type :=
  (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ Fin 2 ⊕ (ControlIndex N q r₁ × Fin N × Fin (N - 1)) ⊕ Fin 4

section
variable (R : Type) [CommRing R] {N q d r₁ : ℕ}

def linearForm5 (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N) (b : Fin (N - 1)) :
    MvPolynomial (VariableIndex2 N q d r₁) R :=
  ∑ j : Fin N, C (B f i j) * X (VariableIndex2.y b j)

def signedMinor2 (j : Fin N) : MvPolynomial (VariableIndex2 N q d r₁) R :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) =>
    (X (VariableIndex2.y b (skipIndex j i)) : MvPolynomial (VariableIndex2 N q d r₁) R))

def complementControlMonomial (G : ControlIndex N q r₁ → ℕ) (g : ControlIndex N q r₁) : MvPolynomial (VariableIndex2 N q d r₁) R :=
  ∏ g' ∈ Finset.univ.erase g, X (VariableIndex2.u g') ^ G g'

def relationFamily2 (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff : ℕ) (j₁ j₂ : Fin N)
    (e : ℕ) (G : ControlIndex N q r₁ → ℕ) (mExponent : ℕ) : RelationIndex2 N q d r₁ → MvPolynomial (VariableIndex2 N q d r₁) R
  | .inl (ρ, i, b) => X (VariableIndex2.n ρ i b) - X (VariableIndex2.multiIndexScalarVar ρ) * linearForm5 R B (matrixIndex ρ) i b
  | .inr (.inl ρ) => X (VariableIndex2.n' ρ) - X (VariableIndex2.multiIndexScalarVar ρ) * X VariableIndex2.oneZero
  | .inr (.inr (.inl k)) =>
    ![X VariableIndex2.energy - (∑ ρ : Fin d, X (VariableIndex2.multiIndexScalarVar ρ)) ^ e * X VariableIndex2.oneZero,
      X VariableIndex2.squareInterp - X VariableIndex2.energy * ∏ g : ControlIndex N q r₁, X (VariableIndex2.u g) ^ G g] k
  | .inr (.inr (.inr (.inl (g, i, b)))) =>
    C (M : R) ^ r₁ * linearForm5 R B g.1 i b - X (VariableIndex2.u g) ^ (g.2 i : ℕ) * X (VariableIndex2.y' g i b)
  | .inr (.inr (.inr (.inr k))) =>
    ![(∑ g : ControlIndex N q r₁, X (VariableIndex2.A g) * complementControlMonomial R G g) - C (M : R) ^ mExponent,
      C (M₀ : R) * signedMinor2 R j₁ - X VariableIndex2.g * X VariableIndex2.a,
      C (M₀ : R) * (signedMinor2 R j₂ + C (shiftCoeff : R) * signedMinor2 R j₁) - X VariableIndex2.g * X VariableIndex2.oneFour,
      X VariableIndex2.oneSix * X VariableIndex2.a + X VariableIndex2.oneSeven * X VariableIndex2.oneFour - C (M₀ : R)] k
end

def alternatingVariable2 {N q d r₁ : ℕ} : ℕ → VariableIndex2 N q d r₁
  | 0 => VariableIndex2.squareInterp
  | _ + 1 => VariableIndex2.oneFour

end ArithmeticCore.Roth2.Subspace2
