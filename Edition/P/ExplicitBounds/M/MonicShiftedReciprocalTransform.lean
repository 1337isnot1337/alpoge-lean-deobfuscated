/- Reading edition
Encodes a bivariate polynomial as an iterated polynomial and defines a monic transform
using shifted reciprocals of its coefficients and powers of its transformed leading
coefficient.
-/

import P.ExplicitBounds.F.FunctionFieldModelReductionStatements

noncomputable section
namespace ArithBounds.FunctionFieldReduction
open ArithmeticCore ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module ArithmeticCore.D

variable {R : Type*} [CommRing R]

def toIteratedPolynomial (G : MvPolynomial (Fin 2) R) : R[X][X] :=
  MvPolynomial.eval₂ ((C : R[X] →+* R[X][X]).comp (C : R →+* R[X])) ![C X, X] G

def shiftedReciprocal (δ : ℕ) (e : R) (p : R[X]) : R[X] :=
  ∑ k ∈ Finset.range (δ + 1), C (p.coeff k) * (C e * X + 1) ^ k * X ^ (δ - k)

def monicShiftedReciprocal (δ : ℕ) (e : R) (G : MvPolynomial (Fin 2) R) : R[X][X] :=
  X ^ (toIteratedPolynomial G).natDegree + ∑ j ∈ Finset.range (toIteratedPolynomial G).natDegree,
    C (shiftedReciprocal δ e ((toIteratedPolynomial G).coeff j) * shiftedReciprocal δ e
        (toIteratedPolynomial G).leadingCoeff ^ ((toIteratedPolynomial G).natDegree - 1 - j)) *
      X ^ j

end ArithBounds.FunctionFieldReduction
