/- Reading edition
Defines the statement that normalized elliptic divisibility sequences are elliptic
sequences, the division polynomial description of nP, and the implication between them.
-/

module
public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import Mathlib.NumberTheory.EllipticDivisibilitySequence

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve Polynomial
open scoped Classical

def NormEDSIsElliptic : Prop :=
  ∀ (R : Type) [CommRing R] (b c d : R), IsEllipticSequence (normEDS b c d)

def DivisionPolynomialMultiplication : Prop :=
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K) (x y : K) (h : W.toAffine.Nonsingular x y)
    (n : ℤ), (n • Affine.Point.some x y h = 0 ↔ (W.ΨSq n).eval x = 0) ∧
      ((W.ΨSq n).eval x ≠ 0 →
        (n • Affine.Point.some x y h).xRep 0 = (W.Φ n).eval x / (W.ΨSq n).eval x)

def EllipticSequenceImpliesDivision : Prop := NormEDSIsElliptic → DivisionPolynomialMultiplication

end ArithmeticResults
