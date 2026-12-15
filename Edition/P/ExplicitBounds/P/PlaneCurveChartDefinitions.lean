/- Reading edition
Defines a linear chart sending ternary polynomials to polynomials over binary forms, the
normalised pushforward of a plane curve, evaluation at a projective point, and scalar
extension.
-/

import P.ExplicitBounds.P.PackagingStatementDefinitions

noncomputable section
namespace ArithBounds.EffectiveMordell2.PlaneCurveChart
open ArithmeticCore
open D Polynomial

variable {F : Type} [Field F]

def shearHom (u v : F) : MvPolynomial (Fin 3) F →ₐ[F] (BinaryPolynomial F)[X] :=
  MvPolynomial.aeval ![Polynomial.C (MvPolynomial.X 0) + Polynomial.C
      (MvPolynomial.C u) * Polynomial.X,
    Polynomial.X, Polynomial.C (MvPolynomial.X 1) + Polynomial.C (MvPolynomial.C v) * Polynomial.X]

def normalizedShear (G : MvPolynomial (Fin 3) F) (u v : F) : (BinaryPolynomial F)[X] :=
  Polynomial.C (MvPolynomial.C (MvPolynomial.eval ![u, 1, v] G)⁻¹) * shearHom u v G

def evalTernary {L : Type} [Field L] (H : (BinaryPolynomial L)[X]) (x y z : L) : L :=
  H.eval₂ (MvPolynomial.eval ![x, z]) y

def lift (L : Type) [Field L] [Algebra F L] (H : (BinaryPolynomial F)[X]) : (BinaryPolynomial L)[X] :=
  H.map (MvPolynomial.map (algebraMap F L))

end ArithBounds.EffectiveMordell2.PlaneCurveChart
