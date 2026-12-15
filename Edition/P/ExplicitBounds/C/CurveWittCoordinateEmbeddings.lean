/- Reading edition
Defines the embedding of three curve variables into five Witt variables and extracts
coordinate polynomials from the curve and auxiliary equations.
-/

import P.ExplicitBounds.W.WittCurveCoordinatesAndHomogenization

noncomputable section
namespace ArithBounds.Curves2
open Polynomial AuxiliaryTheory.CoordinateModels.WittPolynomials

def curveVariableEmbedding : Fin 3 → Fin 5 := ![0, 1, 2]

def wittCoordinateIndex (l : Fin 5) (j : Fin 2) : CoordIndex fiveVariableWittDepth := ⟨(l, (j : ℕ)), j.isLt⟩

def embedCurveWittCoordinates (K : Type) [CommRing K] : CurveWittPolynomial K →ₐ[K] CoordPolynomial K fiveVariableWittDepth :=
  MvPolynomial.rename fun v => wittCoordinateIndex (curveVariableEmbedding v.1) v.2

def curveWittCoordinateValues {p : ℕ} {K : Type} (ζ : Fin 5 → WittVector p K) : Fin 3 × Fin 2 → K :=
  fun v => (ζ (curveVariableEmbedding v.1)).coeff v.2

def wittSystemEvaluation (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]
    (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K) :
    Fin 2 → WittVector p (CoordPolynomial K fiveVariableWittDepth) :=
  fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittVariables p fiveVariableWittDepth K)
    (curveRelations G m0 q)

def curveWittCoefficient (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]
    (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (i : ℕ) : CurveWittPolynomial K :=
  (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (twoTermWittVariables p K)
    (threeVariableEmbedding G)).coeff i

end ArithBounds.Curves2
